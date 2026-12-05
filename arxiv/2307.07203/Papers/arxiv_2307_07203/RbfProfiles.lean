module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, "Numerical cubature on scattered data by
adaptive interpolation", arXiv:2307.07203 (v1), https://arxiv.org/abs/2307.07203. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import PaperLib.NumericalAnalysis.Approximation.Shepard.Classical
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# Strictly Positive Definite and $\mathrm{SCPD}_m$ Radial Profiles

This module formalizes the radial profile hierarchy and unconditional strict (conditional)
positive definiteness results used in Subsections 2.2 and 2.3 of R. Cavoretto, F. Dell'Accio,
A. De Rossi, F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, *Numerical cubature on
scattered data by adaptive interpolation* (`arXiv:2307.07203v1`):

1. **General SPD and $\mathrm{SCPD}_m$ radial profiles**: `IsSPDProfile`, `IsSCPDOfOrder`,
   shape scaling `scaleProfile`, dimension anti-monotonicity `IsSPDProfile.anti_dim`, and
   positive-definite radial Gram matrices `IsSPDProfile.posDef_gram`.
2. **Canonical RBF profiles and smoothness/support properties**: Gaussian (`gaProfile`),
   Inverse MultiQuadric (`imqProfile`), MultiQuadric (`mqProfile`), and Wendland $C^2$
   (`w2Profile`), together with $C^\infty$ / $C^2$ radial regularity, global positivity vs.
   compact support $[0, 1/\varepsilon]$, and bridges to `PaperLib` kernels.
3. **Unconditional SPD and $\mathrm{SCPD}_1$ classifications**:
   * `isSPDProfile_gaProfile`: GA is SPD on $\mathbb{R}^s$ for all $s \in \mathbb{N}$,
     $\varepsilon > 0$.
   * `isSPDProfile_imqProfile`: IMQ is SPD on $\mathbb{R}^s$ for all $s \in \mathbb{N}$,
     $\varepsilon > 0$.
   * `isSCPDOfOrder_one_mqProfile` and `not_isSPDProfile_mqProfile`: MQ is $\mathrm{SCPD}_1$ for
     all $s, \varepsilon > 0$, and fails SPD on 2 nodes whenever $s \ge 1$.
   * `isSPDProfile_w2Profile`: Wendland $C^2$ is SPD on $\mathbb{R}^s$ for $s \le 3$ and
     $\varepsilon > 0$, proved via explicit 3D radial Fourier transform computation and Wendland's
     $L^1$ criterion.

## Main declarations

* `Papers.arxiv_2307_07203.IsSPDProfile`, `Papers.arxiv_2307_07203.IsSCPDOfOrder`,
  `Papers.arxiv_2307_07203.scaleProfile`.
* `Papers.arxiv_2307_07203.gaProfile`, `Papers.arxiv_2307_07203.imqProfile`,
  `Papers.arxiv_2307_07203.mqProfile`, `Papers.arxiv_2307_07203.w2Profile`.
* `Papers.arxiv_2307_07203.isSPDProfile_gaProfile`,
  `Papers.arxiv_2307_07203.isSPDProfile_imqProfile`,
  `Papers.arxiv_2307_07203.isSCPDOfOrder_one_mqProfile`,
  `Papers.arxiv_2307_07203.not_isSPDProfile_mqProfile`,
  `Papers.arxiv_2307_07203.isSPDProfile_w2Profile`.

## Source correspondence

* Subsection 2.2: `IsSPDProfile`, `IsSCPDOfOrder`, `scaleProfile`,
  `gaProfile`, `imqProfile`, `mqProfile`, `w2Profile`, and their positive-definiteness and
  regularity properties.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07203

open MeasureTheory Set Filter Function Matrix RadialBasis
open scoped InnerProductSpace Topology ContDiff FourierTransform Matrix ENNReal

/-! ### 1. Strictly Positive Definite and $\mathrm{SCPD}_m$ Radial Profiles -/

/-- A radial profile $\phi : \mathbb{R} \to \mathbb{R}$ is *strictly positive definite* (SPD) on
$\mathbb{R}^s$ if $(x, y) \mapsto \phi(\|x - y\|_2)$ is strictly CPD with respect to $\bot$. -/
def IsSPDProfile (s : ℕ) (φ : ℝ → ℝ) : Prop :=
  Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin s) → ℝ)) (fun x y ↦ φ ‖x - y‖)

theorem isSPDProfile_def (s : ℕ) (φ : ℝ → ℝ) :
    IsSPDProfile s φ = Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin s) → ℝ))
      (fun x y ↦ φ ‖x - y‖) := by rfl

@[simp, grind =] theorem isSPDProfile_iff {s : ℕ} {φ : ℝ → ℝ} :
    IsSPDProfile s φ ↔
      ∀ (N : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin s)), Function.Injective x →
        ∀ c : Fin (N + 1) → ℝ, c ≠ 0 → 0 < ∑ j, ∑ k, c j * c k * φ ‖x j - x k‖ := by
  rw [isSPDProfile_def, Matrix.isStrictlyCPD_iff]
  exact ⟨fun h N x hx c hc ↦ h.2 N x hx c hc (by simp),
    fun h ↦ ⟨fun x y ↦ by rw [norm_sub_rev], fun N x hx c hc _ ↦ h N x hx c hc⟩⟩

/-- A radial profile $\phi : \mathbb{R} \to \mathbb{R}$ is *strictly conditionally positive
definite of order $m$* ($\mathrm{SCPD}_m$) on $\mathbb{R}^s$ if $m = 0$ and $\phi$ is SPD, or
$m \ge 1$ and $(-1)^m \phi(\|x - y\|_2)$ is strictly CPD with respect to $\mathbb{P}_{m-1}^s$. -/
def IsSCPDOfOrder (s m : ℕ) (φ : ℝ → ℝ) : Prop :=
  if m = 0 then IsSPDProfile s φ
  else Matrix.IsStrictlyCPD (euclideanPolySubspace s (m - 1)) (fun x y ↦ (-1 : ℝ) ^ m * φ ‖x - y‖)

theorem isSCPDOfOrder_def (s m : ℕ) (φ : ℝ → ℝ) :
    IsSCPDOfOrder s m φ = if m = 0 then IsSPDProfile s φ else
      Matrix.IsStrictlyCPD (euclideanPolySubspace s (m - 1))
        (fun x y ↦ (-1 : ℝ) ^ m * φ ‖x - y‖) := by rfl

@[simp, grind =] theorem isSCPDOfOrder_zero (s : ℕ) (φ : ℝ → ℝ) :
    IsSCPDOfOrder s 0 φ ↔ IsSPDProfile s φ := by simp [isSCPDOfOrder_def]

theorem isSCPDOfOrder_of_ne_zero {s m : ℕ} (hm : m ≠ 0) (φ : ℝ → ℝ) :
    IsSCPDOfOrder s m φ ↔ Matrix.IsStrictlyCPD (euclideanPolySubspace s (m - 1))
      (fun x y ↦ (-1 : ℝ) ^ m * φ ‖x - y‖) := by simp [isSCPDOfOrder_def, hm]

@[simp, grind =] theorem isSCPDOfOrder_succ (s m : ℕ) (φ : ℝ → ℝ) :
    IsSCPDOfOrder s (m + 1) φ ↔ Matrix.IsStrictlyCPD (euclideanPolySubspace s m)
      (fun x y ↦ (-1 : ℝ) ^ (m + 1) * φ ‖x - y‖) := by simp [isSCPDOfOrder_def]

/-- Shape-parameter rescaling $\phi_\varepsilon(r) = \phi(\varepsilon r)$ of a radial profile. -/
def scaleProfile (ε : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ := φ (ε * r)

theorem scaleProfile_def (ε : ℝ) (φ : ℝ → ℝ) (r : ℝ) : scaleProfile ε φ r = φ (ε * r) := by rfl
@[simp, grind =] theorem scaleProfile_apply (ε : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    scaleProfile ε φ r = φ (ε * r) := by rfl

/-- Shape scaling by any $\varepsilon > 0$ preserves `IsSPDProfile`. -/
theorem IsSPDProfile.scaleProfile {s : ℕ} {φ : ℝ → ℝ} (hφ : IsSPDProfile s φ)
    {ε : ℝ} (hε : 0 < ε) : IsSPDProfile s (Papers.arxiv_2307_07203.scaleProfile ε φ) := by
  rw [isSPDProfile_iff] at hφ ⊢
  intro N x hx c hc
  convert hφ N (fun j ↦ ε • x j) ((smul_right_injective _ hε.ne').comp hx) c hc using 4 with j _ k _
  rw [scaleProfile_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]

/-- Shape scaling by any $\varepsilon > 0$ preserves `IsSCPDOfOrder`. -/
theorem IsSCPDOfOrder.scaleProfile {s m : ℕ} {φ : ℝ → ℝ} (hφ : IsSCPDOfOrder s m φ)
    {ε : ℝ} (hε : 0 < ε) : IsSCPDOfOrder s m (Papers.arxiv_2307_07203.scaleProfile ε φ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact (isSCPDOfOrder_zero s _).mpr (((isSCPDOfOrder_zero s φ).mp hφ).scaleProfile hε)
  · rw [isSCPDOfOrder_of_ne_zero hm, Matrix.isStrictlyCPD_iff] at hφ ⊢
    refine ⟨fun x y ↦ by rw [norm_sub_rev], fun N x hx c hc hann ↦ ?_⟩
    have hann' : ∀ p ∈ euclideanPolySubspace s (m - 1), ∑ j, c j * p (ε • x j) = 0 := fun p hp ↦ by
      have hmem := comp_linearMap_add_mem_euclideanPolySubspace hp (ε • LinearMap.id) 0
      simpa only [LinearMap.smul_apply, LinearMap.id_apply, add_zero] using hann _ hmem
    convert hφ.2 N (fun j ↦ ε • x j) ((smul_right_injective _ hε.ne').comp hx) c hc hann'
      using 4 with j _ k _
    rw [scaleProfile_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]

private noncomputable def euclidZeroPad {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    EuclideanSpace ℝ (Fin s₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s₂) where
  toFun x := WithLp.toLp 2 (fun j : Fin s₂ ↦ if hj : j.1 < s₁ then x ⟨j.1, hj⟩ else 0)
  map_add' x y := by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' r x := by ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]; congr 1
    rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hs)) (Finset.subset_univ _)]
    · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.castLEEmb]
    · intro j _ hj
      have hnot : ¬ j.1 < s₁ := fun hlt ↦ hj (Finset.mem_map.mpr
        ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]

/-- If $\phi$ is SPD on $\mathbb{R}^{s_2}$ and $s_1 \le s_2$, then $\phi$ is SPD on
$\mathbb{R}^{s_1}$. -/
theorem IsSPDProfile.anti_dim {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {φ : ℝ → ℝ}
    (hφ : IsSPDProfile s₂ φ) : IsSPDProfile s₁ φ := by
  rw [isSPDProfile_iff] at hφ ⊢
  intro N x hx c hc
  let ι := euclidZeroPad hs
  convert hφ N (ι ∘ x) (ι.injective.comp hx) c hc using 4 with j _ k _
  simp only [Function.comp_apply, ← ι.map_sub, ι.norm_map]

/-- For an SPD profile $\phi$ and injective nodes $P$, the Gram matrix $\phi(\|P_i - P_j\|_2)$ is
symmetric positive definite. -/
theorem IsSPDProfile.posDef_gram {s : ℕ} {φ : ℝ → ℝ} (hφ : IsSPDProfile s φ)
    {ι : Type*} [Finite ι] {P : ι → EuclideanSpace ℝ (Fin s)} (hP : Function.Injective P) :
    (Matrix.of fun i j : ι ↦ φ ‖P i - P j‖).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [norm_sub_rev], fun c hc ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (hc (Subsingleton.elim c 0)).elim
  · let e : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
      (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin ι).symm
    have hc' : c ∘ e ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by simpa using congrFun h0 (e.symm i))
    refine ((isSPDProfile_iff.mp hφ) _ (P ∘ e) (hP.comp e.injective) (c ∘ e) hc').trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [Function.comp_apply]; ring

/-! ### 2. Canonical RBF Families (GA, IMQ, MQ, W2), Regularity, Supports, and Positivity -/

/-- The Gaussian (GA) radial basis profile $\phi_\varepsilon(r) = \exp(-\varepsilon^2 r^2)$. -/
noncomputable def gaProfile (ε r : ℝ) : ℝ := Real.exp (-(ε ^ 2 * r ^ 2))

theorem gaProfile_def (ε r : ℝ) : gaProfile ε r = Real.exp (-(ε ^ 2 * r ^ 2)) := by rfl
@[simp, grind =] theorem gaProfile_zero_right (ε : ℝ) : gaProfile ε 0 = 1 := by simp [gaProfile_def]
@[simp, grind =] theorem gaProfile_neg_right (ε r : ℝ) : gaProfile ε (-r) = gaProfile ε r := by
  simp [gaProfile_def]
theorem gaProfile_eq_scaleProfile (ε r : ℝ) : gaProfile ε r = scaleProfile ε (gaProfile 1) r := by
  simp only [gaProfile_def, scaleProfile_apply]; congr 1; ring

/-- Bridge between `gaProfile` and `RadialBasis.gaussianKernel`. -/
theorem gaProfile_norm_sub {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (x y : E) :
    gaProfile ε ‖x - y‖ = gaussianKernel (ε ^ 2) x y := by
  rw [gaProfile_def, gaussianKernel_def, neg_mul]

/-- Strict global positivity of `gaProfile`. -/
theorem gaProfile_pos (ε r : ℝ) : 0 < gaProfile ε r := Real.exp_pos _

/-- The Inverse MultiQuadric (IMQ) profile
$\phi_\varepsilon(r) = (1 + \varepsilon^2 r^2)^{-1/2}$. -/
noncomputable def imqProfile (ε r : ℝ) : ℝ := (1 + ε ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ))

theorem imqProfile_def (ε r : ℝ) : imqProfile ε r = (1 + ε ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl
@[simp, grind =] theorem imqProfile_zero_right (ε : ℝ) : imqProfile ε 0 = 1 := by
  simp [imqProfile_def]
@[simp, grind =] theorem imqProfile_neg_right (ε r : ℝ) : imqProfile ε (-r) = imqProfile ε r := by
  simp [imqProfile_def]
theorem imqProfile_eq_scaleProfile (ε r : ℝ) :
    imqProfile ε r = scaleProfile ε (imqProfile 1) r := by
  simp only [imqProfile_def, scaleProfile_apply]; congr 1; ring

/-- Bridge between `imqProfile` and `RadialBasis.inverseMultiquadric`. -/
theorem imqProfile_eq_inverseMultiquadric (ε r : ℝ) :
    imqProfile ε r = inverseMultiquadric 1 (ε * r) := by
  rw [imqProfile_def, inverseMultiquadric_def, unnormalizedMultiquadric_def]; congr 1 <;> ring

/-- Strict global positivity of `imqProfile`. -/
theorem imqProfile_pos (ε r : ℝ) : 0 < imqProfile ε r := Real.rpow_pos_of_pos (by positivity) _

/-- The MultiQuadric (MQ) profile $\phi_\varepsilon(r) = (1 + \varepsilon^2 r^2)^{1/2}$. -/
noncomputable def mqProfile (ε r : ℝ) : ℝ := (1 + ε ^ 2 * r ^ 2) ^ (1 / 2 : ℝ)

theorem mqProfile_def (ε r : ℝ) : mqProfile ε r = (1 + ε ^ 2 * r ^ 2) ^ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem mqProfile_zero_right (ε : ℝ) : mqProfile ε 0 = 1 := by simp [mqProfile_def]
@[simp, grind =] theorem mqProfile_neg_right (ε r : ℝ) : mqProfile ε (-r) = mqProfile ε r := by
  simp [mqProfile_def]
theorem mqProfile_eq_scaleProfile (ε r : ℝ) : mqProfile ε r = scaleProfile ε (mqProfile 1) r := by
  simp only [mqProfile_def, scaleProfile_apply]; congr 1; ring

/-- Bridge between `mqProfile` and `RadialBasis.unnormalizedMultiquadric 1`. -/
theorem mqProfile_eq_unnormalizedMultiquadric (ε r : ℝ) :
    mqProfile ε r = unnormalizedMultiquadric 1 1 (ε * r) := by
  rw [mqProfile_def, unnormalizedMultiquadric_def]; congr 1; ring

/-- Strict global positivity of `mqProfile`. -/
theorem mqProfile_pos (ε r : ℝ) : 0 < mqProfile ε r := Real.rpow_pos_of_pos (by positivity) _

/-- The Wendland $C^2$ (W2) profile
$\phi_\varepsilon(r) = \max(1 - \varepsilon r, 0)^4 (4 \varepsilon r + 1)$. -/
def w2Profile (ε r : ℝ) : ℝ := max (1 - ε * r) 0 ^ 4 * (4 * ε * r + 1)

theorem w2Profile_def (ε r : ℝ) :
    w2Profile ε r = max (1 - ε * r) 0 ^ 4 * (4 * ε * r + 1) := by rfl
@[simp, grind =] theorem w2Profile_zero_right (ε : ℝ) : w2Profile ε 0 = 1 := by simp [w2Profile_def]
theorem w2Profile_eq_scaleProfile (ε r : ℝ) : w2Profile ε r = scaleProfile ε (w2Profile 1) r := by
  simp only [w2Profile_def, scaleProfile_apply]; ring_nf

/-- Continuity of `w2Profile ε` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_w2Profile (ε : ℝ) : Continuous (w2Profile ε) := by
  rw [funext (w2Profile_def ε)]; fun_prop

/-- Bridge between `w2Profile` and `20 * Wendland.wendlandPhi31 (ε * r)`. -/
theorem w2Profile_eq_wendlandPhi31 (ε r : ℝ) :
    w2Profile ε r = 20 * Wendland.wendlandPhi31 (ε * r) := by
  rw [w2Profile_def, Wendland.wendlandPhi31_eq]; ring

/-- For $\varepsilon > 0$, `w2Profile ε` vanishes on $[1 / \varepsilon, \infty)$. -/
theorem w2Profile_of_div_le {ε r : ℝ} (hε : 0 < ε) (hr : 1 / ε ≤ r) : w2Profile ε r = 0 := by
  have h1 : 1 ≤ ε * r := by rwa [div_le_iff₀ hε, mul_comm] at hr
  rw [w2Profile_def, max_eq_right (by linarith)]; ring

/-- For $\varepsilon > 0$ and $r \in [0, 1/\varepsilon)$, `w2Profile ε r` is strictly positive. -/
theorem w2Profile_pos_of_lt {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r < 1 / ε) :
    0 < w2Profile ε r := by
  have h1 : ε * r < 1 := by rwa [lt_div_iff₀ hε, mul_comm] at hr1
  have hnn : 0 ≤ ε * r := mul_nonneg hε.le hr0
  rw [w2Profile_def, max_eq_left (by linarith)]
  exact mul_pos (pow_pos (by linarith) 4) (by linarith)

/-- On $[0, \infty)$ with $\varepsilon > 0$, the open radial support of `w2Profile ε` is
$[0, 1 / \varepsilon)$. -/
theorem support_nonneg_w2Profile {ε : ℝ} (hε : 0 < ε) :
    {r : ℝ | 0 ≤ r ∧ w2Profile ε r ≠ 0} = Set.Ico 0 (1 / ε) := by
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  exact ⟨fun ⟨hr0, hne⟩ ↦ ⟨hr0, lt_of_not_ge fun hge ↦ hne (w2Profile_of_div_le hε hge)⟩,
    fun ⟨hr0, hlt⟩ ↦ ⟨hr0, (w2Profile_pos_of_lt hε hr0 hlt).ne'⟩⟩

/-- On $[0, \infty)$ with $\varepsilon > 0$, the closed radial support of `w2Profile ε` is
$[0, 1 / \varepsilon]$. -/
theorem closure_support_nonneg_w2Profile {ε : ℝ} (hε : 0 < ε) :
    closure {r : ℝ | 0 ≤ r ∧ w2Profile ε r ≠ 0} = Set.Icc 0 (1 / ε) := by
  rw [support_nonneg_w2Profile hε, closure_Ico (div_pos one_pos hε).ne]

/-- Global $C^\infty$ smoothness of $x \mapsto \mathrm{GA}_\varepsilon(\|x\|)$ on $\mathbb{R}^s$. -/
theorem contDiff_gaProfile_norm (s : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin s) ↦ gaProfile ε ‖x‖) :=
  Real.contDiff_exp.comp (contDiff_const.mul (by
    simpa using Shepard.contDiff_norm_rpow_even (s := s) (p := 1))).neg

/-- Global $C^\infty$ smoothness of $x \mapsto \mathrm{IMQ}_\varepsilon(\|x\|)$ on
$\mathbb{R}^s$. -/
theorem contDiff_imqProfile_norm (s : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin s) ↦ imqProfile ε ‖x‖) :=
  (contDiff_const.add (contDiff_const.mul (by
    simpa using Shepard.contDiff_norm_rpow_even (s := s) (p := 1)))).rpow_const_of_ne
    fun _ ↦ by positivity

/-- Global $C^\infty$ smoothness of $x \mapsto \mathrm{MQ}_\varepsilon(\|x\|)$ on $\mathbb{R}^s$. -/
theorem contDiff_mqProfile_norm (s : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin s) ↦ mqProfile ε ‖x‖) :=
  (contDiff_const.add (contDiff_const.mul (by
    simpa using Shepard.contDiff_norm_rpow_even (s := s) (p := 1)))).rpow_const_of_ne
    fun _ ↦ by positivity

/-- Global $C^2$ smoothness of $x \mapsto \mathrm{W2}_\varepsilon(\|x\|)$ on $\mathbb{R}^s$ for
$\varepsilon > 0$. -/
theorem contDiff_w2Profile_norm {s : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin s) ↦ w2Profile ε ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · let g : EuclideanSpace ℝ (Fin s) → ℝ := fun x ↦
      1 - 10 * ε ^ 2 * ‖x‖ ^ ((2 : ℕ) : ℝ) + 20 * ε ^ 3 * ‖x‖ ^ (3 : ℝ) -
        15 * ε ^ 4 * ‖x‖ ^ ((4 : ℕ) : ℝ) + 4 * ε ^ 5 * ‖x‖ ^ (5 : ℝ)
    have hg : ContDiff ℝ 2 g :=
      (((contDiff_const.sub (contDiff_const.mul
            ((Shepard.contDiff_norm_rpow_even (s := s) (p := 1)).of_le (by simp)))).add
          (contDiff_const.mul (Shepard.contDiff_norm_rpow (by norm_num)))).sub
        (contDiff_const.mul
          ((Shepard.contDiff_norm_rpow_even (s := s) (p := 2)).of_le (by simp)))).add
        (contDiff_const.mul (Shepard.contDiff_norm_rpow (by norm_num)))
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin s)) (div_pos one_pos hε)]
      with x hx
    have hlt : ε * ‖x‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx; rwa [lt_div_iff₀ hε, mul_comm] at hx
    have h3 : ‖x‖ ^ (3 : ℝ) = ‖x‖ ^ (3 : ℕ) := by norm_cast
    have h5 : ‖x‖ ^ (5 : ℝ) = ‖x‖ ^ (5 : ℕ) := by norm_cast
    simp only [w2Profile_def, max_eq_left (by linarith : 0 ≤ 1 - ε * ‖x‖), g, Real.rpow_natCast,
      h3, h5]; ring
  · have hfn : (fun x : EuclideanSpace ℝ (Fin s) ↦ w2Profile ε ‖x‖) =
        (fun r : ℝ ↦ 20 * Wendland.wendlandPhi31 |r|) ∘ (fun x ↦ ε * ‖x‖) :=
      funext fun x ↦ by
        rw [Function.comp_apply, abs_of_nonneg (mul_nonneg hε.le (norm_nonneg x)),
          w2Profile_eq_wendlandPhi31]
    rw [hfn]
    exact (contDiff_const.mul Wendland.contDiff_wendlandPhi31_abs).contDiffAt.comp x₀
      (contDiffAt_const.mul (contDiffAt_id.norm ℝ hx₀))

/-- **Strict positive definiteness of the Gaussian RBF (`gaProfile`)** for $\varepsilon > 0$. -/
theorem isSPDProfile_gaProfile {s : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsSPDProfile s (gaProfile ε) := by
  rw [isSPDProfile_def, show (fun x y : EuclideanSpace ℝ (Fin s) ↦ gaProfile ε ‖x - y‖) =
    gaussianKernel (ε ^ 2) from funext fun x ↦ funext fun y ↦ gaProfile_norm_sub ε x y]
  exact isStrictlyCPD_bot_gaussianKernel (sq_pos_of_pos hε)

private lemma pos_of_laplace_gaussian_rep {s N : ℕ}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin s)} (hx : Function.Injective x)
    {c : Fin (N + 1) → ℝ} (hc : c ≠ 0) {w : ℝ → ℝ} (hw : ∀ t > 0, 0 < w t)
    {K : ℝ → ℝ → ℝ} (hK_int : ∀ j k, IntegrableOn (K (‖x j - x k‖ ^ 2)) (Set.Ioi 0))
    (hK_sum : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∑ j, ∑ k, c j * c k * K (‖x j - x k‖ ^ 2) t =
        w t * ∑ j, ∑ k, c j * c k * gaussianKernel t (x j) (x k)) :
    0 < ∑ j, ∑ k, c j * c k * ∫ t in Set.Ioi (0 : ℝ), K (‖x j - x k‖ ^ 2) t := by
  let G : ℝ → ℝ := fun t ↦ w t * ∑ j, ∑ k, c j * c k * gaussianKernel t (x j) (x k)
  have hterm : ∀ j k, IntegrableOn (fun t ↦ c j * c k * K (‖x j - x k‖ ^ 2) t) (Set.Ioi 0) :=
    fun j k ↦ (hK_int j k).const_mul _
  have hsum_int : IntegrableOn
      (fun t ↦ ∑ j, ∑ k, c j * c k * K (‖x j - x k‖ ^ 2) t) (Set.Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm j k
  have hG_int : IntegrableOn G (Set.Ioi 0) := hsum_int.congr_fun hK_sum measurableSet_Ioi
  have hident : (∑ j, ∑ k, c j * c k * ∫ t in Set.Ioi (0 : ℝ), K (‖x j - x k‖ ^ 2) t) =
      ∫ t in Set.Ioi (0 : ℝ), G t := by
    calc
      (∑ j, ∑ k, c j * c k * ∫ t in Set.Ioi (0 : ℝ), K (‖x j - x k‖ ^ 2) t)
          = ∑ j, ∑ k, ∫ t in Set.Ioi (0 : ℝ), c j * c k * K (‖x j - x k‖ ^ 2) t :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              (integral_const_mul _ _).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), ∑ j, ∑ k, c j * c k * K (‖x j - x k‖ ^ 2) t := by
            symm
            rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm j k]
            exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hterm j k
      _ = ∫ t in Set.Ioi (0 : ℝ), G t := setIntegral_congr_fun measurableSet_Ioi hK_sum
  have hG_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < G t := fun t ht ↦
    mul_pos (hw t (Set.mem_Ioi.mp ht))
      ((Matrix.isStrictlyCPD_iff.mp (isStrictlyCPD_bot_gaussianKernel (Set.mem_Ioi.mp ht))).2
        N x hx c hc (by simp))
  rw [hident, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hG_pos t ht).le) hG_int]
  exact lt_of_lt_of_le (by simp) (measure_mono fun t ht ↦ ⟨(hG_pos t ht).ne', ht⟩)

private lemma laplace_inv_sqrt_one_add {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + u) * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + u) * t) =
        Real.sqrt Real.pi * (1 + u) ^ (-(1 / 2 : ℝ)) := by
  have hb : 0 < 1 + u := by linarith
  have hval : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + u) * t) =
      Real.sqrt Real.pi * (1 + u) ^ (-(1 / 2 : ℝ)) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2 : ℝ)) (b := 1 + u)
      zero_lt_one (by norm_num) hb
    rw [show (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + u) * t)) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + u) * t ^ (1 : ℝ)) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one], h,
      show (-(1 / 2 : ℝ) + 1) / 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      show -(-(1 / 2 : ℝ) + 1) / 1 = -(1 / 2 : ℝ) by norm_num]; ring
  have hpos : 0 < Real.sqrt Real.pi * (1 + u) ^ (-(1 / 2 : ℝ)) :=
    mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.rpow_pos_of_pos hb _)
  exact ⟨by_contra fun hnot ↦ hpos.ne' (hval.symm.trans (integral_undef hnot)), hval⟩

/-- **Strict positive definiteness of the Inverse MultiQuadric RBF (`imqProfile`)** for
$\varepsilon > 0$. -/
theorem isSPDProfile_imqProfile {s : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsSPDProfile s (imqProfile ε) := by
  suffices h1 : IsSPDProfile s (imqProfile 1) by
    convert h1.scaleProfile hε using 1; ext r; exact imqProfile_eq_scaleProfile ε r
  rw [isSPDProfile_iff]; intro N x hx c hc
  have hpos := pos_of_laplace_gaussian_rep hx hc
    (w := fun t ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t))
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
    (K := fun u t ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + u) * t))
    (fun _ _ ↦ (laplace_inv_sqrt_one_add (sq_nonneg _)).1)
    (fun t _ ↦ by
      simp only [gaussianKernel_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [show -(1 + ‖x j - x k‖ ^ 2) * t = -t + (-t * ‖x j - x k‖ ^ 2) by ring, Real.exp_add]
        ring)
  have heq : (∑ j, ∑ k, c j * c k *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + ‖x j - x k‖ ^ 2) * t)) =
      Real.sqrt Real.pi * ∑ j, ∑ k, c j * c k * imqProfile 1 ‖x j - x k‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(laplace_inv_sqrt_one_add (sq_nonneg _)).2, imqProfile_def]; ring_nf
  exact pos_of_mul_pos_right (heq ▸ hpos) (Real.sqrt_pos.mpr Real.pi_pos).le

private lemma laplace_sqrt_one_add_sub_one {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-u * t)) * Real.exp (-t))
      (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-u * t)) * Real.exp (-t) =
      2 * Real.sqrt Real.pi * ((1 + u) ^ (1 / 2 : ℝ) - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + p.1) * p.2)
  have hdom : IntegrableOn
      (fun p : ℝ × ℝ ↦ (1 : ℝ) • (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 + 0) * p.2)))
      (Set.Ioc 0 u ×ˢ Set.Ioi 0) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).smul_prod
      (laplace_inv_sqrt_one_add le_rfl).1
  have hF₂_int : IntegrableOn F₂ (Set.Ioc 0 u ×ˢ Set.Ioi 0) (volume.prod volume) := by
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable (fun p hp ↦
        ((continuousAt_snd.rpow_const (Or.inl (Set.mem_Ioi.mp hp.2).ne')).mul
          (by fun_prop : Continuous fun q : ℝ × ℝ ↦ Real.exp (-(1 + q.1) * q.2)).continuousAt
        ).continuousWithinAt) (measurableSet_Ioc.prod measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with ⟨s, t⟩ ⟨hs, ht⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
      (Real.exp_nonneg _)), one_smul]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hs.1, Set.mem_Ioi.mp ht]))
      (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
  have hlhs : ∫ p in Set.Ioc 0 u ×ˢ Set.Ioi 0, F₂ p ∂volume.prod volume =
      2 * Real.sqrt Real.pi * ((1 + u) ^ (1 / 2 : ℝ) - 1) := by
    rw [setIntegral_prod F₂ hF₂_int, setIntegral_congr_fun measurableSet_Ioc
        (fun s hs ↦ (laplace_inv_sqrt_one_add hs.1.le).2),
      ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const_mul]
    have hcongr : (∫ s in (0 : ℝ)..u, (1 + s) ^ (-(1 / 2 : ℝ))) =
        ∫ s in (0 : ℝ)..u, (1 + |s|) ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hu] at hs; rw [abs_of_nonneg hs.1]
    have hint_s : IntervalIntegrable (fun s : ℝ ↦ (1 + |s|) ^ (-(1 / 2 : ℝ))) volume 0 u :=
      (Continuous.intervalIntegrable (by
        exact (continuous_const.add continuous_abs).rpow_const fun s ↦
          Or.inl (by positivity : 0 < 1 + |s|).ne') 0 u)
    rw [hcongr, ← hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ 2 * (1 + s) ^ (1 / 2 : ℝ))
      (fun s hs ↦ by
        rw [Set.uIcc_of_le hu] at hs
        convert (((hasDerivAt_id' s).const_add 1).rpow_const
          (p := (1 / 2 : ℝ)) (Or.inl (by linarith [hs.1]))).const_mul 2 using 1
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring)
      (hint_s.congr fun s hs ↦ by rw [Set.uIoc_of_le hu] at hs; rw [abs_of_pos hs.1])]
    norm_num; ring
  have hrhs : ∫ p in Set.Ioc 0 u ×ˢ Set.Ioi 0, F₂ p ∂volume.prod volume =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-u * t)) * Real.exp (-t) := by
    rw [← setIntegral_prod_swap, setIntegral_prod (fun z : ℝ × ℝ ↦ F₂ z.swap) hF₂_int.swap]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    simp only [Prod.swap_prod_mk]
    rw [← intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -(t ^ (-(3 / 2 : ℝ))) * Real.exp (-(1 + s) * t))
        (fun s _ ↦ by
          convert ((((hasDerivAt_id' s).const_add 1).fun_neg.mul_const t).exp).const_mul
            (-(t ^ (-(3 / 2 : ℝ)))) using 1
          dsimp [F₂]
          rw [show -(t ^ (-(3 / 2 : ℝ))) * (Real.exp (-(1 + s) * t) * (-1 * t)) =
            (t ^ (-(3 / 2 : ℝ)) * t ^ (1 : ℝ)) * Real.exp (-(1 + s) * t) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add htpos]; norm_num)
        ((by dsimp [F₂]; fun_prop : Continuous fun s ↦ F₂ (s, t)).intervalIntegrable 0 u)]
    rw [show -(1 + u) * t = -u * t + (-t) by ring, show -(1 + (0 : ℝ)) * t = -t by ring,
      Real.exp_add]; ring
  have hval : ∫ t in Set.Ioi (0 : ℝ),
      t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-u * t)) * Real.exp (-t) =
      2 * Real.sqrt Real.pi * ((1 + u) ^ (1 / 2 : ℝ) - 1) := hrhs.symm.trans hlhs
  have hpos : 0 < 2 * Real.sqrt Real.pi * ((1 + u) ^ (1 / 2 : ℝ) - 1) :=
    mul_pos (by positivity) (sub_pos.mpr (by
      simpa using Real.rpow_lt_rpow zero_le_one (by linarith : (1 : ℝ) < 1 + u) (by norm_num)))
  exact ⟨by_contra fun hnot ↦ hpos.ne' (hval.symm.trans (integral_undef hnot)), hval⟩

/-- **Strict conditional positive definiteness of order $1$ (`IsSCPDOfOrder s 1`) for the
MultiQuadric RBF (`mqProfile`)** for $\varepsilon > 0$. -/
theorem isSCPDOfOrder_one_mqProfile {s : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsSCPDOfOrder s 1 (mqProfile ε) := by
  suffices h1 : IsSCPDOfOrder s 1 (mqProfile 1) by
    convert h1.scaleProfile hε using 1; ext r; exact mqProfile_eq_scaleProfile ε r
  rw [isSCPDOfOrder_succ, Matrix.isStrictlyCPD_iff]
  refine ⟨fun x y ↦ by rw [norm_sub_rev], fun N x hx c hc hann ↦ ?_⟩
  have hc0 : ∑ j, c j = 0 := by
    simpa using hann (fun _ ↦ 1) (const_mem_euclideanPolySubspace s 0 1)
  have hcsq : ∑ j, ∑ k, c j * c k = 0 := by
    have h : (∑ j, c j) ^ 2 = ∑ j, ∑ k, c j * c k := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    linarith [sq_eq_zero_iff.mpr hc0]
  have hpos := pos_of_laplace_gaussian_rep hx hc
    (w := fun t ↦ t ^ (-(3 / 2 : ℝ)) * Real.exp (-t))
    (fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
    (K := fun u t ↦ -(t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-u * t)) * Real.exp (-t)))
    (fun _ _ ↦ (laplace_sqrt_one_add_sub_one (sq_nonneg _)).1.neg)
    (fun t _ ↦ by
      have hsplit : (∑ j, ∑ k, c j * c k *
          -(t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-‖x j - x k‖ ^ 2 * t)) * Real.exp (-t))) =
          t ^ (-(3 / 2 : ℝ)) * Real.exp (-t) *
            ((∑ j, ∑ k, c j * c k * gaussianKernel t (x j) (x k)) - ∑ j, ∑ k, c j * c k) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [gaussianKernel_def, show -‖x j - x k‖ ^ 2 * t = -t * ‖x j - x k‖ ^ 2 by ring]; ring
      rw [hsplit, hcsq, sub_zero])
  have heq : (∑ j, ∑ k, c j * c k * ∫ t in Set.Ioi (0 : ℝ),
      -(t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-‖x j - x k‖ ^ 2 * t)) * Real.exp (-t))) =
      2 * Real.sqrt Real.pi *
        ∑ j, ∑ k, c j * c k * ((-1 : ℝ) ^ 1 * mqProfile 1 ‖x j - x k‖) := by
    have h1 : (∑ j, ∑ k, c j * c k * ∫ t in Set.Ioi (0 : ℝ),
        -(t ^ (-(3 / 2 : ℝ)) * (1 - Real.exp (-‖x j - x k‖ ^ 2 * t)) * Real.exp (-t))) =
        2 * Real.sqrt Real.pi *
          ((∑ j, ∑ k, c j * c k * ((-1 : ℝ) ^ 1 * mqProfile 1 ‖x j - x k‖)) +
            ∑ j, ∑ k, c j * c k) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_neg, (laplace_sqrt_one_add_sub_one (sq_nonneg _)).2, mqProfile_def]; ring_nf
    rw [h1, hcsq, add_zero]
  exact pos_of_mul_pos_right (heq ▸ hpos) (by positivity)

/-- **Sharpness of $\mathrm{SCPD}_1$ for MultiQuadrics**: for $s \ge 1$ and $\varepsilon > 0$,
`mqProfile ε` is *not* strictly positive definite (`¬ IsSPDProfile s (mqProfile ε)`). -/
theorem not_isSPDProfile_mqProfile {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsSPDProfile s (mqProfile ε) := by
  intro hspd
  let e₀ : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single ⟨0, hs⟩ 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 : (e₀ ⟨0, hs⟩ : ℝ) = 0 := by rw [h0]; simp
    simp [e₀] at h1
  let x : Fin 2 → EuclideanSpace ℝ (Fin s) := ![0, e₀]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij he₀.symm | exact absurd hij he₀
  let c : Fin 2 → ℝ := ![1, -1]
  have hc : c ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hann : ∀ p ∈ euclideanPolySubspace s 0, ∑ j, c j * p (x j) = 0 := fun p hp ↦ by
    induction hp using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨α, rfl⟩ := hu
      have hα0 : α.1 = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero ((Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans α.2)
      simp [hα0, c]
    | zero => simp
    | add u v _ _ hu hv => simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hv]
    | smul r u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_left_comm r, ← Finset.mul_sum, hu, mul_zero]
  have hpos1 := (isSPDProfile_iff.mp hspd) 1 x hx c hc
  have hpos2 := (Matrix.isStrictlyCPD_iff.mp
    ((isSCPDOfOrder_succ s 0 (mqProfile ε)).mp (isSCPDOfOrder_one_mqProfile hε))).2
    1 x hx c hc hann
  have hneg : (∑ j, ∑ k, c j * c k * ((-1 : ℝ) ^ 1 * mqProfile ε ‖x j - x k‖)) =
      -(∑ j, ∑ k, c j * c k * mqProfile ε ‖x j - x k‖) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-! ### 3. Strict Positive Definiteness of Wendland's $C^2$ RBF (`w2Profile`) for $s \le 3$ -/

private noncomputable def cosPartial : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => cosPartial m x + (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)

private noncomputable def sinPartial : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => sinPartial m x + (-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)

private lemma cosPartial_succ_zero (m : ℕ) : cosPartial (m + 1) 0 = 1 := by
  induction m with
  | zero => simp [cosPartial]
  | succ m ih =>
    change cosPartial (m + 1) 0 +
      (-1 : ℝ) ^ (m + 1) * 0 ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) = 1
    rw [ih, zero_pow (by omega : 2 * (m + 1) ≠ 0)]; simp

private lemma sinPartial_zero (m : ℕ) : sinPartial m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sinPartial, ih]

private lemma hasDerivAt_sinPartial (m : ℕ) (x : ℝ) :
    HasDerivAt (sinPartial m) (cosPartial m x) x := by
  induction m with
  | zero => exact hasDerivAt_const x 0
  | succ m ih =>
    refine ih.fun_add ?_
    convert (((hasDerivAt_pow (2 * m + 1) x).const_mul ((-1 : ℝ) ^ m)).div_const
      ((2 * m + 1).factorial : ℝ)) using 1
    rw [Nat.factorial_succ]; push_cast
    have h1 : ((2 * m + 1 : ℝ)) ≠ 0 := by positivity
    have h2 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

private lemma hasDerivAt_cosPartial_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (cosPartial (m + 1)) (-sinPartial m x) x := by
  induction m with
  | zero => simpa [cosPartial, sinPartial] using hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    have hterm : HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ (m + 1) * t ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ))
        (-((-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))) x := by
      convert (((hasDerivAt_pow (2 * m + 2) x).const_mul ((-1 : ℝ) ^ (m + 1))).div_const
        ((2 * m + 2).factorial : ℝ)) using 1
      rw [Nat.factorial_succ (2 * m + 1), pow_succ (-1 : ℝ)]; push_cast
      have h1 : ((2 * m + 1 + 1 : ℝ)) ≠ 0 := by positivity
      have h2 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2]; ring
    refine (ih.fun_add hterm).congr_deriv ?_
    change -sinPartial m x + -((-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) =
      -(sinPartial m x + (-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))
    ring

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, 0 ≤ y → 0 ≤ f' y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [(hd y).deriv]; exact hf' y (interior_subset hy))
  simpa [hf0] using hmono Set.self_mem_Ici hx hx

private lemma cos_sin_alternating_bounds (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ (m + 1) * (Real.cos x - cosPartial (m + 1) x) ∧
      0 ≤ (-1 : ℝ) ^ (m + 1) * (Real.sin x - sinPartial (m + 1) x) := by
  induction m generalizing x with
  | zero =>
    have hc : ∀ y : ℝ, 0 ≤ (-1 : ℝ) ^ 1 * (Real.cos y - cosPartial 1 y) := fun y ↦ by
      rw [show cosPartial 1 y = 1 by simp [cosPartial]]; linarith [Real.cos_le_one y]
    exact ⟨hc x, nonneg_of_deriv_nonneg
      (f := fun y ↦ (-1 : ℝ) ^ 1 * (Real.sin y - sinPartial 1 y)) (by simp [sinPartial_zero])
      (fun y ↦ ((Real.hasDerivAt_sin y).fun_sub (hasDerivAt_sinPartial 1 y)).const_mul _)
      (fun y _ ↦ hc y) hx⟩
  | succ m ih =>
    have hc : ∀ y, 0 ≤ y → 0 ≤ (-1 : ℝ) ^ (m + 2) * (Real.cos y - cosPartial (m + 2) y) :=
      fun y hy ↦ nonneg_of_deriv_nonneg
        (f := fun t ↦ (-1 : ℝ) ^ (m + 2) * (Real.cos t - cosPartial (m + 2) t))
        (by simp [cosPartial_succ_zero (m + 1)])
        (fun t ↦ by
          convert (((Real.hasDerivAt_cos t).fun_sub
            (hasDerivAt_cosPartial_succ (m + 1) t)).const_mul ((-1 : ℝ) ^ (m + 2))) using 1
          rw [pow_succ (-1 : ℝ) (m + 1)]; ring)
        (fun t ht ↦ (ih ht).2) hy
    exact ⟨hc x hx, nonneg_of_deriv_nonneg
      (f := fun t ↦ (-1 : ℝ) ^ (m + 2) * (Real.sin t - sinPartial (m + 2) t))
      (by simp [sinPartial_zero])
      (fun t ↦ ((Real.hasDerivAt_sin t).fun_sub (hasDerivAt_sinPartial (m + 2) t)).const_mul _)
      hc hx⟩

private noncomputable def w2FreqPoly (q : ℝ) : ℝ :=
  4 * q ^ 2 - q ^ 2 * Real.cos q + 9 * q * Real.sin q - 24 * (1 - Real.cos q)

private lemma w2FreqPoly_pos {q : ℝ} (hq : 0 < q) : 0 < w2FreqPoly q := by
  rcases le_or_gt (21 / 5 : ℝ) q with hge | hlt
  · rw [show w2FreqPoly q = 3 * q ^ 2 + (q ^ 2 - 24) * (1 - Real.cos q) + 9 * q * Real.sin q by
      unfold w2FreqPoly; ring]
    have hc1 := Real.cos_le_one q; have hc2 := Real.neg_one_le_cos q
    have hs1 := Real.neg_one_le_sin q
    rcases le_or_gt 24 (q ^ 2) with h24 | h24 <;> nlinarith
  · obtain ⟨hcos, hsin⟩ := cos_sin_alternating_bounds 5 hq.le
    dsimp [cosPartial, sinPartial, Nat.factorial] at hcos hsin; norm_num at hcos hsin
    have hlow : q ^ 8 * (1 / 5040 - q ^ 2 / 151200 + 2 / 39916800 * q ^ 4) ≤ w2FreqPoly q := by
      unfold w2FreqPoly; have h24 : 0 < 24 - q ^ 2 := by nlinarith
      nlinarith
    have hpoly : 0 < 1 / 5040 - q ^ 2 / 151200 + (2 / 39916800 : ℝ) * q ^ 4 := by
      have hsq : q ^ 2 < 25 := by nlinarith
      have h4 : 0 ≤ q ^ 4 := by positivity
      linarith
    exact lt_of_lt_of_le (mul_pos (pow_pos hq 8) hpoly) hlow

private lemma integral_w2Slice_cos (q : ℝ) :
    q ^ 8 * (∫ z in (0 : ℝ)..1, (1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1) * Real.cos (q * z)) =
      1680 * w2FreqPoly q := by
  let A : ℝ → ℝ := fun u ↦
    q ^ 7 * (14 * u ^ 5 - 21 * u ^ 6 + 8 * u ^ 7) -
      q ^ 5 * (280 * u ^ 3 - 630 * u ^ 4 + 336 * u ^ 5) +
      q ^ 3 * (1680 * u - 7560 * u ^ 2 + 6720 * u ^ 3) - q * (-15120 + 40320 * u)
  let B : ℝ → ℝ := fun u ↦
    q ^ 6 * (-70 * u ^ 4 + 126 * u ^ 5 - 56 * u ^ 6) -
      q ^ 4 * (-840 * u ^ 2 + 2520 * u ^ 3 - 1680 * u ^ 4) +
      q ^ 2 * (-1680 + 15120 * u - 20160 * u ^ 2) + 40320
  let Ψ : ℝ → ℝ := fun z ↦ Real.sin (q * z) * A (1 - z) + Real.cos (q * z) * B (1 - z)
  have hΨ : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt Ψ (q ^ 8 * ((1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1) * Real.cos (q * z))) z := by
    intro z _
    have hu : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
    have hA : HasDerivAt (fun s ↦ A (1 - s))
        (-(q ^ 7 * (70 * (1 - z) ^ 4 - 126 * (1 - z) ^ 5 + 56 * (1 - z) ^ 6) -
          q ^ 5 * (840 * (1 - z) ^ 2 - 2520 * (1 - z) ^ 3 + 1680 * (1 - z) ^ 4) +
          q ^ 3 * (1680 - 15120 * (1 - z) + 20160 * (1 - z) ^ 2) - q * 40320)) z := by
      dsimp [A]
      convert ((((hu.pow 5).const_mul 14 |>.sub ((hu.pow 6).const_mul 21) |>.add
            ((hu.pow 7).const_mul 8)).const_mul (q ^ 7)).sub
          ((((hu.pow 3).const_mul 280 |>.sub ((hu.pow 4).const_mul 630) |>.add
            ((hu.pow 5).const_mul 336)).const_mul (q ^ 5))) |>.add
          (((hu.const_mul 1680 |>.sub ((hu.pow 2).const_mul 7560) |>.add
            ((hu.pow 3).const_mul 6720)).const_mul (q ^ 3))) |>.sub
          (((hasDerivAt_const z (-15120 : ℝ)).add (hu.const_mul 40320)).const_mul q)) using 1
      norm_num; ring
    have hB : HasDerivAt (fun s ↦ B (1 - s))
        (-(q ^ 6 * (-280 * (1 - z) ^ 3 + 630 * (1 - z) ^ 4 - 336 * (1 - z) ^ 5) -
          q ^ 4 * (-1680 * (1 - z) + 7560 * (1 - z) ^ 2 - 6720 * (1 - z) ^ 3) +
          q ^ 2 * (15120 - 40320 * (1 - z)))) z := by
      dsimp [B]
      convert (((((hu.pow 4).const_mul (-70) |>.add ((hu.pow 5).const_mul 126) |>.sub
            ((hu.pow 6).const_mul 56)).const_mul (q ^ 6)).sub
          ((((hu.pow 2).const_mul (-840) |>.add ((hu.pow 3).const_mul 2520) |>.sub
            ((hu.pow 4).const_mul 1680)).const_mul (q ^ 4))) |>.add
          ((((hasDerivAt_const z (-1680 : ℝ)).add (hu.const_mul 15120) |>.sub
            ((hu.pow 2).const_mul 20160)).const_mul (q ^ 2)))).add_const 40320) using 1
      norm_num; ring
    convert ((by simpa [mul_comm] using ((hasDerivAt_id z).const_mul q).sin :
        HasDerivAt (fun s ↦ Real.sin (q * s)) (q * Real.cos (q * z)) z).mul hA).add
      ((by simpa [mul_comm] using ((hasDerivAt_id z).const_mul q).cos :
        HasDerivAt (fun s ↦ Real.cos (q * s)) (-(q * Real.sin (q * z))) z).mul hB) using 1
    dsimp [A, B]; ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  dsimp [Ψ, A, B]; unfold w2FreqPoly
  simp only [mul_zero, mul_one, Real.sin_zero, Real.cos_zero, sub_self, sub_zero]; ring

private lemma integral_w2Profile_slice (z : ℝ) :
    (∫ q : ℝ × ℝ, w2Profile 1 √(z ^ 2 + q.1 ^ 2 + q.2 ^ 2)) =
      (Real.pi / 7) * max (1 - |z|) 0 ^ 5 * (8 * z ^ 2 + 5 * |z| + 1) := by
  rcases le_or_gt 1 |z| with hz | hz
  · have hzero : ∀ q : ℝ × ℝ, w2Profile 1 √(z ^ 2 + q.1 ^ 2 + q.2 ^ 2) = 0 := fun q ↦ by
      refine w2Profile_of_div_le one_pos ?_; rw [div_one]; rw [← Real.sqrt_sq_eq_abs] at hz
      exact hz.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg q.1, sq_nonneg q.2]))
    simp [hzero, max_eq_right (sub_nonpos.mpr hz)]
  · rw [← integral_comp_polarCoord_symm]
    have hpolar : Set.EqOn
        (fun p : ℝ × ℝ ↦ p.1 • w2Profile 1 √(z ^ 2 + (polarCoord.symm p).1 ^ 2 +
          (polarCoord.symm p).2 ^ 2))
        (fun p : ℝ × ℝ ↦ (p.1 * w2Profile 1 √(z ^ 2 + p.1 ^ 2)) * (1 : ℝ))
        polarCoord.target := fun p _ ↦ by
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]; congr 3
      calc
        z ^ 2 + (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = z ^ 2 + p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = z ^ 2 + p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar, polarCoord_target,
      Measure.volume_eq_prod,
      setIntegral_prod_mul (fun ρ : ℝ ↦ ρ * w2Profile 1 √(z ^ 2 + ρ ^ 2)) (fun _ : ℝ ↦ (1 : ℝ))]
    have hθ : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
      have hpi2 : 0 ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
      simp only [setIntegral_const, Real.volume_Ioo, Measure.real, ENNReal.toReal_ofReal hpi2,
        smul_eq_mul, mul_one]; ring
    let R : ℝ := √(1 - z ^ 2)
    have hz2 : z ^ 2 < 1 := by nlinarith [abs_lt.mp hz]
    have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
    have hsplit : (∫ ρ in Set.Ioi (0 : ℝ), ρ * w2Profile 1 √(z ^ 2 + ρ ^ 2)) =
        ∫ ρ in (0 : ℝ)..R, ρ * ((1 - √(z ^ 2 + ρ ^ 2)) ^ 4 * (4 * √(z ^ 2 + ρ ^ 2) + 1)) := by
      have hzero_tail : ∀ ρ ∈ Set.Ioi R, ρ * w2Profile 1 √(z ^ 2 + ρ ^ 2) = 0 := fun ρ hρ ↦ by
        have hlt := mul_self_lt_mul_self hR.le (Set.mem_Ioi.mp hρ)
        rw [Real.mul_self_sqrt (by linarith)] at hlt
        have h1 : 1 / 1 ≤ √(z ^ 2 + ρ ^ 2) := by
          rw [div_one]; exact Real.one_le_sqrt.mpr (by nlinarith)
        rw [w2Profile_of_div_le one_pos h1, mul_zero]
      have hint_tail : IntegrableOn (fun ρ : ℝ ↦ ρ * w2Profile 1 √(z ^ 2 + ρ ^ 2)) (Set.Ioi R) :=
        (integrableOn_zero (s := Set.Ioi R)).congr_fun (fun ρ hρ ↦ (hzero_tail ρ hρ).symm)
          measurableSet_Ioi
      rw [(Set.Ioc_union_Ioi_eq_Ioi hR.le).symm,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (by fun_prop : Continuous _).integrableOn_Ioc hint_tail,
        setIntegral_eq_zero_of_forall_eq_zero hzero_tail, add_zero,
        ← intervalIntegral.integral_of_le hR.le]
      refine intervalIntegral.integral_congr_ae (.of_forall fun ρ hρ ↦ ?_)
      rw [Set.uIoc_of_le hR.le] at hρ
      have hle1 : √(z ^ 2 + ρ ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]
        have hle := mul_self_le_mul_self hρ.1.le hρ.2
        rw [Real.mul_self_sqrt (by linarith)] at hle; linarith
      simp only [w2Profile_def, one_mul, max_eq_left (sub_nonneg.mpr hle1)]; ring
    let Φ : ℝ → ℝ := fun ρ ↦
      -(1 / 14 : ℝ) * (1 - √(z ^ 2 + ρ ^ 2)) ^ 5 *
        (8 * √(z ^ 2 + ρ ^ 2) ^ 2 + 5 * √(z ^ 2 + ρ ^ 2) + 1)
    have hΦ_deriv : ∀ ρ ∈ Set.Ioo 0 R, HasDerivAt Φ
        (ρ * ((1 - √(z ^ 2 + ρ ^ 2)) ^ 4 * (4 * √(z ^ 2 + ρ ^ 2) + 1))) ρ := fun ρ hρ ↦ by
      have hpos : 0 < z ^ 2 + ρ ^ 2 := by nlinarith [hρ.1]
      have hs_ne : √(z ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hquad : HasDerivAt (fun t : ℝ ↦ z ^ 2 + t ^ 2) (2 * ρ) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).const_add (z ^ 2)
      have hsqrt : HasDerivAt (fun t : ℝ ↦ √(z ^ 2 + t ^ 2)) (ρ / √(z ^ 2 + ρ ^ 2)) ρ := by
        convert hquad.sqrt hpos.ne' using 1; field_simp [hs_ne]
      dsimp [Φ]
      convert (((hsqrt.const_sub 1).fun_pow 5).const_mul (-(1 / 14 : ℝ))).mul
        ((((hsqrt.fun_pow 2).const_mul 8).fun_add (hsqrt.const_mul 5)).add_const 1) using 1
      field_simp [hs_ne]; ring
    rw [hθ, hsplit, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
      (by dsimp [Φ]; fun_prop) hΦ_deriv ((by fun_prop : Continuous _).intervalIntegrable 0 R)]
    have hR_sq : z ^ 2 + R ^ 2 = 1 := by dsimp [R]; rw [Real.sq_sqrt (by linarith)]; ring
    simp only [Φ, hR_sq, Real.sqrt_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, zero_sub, add_zero, Real.sqrt_sq_eq_abs, sq_abs,
      max_eq_left (sub_nonneg.mpr hz.le)]
    ring

private lemma hasCompactSupport_w2_three :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ (w2Profile 1 ‖x‖ : ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦
    Metric.mem_closedBall.mpr <| dist_zero_right x ▸ le_of_not_gt fun hgt ↦ hx (by
      have h1 : 1 / 1 ≤ ‖x‖ := by rw [div_one]; exact hgt.le
      simp [w2Profile_of_div_le one_pos h1])

private lemma fourier_w2Profile_three {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (w2Profile 1 ‖x‖ : ℂ)) ξ =
      (((480 * Real.pi / (2 * Real.pi * ‖ξ‖) ^ 8) * w2FreqPoly (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ) := by
  let V := EuclideanSpace ℝ (Fin 3)
  let F : V → ℂ := fun x ↦ (w2Profile 1 ‖x‖ : ℂ)
  let q : ℝ := 2 * Real.pi * ‖ξ‖
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hq_pos : 0 < q := by positivity
  have hF_int : Integrable F :=
    (by dsimp [F]; fun_prop : Continuous F).integrable_of_hasCompactSupport
      hasCompactSupport_w2_three
  rw [TauCeti.fourier_eq_re_of_map_neg_eq_conj F (fun v ↦ by simp [F]) ξ]; congr 1
  rw [TauCeti.fourier_eq_integral_fourierAtom_mul F ξ]
  have hatom_int : Integrable (fun v : V ↦ TauCeti.fourierAtom ξ v * F v) :=
    hF_int.bdd_mul (TauCeti.continuous_fourierAtom ξ).aestronglyMeasurable
      (.of_forall fun v ↦ (TauCeti.norm_fourierAtom ξ v).le)
  have hre : (∫ v : V, TauCeti.fourierAtom ξ v * F v).re =
      ∫ v : V, w2Profile 1 ‖v‖ * Real.cos (2 * Real.pi * ⟪ξ, v⟫_ℝ) := by
    rw [← RCLike.re_to_complex, ← integral_re hatom_int]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [TauCeti.fourierAtom_apply, show -2 * (Real.pi : ℂ) * Complex.I * (⟪v, ξ⟫_ℝ : ℂ) =
      ((-(2 * Real.pi * ⟪ξ, v⟫_ℝ) : ℝ) : ℂ) * Complex.I by rw [real_inner_comm]; push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
    simp only [F, RCLike.re_to_complex, add_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre]
  let u₀ : V := (‖ξ‖⁻¹) • ξ
  have horth : Orthonormal ℝ (fun _ : ({0} : Set (Fin 3)) ↦ u₀) :=
    orthonormal_iff_ite.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
      have hij : (⟨i, hi⟩ : ({0} : Set (Fin 3))) = ⟨j, hj⟩ :=
        Subtype.ext ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)
      simp only [hij, ↓reduceIte, real_inner_self_eq_norm_sq]; dsimp only [u₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne',
        one_pow]
  obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (s := ({0} : Set (Fin 3))) (v := fun _ ↦ u₀) (by simp [V])
  rw [← b.repr.symm.measurePreserving.integral_comp b.repr.symm.toHomeomorph.measurableEmbedding]
  have hrot_eq : ∀ y : V, w2Profile 1 ‖b.repr.symm y‖ *
      Real.cos (2 * Real.pi * ⟪ξ, b.repr.symm y⟫_ℝ) = w2Profile 1 ‖y‖ * Real.cos (q * y 0) :=
    fun y ↦ by
      have hξ_eq : ξ = ‖ξ‖ • b 0 := by
        rw [hb0 0 (Set.mem_singleton 0), smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      rw [b.repr.symm.norm_map, hξ_eq, real_inner_smul_left, ← b.repr.inner_map_map,
        b.repr_self, b.repr.apply_symm_apply, EuclideanSpace.inner_single_left,
        starRingEnd_apply, star_trivial, one_mul]
      dsimp [q]; ring_nf
  rw [integral_congr_ae (.of_forall fun y ↦ hrot_eq y)]
  let E := ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm
    ).trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have mpE : MeasurePreserving E volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).comp
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)
  rw [← mpE.integral_comp E.measurableEmbedding]
  have hE_eq : ∀ p : ℝ × (ℝ × ℝ), w2Profile 1 ‖E p‖ * Real.cos (q * (E p) 0) =
      w2Profile 1 √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) * Real.cos (q * p.1) := fun ⟨z, u, v⟩ ↦ by
    have h0 : (E (z, u, v)) 0 = z := rfl
    have h1 : (E (z, u, v)) 1 = u := rfl
    have h2 : (E (z, u, v)) 2 = v := rfl
    rw [h0, EuclideanSpace.norm_eq, Fin.sum_univ_three, h0, h1, h2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae (.of_forall hE_eq)]
  have hprod_int : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
      w2Profile 1 √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) * Real.cos (q * p.1)) := by
    have hintV : Integrable (fun y : V ↦ w2Profile 1 ‖y‖ * Real.cos (q * y 0)) := by
      have hcont : Continuous (fun y : V ↦ w2Profile 1 ‖y‖ * Real.cos (q * y 0)) :=
        ((continuous_w2Profile 1).comp continuous_norm).mul (Real.continuous_cos.comp
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 1)
          fun y hy ↦ ?_)
      rw [Function.mem_support] at hy; rw [Metric.mem_closedBall, dist_zero_right]
      refine le_of_not_gt fun hgt ↦ hy ?_
      have h1 : 1 / 1 ≤ ‖y‖ := by rw [div_one]; exact hgt.le
      rw [w2Profile_of_div_le one_pos h1, zero_mul]
    exact ((mpE.integrable_comp_emb E.measurableEmbedding).mpr hintV).congr (.of_forall hE_eq)
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod_int]
  simp_rw [integral_mul_const, integral_w2Profile_slice]
  let hfun : ℝ → ℝ := fun z ↦
    (Real.pi / 7) * max (1 - |z|) 0 ^ 5 * (8 * z ^ 2 + 5 * |z| + 1) * Real.cos (q * z)
  have hsupp_z : ∀ z ∉ Set.Ioc (-1 : ℝ) 1, hfun z = 0 := fun z hz ↦ by
    by_contra hne
    have hlt1 : |z| < 1 := lt_of_not_ge fun hge ↦ hne (by
      dsimp [hfun]; simp [max_eq_right (sub_nonpos.mpr hge)])
    exact hz ⟨(abs_lt.mp hlt1).1, (abs_lt.mp hlt1).2.le⟩
  change ∫ z : ℝ, hfun z = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_z,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((by dsimp [hfun]; fun_prop : Continuous hfun).intervalIntegrable (-1) 0)
      ((by dsimp [hfun]; fun_prop : Continuous hfun).intervalIntegrable 0 1)]
  have heven : ∫ z in (-1 : ℝ)..0, hfun z = ∫ z in (0 : ℝ)..1, hfun z := by
    have hneg := intervalIntegral.integral_comp_neg hfun (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hneg; rw [← hneg]
    exact intervalIntegral.integral_congr fun z _ ↦ by dsimp [hfun]; simp [abs_neg, Real.cos_neg]
  have hpos_int : ∫ z in (0 : ℝ)..1, hfun z = (Real.pi / 7) * ∫ z in (0 : ℝ)..1,
      (1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1) * Real.cos (q * z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hz; dsimp [hfun]
    rw [abs_of_nonneg hz.1, max_eq_left (sub_nonneg.mpr hz.2)]; ring
  have hint_eq : ∫ z in (0 : ℝ)..1, (1 - z) ^ 5 * (8 * z ^ 2 + 5 * z + 1) * Real.cos (q * z) =
      1680 * w2FreqPoly q / q ^ 8 :=
    eq_div_of_mul_eq (pow_ne_zero 8 hq_pos.ne') (by linarith [integral_w2Slice_cos q])
  rw [heven, hpos_int, hint_eq]; dsimp only [q]; ring

/-- **Strict positive definiteness of Wendland's $C^2$ RBF (`w2Profile`)** for $s \le 3$ and
$\varepsilon > 0$. -/
theorem isSPDProfile_w2Profile {s : ℕ} (hs : s ≤ 3) {ε : ℝ} (hε : 0 < ε) :
    IsSPDProfile s (w2Profile ε) := by
  suffices h3 : IsSPDProfile 3 (w2Profile 1) by
    refine IsSPDProfile.anti_dim hs ?_
    convert h3.scaleProfile hε using 1; ext r; exact w2Profile_eq_scaleProfile ε r
  let V := EuclideanSpace ℝ (Fin 3)
  let F : V → ℂ := fun x ↦ (w2Profile 1 ‖x‖ : ℂ)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hasCompactSupport_w2_three
  have hFF_cont : Continuous (𝓕 F) := hF_int.continuous_fourier
  have hFF_pos : ∀ {ξ : V}, ξ ≠ 0 → 0 < (𝓕 F ξ).re := fun {ξ} hξ ↦ by
    rw [fourier_w2Profile_three hξ, Complex.ofReal_re]
    have hq : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
    exact mul_pos (div_pos (by positivity) (pow_pos hq 8)) (w2FreqPoly_pos hq)
  have hFF_nn : ∀ ξ : V, 0 ≤ (𝓕 F ξ).re := fun ξ ↦ by
    rcases eq_or_ne ξ 0 with rfl | hne
    · let u₁ : V := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      have hseq : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) : ℝ) • u₁) atTop
          (𝓝 ((0 : ℝ) • u₁)) :=
        Filter.Tendsto.smul_const tendsto_one_div_add_atTop_nhds_zero_nat u₁
      rw [zero_smul] at hseq
      refine ge_of_tendsto' (((Complex.continuous_re.comp hFF_cont).tendsto 0).comp hseq)
        fun n ↦ (hFF_pos fun h0 ↦ ?_).le
      rcases smul_eq_zero.mp h0 with hscalar | hu0
      · exact one_div_ne_zero (Nat.cast_add_one_ne_zero n) hscalar
      · have h1 : (u₁ 0 : ℝ) = 0 := by rw [hu0]; simp
        simp [u₁] at h1
    · exact (hFF_pos hne).le
  have hFF_eq_re : ∀ ξ : V, 𝓕 F ξ = ((𝓕 F ξ).re : ℂ) :=
    TauCeti.fourier_eq_re_of_map_neg_eq_conj F (fun v ↦ by simp [F])
  have hFF_int : Integrable (𝓕 F) := by
    rw [← integrableOn_univ, ← Set.compl_union_self (Metric.closedBall (0 : V) 1),
      integrableOn_union]
    refine ⟨?_, hFF_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)⟩
    have hdim : (Module.finrank ℝ V : ℝ) < 2 * (2 : ℝ) := by simp [V]; norm_num
    have hdom : Integrable (fun ξ : V ↦ (30000 * Real.pi) * (1 + ‖ξ‖ ^ 2) ^ (-(2 * (2 : ℝ)) / 2)) :=
      (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hdim).const_mul
        (30000 * Real.pi)
    refine hdom.integrableOn.mono' hFF_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
    have h1 : 1 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    have hne : ξ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h1)
    let q := 2 * Real.pi * ‖ξ‖
    have hq_pos : 0 < q := by positivity
    rw [fourier_w2Profile_three hne, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (div_pos (by positivity) (pow_pos hq_pos 8))
        (w2FreqPoly_pos hq_pos)).le]
    have hQ_le : w2FreqPoly q ≤ 62 * q ^ 2 := by
      have hq1 : 4 < q := by have := Real.two_le_pi; dsimp [q]; nlinarith
      unfold w2FreqPoly; nlinarith [Real.neg_one_le_cos q, Real.cos_le_one q, Real.sin_le_one q]
    have hden : 4 * (1 + ‖ξ‖ ^ 2) ^ 2 ≤ q ^ 6 := by
      have hsq : 1 + ‖ξ‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 := by nlinarith
      have h6 : (16 : ℝ) ≤ (2 * Real.pi) ^ 6 :=
        (by norm_num : (16 : ℝ) ≤ 4 ^ 6).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.two_le_pi]) 6)
      have hpow : ‖ξ‖ ^ 4 ≤ ‖ξ‖ ^ 6 := pow_le_pow_right₀ h1.le (by omega)
      calc
        4 * (1 + ‖ξ‖ ^ 2) ^ 2 ≤ 4 * (2 * ‖ξ‖ ^ 2) ^ 2 := by gcongr
        _ = 16 * ‖ξ‖ ^ 4 := by ring
        _ ≤ 16 * ‖ξ‖ ^ 6 := by linarith
        _ ≤ (2 * Real.pi) ^ 6 * ‖ξ‖ ^ 6 := by gcongr
        _ = q ^ 6 := by dsimp [q]; ring
    rw [show -(2 * (2 : ℝ)) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_two]
    calc
      480 * Real.pi / q ^ 8 * w2FreqPoly q
          ≤ 480 * Real.pi / q ^ 8 * (62 * q ^ 2) :=
            mul_le_mul_of_nonneg_left hQ_le (by positivity)
      _ = 29760 * Real.pi / q ^ 6 := by field_simp [hq_pos.ne']; ring
      _ ≤ 29760 * Real.pi / (4 * (1 + ‖ξ‖ ^ 2) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ 30000 * Real.pi * ((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹ := by
            have hd : 0 < (1 + ‖ξ‖ ^ 2) ^ 2 := by positivity
            rw [div_eq_mul_inv, mul_inv]; linarith [mul_pos Real.pi_pos (inv_pos.mpr hd)]
  let ρ : V → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (𝓕 F ξ).re
  let μ : Measure V := volume.withDensity ρ
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hFF_int.re.2
  have hFF_even : (fun x : V ↦ 𝓕 F (-x)) = 𝓕 F := funext fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [fourier_w2Profile_three (neg_ne_zero.mpr hx), fourier_w2Profile_three hx, norm_neg]
  have hrep : ∀ v : V, ∫ q, TauCeti.fourierAtom v q ∂μ = F v := fun v ↦ by
    have hinv := congrFun (hF_cont.fourierInv_fourier_eq hF_int hFF_int) v
    rw [Real.fourierInv_eq_fourier_comp_neg, hFF_even,
      TauCeti.fourier_eq_integral_fourierAtom_mul] at hinv
    have hρ_meas : AEMeasurable ρ := by
      have hm : Measurable ρ := by
        dsimp [ρ]; exact Measurable.ennreal_ofReal (Complex.continuous_re.comp hFF_cont).measurable
      exact hm.aemeasurable
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← hinv]
    exact integral_congr_ae (.of_forall fun q ↦ by
      simp only [ρ, ENNReal.toReal_ofReal (hFF_nn q), Complex.real_smul, ← hFF_eq_re q, mul_comm])
  let ξ₀ : V := EuclideanSpace.single 0 1
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by
    have h1 : (ξ₀ 0 : ℝ) = 0 := by rw [h0]; simp
    simp [ξ₀] at h1
  let δ : ℝ := (𝓕 F ξ₀).re / 2
  have hδ : 0 < δ := half_pos (hFF_pos hξ₀_ne)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (Complex.continuous_re.comp hFF_cont)) ξ₀
    (by change δ < _; dsimp [δ] at hδ ⊢; linarith)
  have hopen_pos : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧
      ∀ W : Set V, IsOpen W → W.Nonempty → W ⊆ U → μ W ≠ 0 :=
    ⟨Metric.ball ξ₀ r, Metric.isOpen_ball, ⟨ξ₀, Metric.mem_ball_self hr⟩, fun W hW hW_ne hWU ↦ by
      have hle : ENNReal.ofReal δ * volume W ≤ μ W := calc
        ENNReal.ofReal δ * volume W = ∫⁻ _ in W, ENNReal.ofReal δ ∂volume := by
          rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ξ in W, ρ ξ ∂volume := setLIntegral_mono' hW.measurableSet fun ξ hξ ↦
          ENNReal.ofReal_le_ofReal (hball (hWU hξ)).le
        _ = μ W := (withDensity_apply ρ hW.measurableSet).symm
      exact pos_iff_ne_zero.mp <| lt_of_lt_of_le
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' (hW.measure_ne_zero volume hW_ne)) hle⟩
  have hspdC : TauCeti.IsStrictlyPositiveDefiniteSub F :=
    (funext hrep) ▸ TauCeti.isStrictlyPositiveDefiniteSub_integral_fourierAtom_of_open_pos μ
      hopen_pos
  have hspdR : Matrix.IsStrictlyPosDef (fun x y : V ↦ w2Profile 1 ‖x - y‖) := by
    simpa [F] using Matrix.IsStrictlyPosDef.re (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hspdC)
  rw [isSPDProfile_iff]; intro N x hx c hc
  refine ((Matrix.isStrictlyPosDef_iff_re_sum_pos.mp hspdR).2 (N + 1) x hx c hc).trans_eq ?_
  simp only [RCLike.re_to_real, starRingEnd_apply, star_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end Papers.arxiv_2307_07203

end
