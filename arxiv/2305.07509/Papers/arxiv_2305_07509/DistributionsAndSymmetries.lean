module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Manifold.ChartForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.Annihilator

import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.DifferentialForm.Proportional
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle

/-!
# Involutive Distributions, $\mathcal{C}^{\infty}$-Symmetries, and Symmetrizing Factors

This module formalizes the foundational definitions and results on smooth distributions, Pfaffian
systems, integrating factors, $\mathcal{C}^{\infty}$-symmetries, and symmetrizing factors on a
smooth finite-dimensional real manifold `M` (specializing in particular to open subsets
`U ⊆ ℝ^n`).

## Main declarations

- `Papers.arxiv_2305_07509.SmoothVF`: smooth tangent vector fields `Cₛ^∞⟮I; E, TangentSpace I⟯`.
- `Papers.arxiv_2305_07509.spanDistribution`: the distribution $\mathcal{S}(\{Z_1,\ldots,Z_r\})$
  spanned pointwise by a family of smooth vector fields.
- `Papers.arxiv_2305_07509.IsRankDistribution`: pointwise linear independence of a smooth frame,
  connecting to `TauCeti.IsDistributionFrameOn`.
- `Papers.arxiv_2305_07509.annihilatorForms` and
  `Papers.arxiv_2305_07509.characteristicDistribution`: annihilator 1-forms $\mathcal{Z}^\circ$
  and characteristic distribution $\Lambda^\perp$.
- `Papers.arxiv_2305_07509.IsFrobeniusIntegrableOneForm` and
  `Papers.arxiv_2305_07509.IsIntegratingFactor`: Frobenius integrability
  $d\omega \wedge \omega = 0$ and integrating factors $d(\mu\omega) = 0$.
- `Papers.arxiv_2305_07509.IsDistributionSymmetry` and
  `Papers.arxiv_2305_07509.IsCInfSymmetry`: symmetries and $\mathcal{C}^{\infty}$-symmetries
  of an involutive distribution, with `Papers.arxiv_2305_07509.isCInfSymmetry_corank_one` and
  `Papers.arxiv_2305_07509.IsCInfSymmetry.smul`.
- `Papers.arxiv_2305_07509.IsSymmetrizingFactor` and
  `Papers.arxiv_2305_07509.isSymmetrizingFactor_iff`: symmetrizing factors $f$ making $fX$ a
  symmetry and their characterizing first-order linear PDE system $Z_i(f) = \lambda_i f$.

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 2 (eqs. (299), (303)): `spanDistribution`,
    `IsRankDistribution`, `annihilatorForms`, `characteristicDistribution`,
    `IsFrobeniusIntegrableOneForm`, `isFrobeniusIntegrableOneForm_iff_isInvolutiveDistribution`.
  - Definition 2.1: `IsCInfSymmetry`.
  - Remark 2.1: `isCInfSymmetry_of_isDistributionSymmetry`, `isCInfSymmetry_corank_one`.
  - Proposition 2.1:
    `mlieBracket_smul_left_apply`, `IsCInfSymmetry.smul`,
    `IsDistributionSymmetry.smul_isCInfSymmetry`.
  - Corollary 2.1:
    `IsSymmetrizingFactor`, `isSymmetrizingFactor_iff`.

## Formalization Notes

None in this section.
-/

public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

/-- Smooth tangent vector fields on `M`. -/
abbrev SmoothVF {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :=
  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

section CoreDefinitions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Directional derivative of a smooth scalar function `f` along a smooth vector field `X`. -/
@[expose] def vfDeriv (X : SmoothVF I M) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  vectorFieldDerivation X f

/-- Pointwise evaluation of `vfDeriv X f` at `x`. -/
@[simp, grind =]
theorem vfDeriv_apply (X : SmoothVF I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    vfDeriv X f x = mvfderiv I f x (X x) :=
  ContMDiffSection.vectorFieldDerivation_apply_apply X f x

/-- Pointwise evaluation of `f • X` for `f : C^∞⟮I, M; ℝ⟯` and `X : SmoothVF I M`. -/
@[grind =]
theorem smul_vf_apply (f : C^∞⟮I, M; ℝ⟯) (X : SmoothVF I M) (x : M) :
    (f • X) x = f x • X x :=
  ContMDiffSection.smul_apply f X x

/-- The distribution $\mathcal{S}(\{Z_1,\ldots,Z_r\})$ spanned pointwise by a family `Z` of smooth
vector fields. -/
@[expose] def spanDistribution {r : ℕ} (Z : Fin r → SmoothVF I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ (Set.range (fun i : Fin r ↦ Z i x))

/-- Membership characterization for `spanDistribution Z x`. -/
theorem mem_spanDistribution_iff {r : ℕ} (Z : Fin r → SmoothVF I M) (x : M)
    (v : TangentSpace I x) :
    v ∈ spanDistribution Z x ↔ ∃ c : Fin r → ℝ, ∑ i : Fin r, c i • Z i x = v := by
  rw [spanDistribution, Submodule.mem_span_range_iff_exists_fun]

/-- Every generator `Z i x` lies in `spanDistribution Z x`. -/
@[simp]
theorem generator_mem_spanDistribution {r : ℕ} (Z : Fin r → SmoothVF I M) (i : Fin r) (x : M) :
    Z i x ∈ spanDistribution Z x :=
  Submodule.subset_span ⟨i, rfl⟩

/-- A smooth family `Z : Fin r → SmoothVF I M` defines a rank-`r` smooth distribution on `M` when
its values are pointwise linearly independent at every `x ∈ M`. -/
@[expose] def IsRankDistribution {r : ℕ} (Z : Fin r → SmoothVF I M) : Prop :=
  ∀ x : M, LinearIndependent ℝ (fun i : Fin r ↦ Z i x)

/-- A rank-`r` family `Z` forms a global smooth distribution frame for `spanDistribution Z` in the
sense of `TauCeti.IsDistributionFrameOn`. -/
theorem IsRankDistribution.isDistributionFrameOn {r : ℕ} {Z : Fin r → SmoothVF I M}
    (hZ : IsRankDistribution Z) :
    IsDistributionFrameOn I ∞ (spanDistribution Z) (fun i x ↦ Z i x) Set.univ where
  contMDiffOn i := (Z i).contMDiff.contMDiffOn
  linearIndependent _ := hZ _
  span_eq _ := rfl

/-- Consequently `spanDistribution Z` is a `C^∞` distribution of constant rank `r`. -/
theorem IsRankDistribution.isContMDiffDistribution {r : ℕ} {Z : Fin r → SmoothVF I M}
    (hZ : IsRankDistribution Z) :
    IsContMDiffDistribution I ∞ r (spanDistribution Z) :=
  hZ.isDistributionFrameOn.isContMDiffDistribution

/-- Evaluation of a smooth 1-form `alpha` on a smooth vector field `X`, corresponding to the
contraction $X \lrcorner \omega$. -/
@[expose] def contractOneForm (X : SmoothVF I M) (alpha : SmoothForm I M ℝ 1) : C^∞⟮I, M; ℝ⟯ :=
  SmoothForm.evalVectorField alpha X

/-- Pointwise evaluation of `contractOneForm X alpha`. -/
@[simp, grind =]
theorem contractOneForm_apply (X : SmoothVF I M) (alpha : SmoothForm I M ℝ 1) (x : M) :
    contractOneForm X alpha x = alpha.1 x ![X x] :=
  (SmoothForm.evalVectorField_apply alpha X x).trans
    (SmoothForm.degreeOneEquiv_apply_apply_vec alpha x (X x))

/-- The annihilator $\mathcal{Z}^\circ$ of a family `Z` of vector fields, consisting of smooth
1-forms $\omega$ with $Z_i \lrcorner \omega = 0$ for every $i$. -/
@[expose] def annihilatorForms {r : ℕ} (Z : Fin r → SmoothVF I M) :
    Submodule C^∞⟮I, M; ℝ⟯ (SmoothForm I M ℝ 1) where
  carrier := {alpha : SmoothForm I M ℝ 1 | ∀ i : Fin r, contractOneForm (Z i) alpha = 0}
  add_mem' {a₁ a₂} h₁ h₂ i := by
    ext x
    have h1x : a₁.1 x ![Z i x] = 0 := by
      have h0 := congrArg (fun g : C^∞⟮I, M; ℝ⟯ ↦ g x) (h₁ i)
      simpa only [contractOneForm_apply, ContMDiffMap.coe_zero, Pi.zero_apply] using h0
    have h2x : a₂.1 x ![Z i x] = 0 := by
      have h0 := congrArg (fun g : C^∞⟮I, M; ℝ⟯ ↦ g x) (h₂ i)
      simpa only [contractOneForm_apply, ContMDiffMap.coe_zero, Pi.zero_apply] using h0
    simp only [contractOneForm_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, h1x, h2x, add_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
  zero_mem' i := by
    ext x
    simp [contractOneForm]
  smul_mem' f {alpha} h i := by
    ext x
    have hi : alpha.1 x ![Z i x] = 0 := by
      have h0 := congrArg (fun g : C^∞⟮I, M; ℝ⟯ ↦ g x) (h i)
      simpa only [contractOneForm_apply, ContMDiffMap.coe_zero, Pi.zero_apply] using h0
    simp only [contractOneForm_apply, SmoothForm.smul_contMDiffMap_apply, hi, smul_zero,
      ContMDiffMap.coe_zero, Pi.zero_apply]

/-- Membership characterization for `annihilatorForms Z`. -/
@[simp, grind =]
theorem mem_annihilatorForms_iff {r : ℕ} (Z : Fin r → SmoothVF I M)
    (alpha : SmoothForm I M ℝ 1) :
    alpha ∈ annihilatorForms Z ↔ ∀ i : Fin r, ∀ x : M, alpha.1 x ![Z i x] = 0 := by
  simp only [annihilatorForms, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, DFunLike.ext_iff, contractOneForm_apply, ContMDiffMap.coe_zero,
    Pi.zero_apply]

/-- A smooth 1-form is additive in its single tangent-vector argument. -/
theorem oneForm_apply_add {alpha : SmoothForm I M ℝ 1} {x : M}
    (v w : TangentSpace I x) :
    alpha.1 x ![v + w] = alpha.1 x ![v] + alpha.1 x ![w] := by
  have hupd : (![v + w] : Fin 1 → TangentSpace I x) = Function.update ![v] 0 (v + w) := by
    ext j; fin_cases j; rfl
  have h0 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 v = ![v] := by
    ext j; fin_cases j; rfl
  have h1 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 w = ![w] := by
    ext j; fin_cases j; rfl
  have h := (alpha.1 x).map_update_add ![v] 0 v w
  rw [← hupd, h0, h1] at h
  exact h

/-- A smooth 1-form vanishes at the zero tangent vector. -/
theorem oneForm_apply_zero (alpha : SmoothForm I M ℝ 1) (x : M) :
    alpha.1 x ![0] = 0 := by
  have hzero : (![(0 : TangentSpace I x)] : Fin 1 → TangentSpace I x) = 0 := by
    ext j; fin_cases j; rfl
  rw [hzero]
  exact (alpha.1 x).map_zero

/-- A smooth 1-form is `ℝ`-homogeneous in its single tangent-vector argument. -/
theorem oneForm_apply_smul {alpha : SmoothForm I M ℝ 1} {x : M}
    (c : ℝ) (v : TangentSpace I x) :
    alpha.1 x ![c • v] = c * alpha.1 x ![v] := by
  have hupd : (![c • v] : Fin 1 → TangentSpace I x) = Function.update ![v] 0 (c • v) := by
    ext j; fin_cases j; rfl
  have h0 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 v = ![v] := by
    ext j; fin_cases j; rfl
  have h := (alpha.1 x).map_update_smul ![v] 0 c v
  rw [← hupd, h0] at h
  exact h

/-- The characteristic distribution $\Lambda^\perp$ of a system of smooth 1-forms
$\Lambda = \{\omega_1,\ldots,\omega_s\}$, consisting at each point $x$ of tangent vectors
annihilated by every $\omega_i(x)$. -/
@[expose] def characteristicDistribution {s : ℕ} (alpha : Fin s → SmoothForm I M ℝ 1) (x : M) :
    Submodule ℝ (TangentSpace I x) where
  carrier := {v : TangentSpace I x | ∀ i : Fin s, (alpha i).1 x ![v] = 0}
  add_mem' {v w} hv hw i := by
    rw [oneForm_apply_add, hv i, hw i, add_zero]
  zero_mem' i :=
    oneForm_apply_zero (alpha i) x
  smul_mem' c {v} hv i := by
    rw [oneForm_apply_smul, hv i, mul_zero]

/-- Membership characterization for `characteristicDistribution alpha x`. -/
@[simp, grind =]
theorem mem_characteristicDistribution_iff {s : ℕ} (alpha : Fin s → SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I x) :
    v ∈ characteristicDistribution alpha x ↔ ∀ i : Fin s, (alpha i).1 x ![v] = 0 :=
  Iff.rfl

/-- Duality between `annihilatorForms` and `characteristicDistribution`: if every $\omega_j$ lies
in $\mathcal{Z}^\circ$, then $\mathcal{Z} \le \Lambda^\perp$. -/
theorem spanDistribution_le_characteristicDistribution {r s : ℕ}
    (Z : Fin r → SmoothVF I M) (alpha : Fin s → SmoothForm I M ℝ 1)
    (h : ∀ j : Fin s, alpha j ∈ annihilatorForms Z) (x : M) :
    spanDistribution Z x ≤ characteristicDistribution alpha x := by
  rw [spanDistribution, Submodule.span_le]
  rintro _ ⟨i, rfl⟩ j
  exact (mem_annihilatorForms_iff Z (alpha j)).mp (h j) i x

/-- A smooth 1-form $\omega$ is Frobenius integrable if $d\omega \wedge \omega = 0$. -/
@[expose] def IsFrobeniusIntegrableOneForm (alpha : SmoothForm I M ℝ 1) : Prop :=
  SmoothForm.wedge (mextDerivₗ I 1 alpha) alpha = 0

/-- A nowhere-vanishing smooth function $\mu \in C^\infty(M, \mathbb{R})$ is an integrating factor
for a smooth 1-form $\omega$ if $\mu \omega$ is closed, i.e., $d(\mu\omega) = 0$. -/
@[expose] def IsIntegratingFactor (alpha : SmoothForm I M ℝ 1) (μ : C^∞⟮I, M; ℝ⟯) : Prop :=
  (∀ x : M, μ x ≠ 0) ∧ mextDerivₗ I 1 (μ • alpha) = 0

/-- Pointwise expansion of the wedge product `β ∧ alpha` of a smooth 2-form `β` and a smooth
1-form `alpha` on three tangent vectors. -/
theorem wedge_two_one_apply (β : SmoothForm I M ℝ 2) (alpha : SmoothForm I M ℝ 1) (x : M)
    (v₀ v₁ v₂ : TangentSpace I x) :
    (SmoothForm.wedge β alpha).1 x ![v₀, v₁, v₂] =
      alpha.1 x ![v₀] * β.1 x ![v₁, v₂] - alpha.1 x ![v₁] * β.1 x ![v₀, v₂] +
        alpha.1 x ![v₂] * β.1 x ![v₀, v₁] := by
  rw [SmoothForm.coe_wedge]
  have hcomm := RoughForm.wedge_comm β.1 alpha.1 x ![v₀, v₁, v₂]
  have hcast : ((![v₀, v₁, v₂] : Fin 3 → TangentSpace I x) ∘
      Fin.cast (Nat.add_comm 1 2)) = ![v₀, v₁, v₂] := by
    ext i; fin_cases i <;> rfl
  rw [hcomm, hcast]
  have hsign : ((-1 : ℝ) ^ (2 * 1)) = 1 := by norm_num
  rw [hsign, one_smul]
  let a1 : E [⋀^Fin 1]→L[ℝ] ℝ := alpha.1 x
  let b2 : E [⋀^Fin 2]→L[ℝ] ℝ := β.1 x
  let w₀ : E := v₀
  let w₁ : E := v₁
  let w₂ : E := v₂
  let a0 : E →L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) |>.symm a1
  have ha0 : ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) a0 = a1 :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).apply_symm_apply _
  have hwc := ContinuousAlternatingMap.wedgeCovector_eq_wedge_apply a0 b2 ![w₀, w₁, w₂]
  have hcast' : ((![w₀, w₁, w₂] : Fin 3 → E) ∘ Fin.cast (Nat.add_comm 1 2)) = ![w₀, w₁, w₂] := by
    ext i; fin_cases i <;> rfl
  rw [hcast', ha0] at hwc
  have hwa : (RoughForm.wedge alpha.1 β.1 x) ![v₀, v₁, v₂] =
      (ContinuousAlternatingMap.wedge a1 b2) ![w₀, w₁, w₂] := by
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ContinuousAlternatingMap.wedge_def]
    rfl
  rw [hwa, ← hwc, ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_three]
  have hr0 : (Fin.removeNth (0 : Fin 3) ![w₀, w₁, w₂]) = ![w₁, w₂] := by
    ext i; fin_cases i <;> rfl
  have hr1 : (Fin.removeNth (1 : Fin 3) ![w₀, w₁, w₂]) = ![w₀, w₂] := by
    ext i; fin_cases i <;> rfl
  have hr2 : (Fin.removeNth (2 : Fin 3) ![w₀, w₁, w₂]) = ![w₀, w₁] := by
    ext i; fin_cases i <;> rfl
  have ha0_v : ∀ w : E, a0 w = a1 ![w] := by
    intro w
    rw [← ha0, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rfl
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    hr0, hr1, hr2, ha0_v, smul_eq_mul]
  change 1 * (a1 ![w₀] * b2 ![w₁, w₂]) + -1 * (a1 ![w₁] * b2 ![w₀, w₂]) +
      (-1 : ℝ) ^ 2 * (a1 ![w₂] * b2 ![w₀, w₁]) =
    a1 ![w₀] * b2 ![w₁, w₂] - a1 ![w₁] * b2 ![w₀, w₂] + a1 ![w₂] * b2 ![w₀, w₁]
  ring

/-- Equivalence between $d\omega \wedge \omega = 0$ and vanishing of $d\omega$ on pairs of tangent
vectors in $\ker(\omega)$ at every point where $\omega(x) \neq 0$. -/
theorem isFrobeniusIntegrableOneForm_iff_ker {alpha : SmoothForm I M ℝ 1}
    (halpha : ∀ x : M, alpha.1 x ≠ 0) :
    IsFrobeniusIntegrableOneForm alpha ↔
      ∀ x : M, ∀ v ∈ RoughForm.ker alpha.1 x, ∀ w ∈ RoughForm.ker alpha.1 x,
        mextDeriv alpha.1 x ![v, w] = 0 := by
  constructor
  · intro hFrob x v hv w hw
    obtain ⟨u, hu⟩ : ∃ u : TangentSpace I x, alpha.1 x ![u] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply halpha x
      ext f
      have hf : f = ![f 0] := by ext i; fin_cases i; rfl
      rw [hf]
      exact hall (f 0)
    have hwedge0 : ((SmoothForm.wedge (mextDerivₗ I 1 alpha) alpha).1 x) ![v, w, u] = 0 := by
      rw [hFrob]
      rfl
    rw [wedge_two_one_apply] at hwedge0
    have hv0 : alpha.1 x ![v] = 0 := RoughForm.mem_ker.mp hv
    have hw0 : alpha.1 x ![w] = 0 := RoughForm.mem_ker.mp hw
    rw [hv0, hw0, zero_mul, zero_mul, sub_zero, zero_add] at hwedge0
    have hmul0 : ((mextDerivₗ I 1 alpha).1 x) ![v, w] = 0 :=
      (mul_eq_zero.mp hwedge0).resolve_left hu
    simpa only [mextDerivₗ_apply] using hmul0
  · intro hker
    ext x a
    have ha_eq : a = ![a 0, a 1, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [ha_eq, wedge_two_one_apply]
    obtain ⟨u, hu⟩ : ∃ u : TangentSpace I x, alpha.1 x ![u] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply halpha x
      ext f
      have hf : f = ![f 0] := by ext i; fin_cases i; rfl
      rw [hf]
      exact hall (f 0)
    let c : ℝ := alpha.1 x ![u]
    let p : Fin 3 → TangentSpace I x := fun i ↦ a i - (alpha.1 x ![a i] / c) • u
    have hp_ker : ∀ i : Fin 3, alpha.1 x ![p i] = 0 := by
      intro i
      have hsub : p i = a i + (-(alpha.1 x ![a i] / c)) • u := by
        simp [p, sub_eq_add_neg]
      rw [hsub, oneForm_apply_add, oneForm_apply_smul, neg_mul,
        div_mul_cancel₀ _ hu, add_neg_cancel]
    have ha_decomp : ∀ i : Fin 3, a i = p i + (alpha.1 x ![a i] / c) • u := by
      intro i; simp [p]
    let β := (mextDerivₗ I 1 alpha).1 x
    have hβ_ker : ∀ i j : Fin 3, β ![p i, p j] = 0 := by
      intro i j
      have h1 := hker x (p i) (RoughForm.mem_ker.mpr (hp_ker i))
        (p j) (RoughForm.mem_ker.mpr (hp_ker j))
      simpa only [β, mextDerivₗ_apply] using h1
    have hβ_pair : ∀ i j : Fin 3,
        β ![a i, a j] = (alpha.1 x ![a i] / c) * β ![u, p j] +
          (alpha.1 x ![a j] / c) * β ![p i, u] := by
      intro i j
      have hstep1 : β ![a i, a j] = β ![p i, a j] + (alpha.1 x ![a i] / c) * β ![u, a j] := by
        have hupd : (![a i, a j] : Fin 2 → TangentSpace I x) =
            Function.update ![p i, a j] 0 (p i + (alpha.1 x ![a i] / c) • u) := by
          ext k; fin_cases k
          · exact ha_decomp i
          · rfl
        have hadd := β.map_update_add ![p i, a j] 0 (p i) ((alpha.1 x ![a i] / c) • u)
        rw [← hupd] at hadd
        have hupd2 : Function.update (![p i, a j] : Fin 2 → TangentSpace I x) 0
            ((alpha.1 x ![a i] / c) • u) =
            Function.update ![u, a j] 0 ((alpha.1 x ![a i] / c) • u) := by
          ext k; fin_cases k <;> rfl
        have hsm := β.map_update_smul ![u, a j] 0 (alpha.1 x ![a i] / c) u
        rw [← hupd2] at hsm
        have h0 : Function.update (![p i, a j] : Fin 2 → TangentSpace I x) 0 (p i) =
            ![p i, a j] := by
          ext k; fin_cases k <;> rfl
        have h1 : Function.update (![u, a j] : Fin 2 → TangentSpace I x) 0 u = ![u, a j] := by
          ext k; fin_cases k <;> rfl
        rw [h0] at hadd
        rw [h1] at hsm
        rw [hadd, hsm, smul_eq_mul]
      have hstep2 : β ![p i, a j] = β ![p i, p j] + (alpha.1 x ![a j] / c) * β ![p i, u] := by
        have hupd : (![p i, a j] : Fin 2 → TangentSpace I x) =
            Function.update ![p i, p j] 1 (p j + (alpha.1 x ![a j] / c) • u) := by
          ext k; fin_cases k
          · rfl
          · exact ha_decomp j
        have hadd := β.map_update_add ![p i, p j] 1 (p j) ((alpha.1 x ![a j] / c) • u)
        rw [← hupd] at hadd
        have hupd2 : Function.update (![p i, p j] : Fin 2 → TangentSpace I x) 1
            ((alpha.1 x ![a j] / c) • u) =
            Function.update ![p i, u] 1 ((alpha.1 x ![a j] / c) • u) := by
          ext k; fin_cases k <;> rfl
        have hsm := β.map_update_smul ![p i, u] 1 (alpha.1 x ![a j] / c) u
        rw [← hupd2] at hsm
        have h0 : Function.update (![p i, p j] : Fin 2 → TangentSpace I x) 1 (p j) =
            ![p i, p j] := by
          ext k; fin_cases k <;> rfl
        have h1 : Function.update (![p i, u] : Fin 2 → TangentSpace I x) 1 u = ![p i, u] := by
          ext k; fin_cases k <;> rfl
        rw [h0] at hadd
        rw [h1] at hsm
        rw [hadd, hsm, smul_eq_mul]
      have hstep3 : β ![u, a j] = β ![u, p j] + (alpha.1 x ![a j] / c) * β ![u, u] := by
        have hupd : (![u, a j] : Fin 2 → TangentSpace I x) =
            Function.update ![u, p j] 1 (p j + (alpha.1 x ![a j] / c) • u) := by
          ext k; fin_cases k
          · rfl
          · exact ha_decomp j
        have hadd := β.map_update_add ![u, p j] 1 (p j) ((alpha.1 x ![a j] / c) • u)
        rw [← hupd] at hadd
        have hupd2 : Function.update (![u, p j] : Fin 2 → TangentSpace I x) 1
            ((alpha.1 x ![a j] / c) • u) =
            Function.update ![u, u] 1 ((alpha.1 x ![a j] / c) • u) := by
          ext k; fin_cases k <;> rfl
        have hsm := β.map_update_smul ![u, u] 1 (alpha.1 x ![a j] / c) u
        rw [← hupd2] at hsm
        have h0 : Function.update (![u, p j] : Fin 2 → TangentSpace I x) 1 (p j) =
            ![u, p j] := by
          ext k; fin_cases k <;> rfl
        have h1 : Function.update (![u, u] : Fin 2 → TangentSpace I x) 1 u = ![u, u] := by
          ext k; fin_cases k <;> rfl
        rw [h0] at hadd
        rw [h1] at hsm
        rw [hadd, hsm, smul_eq_mul]
      have huu : β ![u, u] = 0 :=
        β.map_eq_zero_of_eq ![u, u] (by simp) Fin.zero_ne_one
      rw [hstep1, hstep2, hstep3, hβ_ker i j, huu]
      ring
    have hβ_anti : ∀ i : Fin 3, β ![p i, u] = -β ![u, p i] := by
      intro i
      have hsw := β.map_swap ![u, p i] Fin.zero_ne_one
      have heq : ((![u, p i] : Fin 2 → TangentSpace I x) ∘ Equiv.swap 0 1) = ![p i, u] := by
        ext k; fin_cases k <;> rfl
      rw [heq] at hsw
      exact hsw
    rw [hβ_pair 1 2, hβ_pair 0 2, hβ_pair 0 1, hβ_anti 1, hβ_anti 0]
    have hzero_val : ((0 : SmoothForm I M ℝ 3).1 x) ![a 0, a 1, a 2] = 0 := rfl
    rw [hzero_val]
    ring

/-- On a Hausdorff manifold, Frobenius integrability $d\omega \wedge \omega = 0$ of a nowhere-
vanishing smooth 1-form $\omega$ is equivalent to involutivity of `RoughForm.ker ω.1`. -/
theorem isFrobeniusIntegrableOneForm_iff_isInvolutiveDistribution [FiniteDimensional ℝ E]
    [T2Space M] {alpha : SmoothForm I M ℝ 1} (halpha : ∀ x : M, alpha.1 x ≠ 0)
    {k : ℕ} (hker : IsContMDiffDistribution I ∞ k (RoughForm.ker alpha.1)) :
    IsFrobeniusIntegrableOneForm alpha ↔ IsInvolutiveDistribution I (RoughForm.ker alpha.1) := by
  rw [isFrobeniusIntegrableOneForm_iff_ker halpha,
    isInvolutiveDistribution_iff_forall_mextDeriv hker]
  constructor
  · intro h β hβ hle x v hv w hw
    obtain ⟨f, ⟨hf, hEq⟩, _⟩ :=
      SmoothForm.existsUnique_fun_smul_of_ker_le halpha (fun y ↦ hle y)
        (α := alpha) (β := ⟨β, hβ.mem_smoothBundleForms⟩)
    let fSmooth : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
    have hβ_eq : β = (fSmooth • alpha).1 := by
      ext y a
      rw [SmoothForm.coe_smul_contMDiffMap]
      exact congrArg (fun φ ↦ φ a) (hEq y)
    have hd_apply : mextDeriv β x ![v, w] =
        f x * mextDeriv alpha.1 x ![v, w] +
          (mvfderiv I f x v * alpha.1 x ![w] - mvfderiv I f x w * alpha.1 x ![v]) := by
      rw [hβ_eq]
      have hwedge : (fSmooth • alpha).1 = (RoughForm.ofFunction I f).wedge alpha.1 := by
        ext y b
        rw [SmoothForm.coe_smul_contMDiffMap, RoughForm.ofFunction_wedge_apply]
        rfl
      rw [hwedge]
      have hleib := SmoothForm.mextDeriv_wedge_apply
        (SmoothForm.ofFunction fSmooth) alpha x ![v, w]
      have hof : (SmoothForm.ofFunction fSmooth).1 = RoughForm.ofFunction I f :=
        SmoothForm.coe_ofFunction fSmooth
      have hcast :
          ((![v, w] : Fin 2 → TangentSpace I x) ∘ Fin.cast (zero_add 2).symm) = ![v, w] := by
        ext i; fin_cases i <;> rfl
      have hcast' : (fun i ↦ (![v, w] : Fin 2 → TangentSpace I x) (Fin.cast (zero_add 2).symm i)) =
          ![v, w] := hcast
      have hdv : mextDeriv (RoughForm.ofFunction I f) x ![v] = mvfderiv I f x v := by
        rw [mextDeriv_ofFunction_apply]
        rfl
      have hdw : mextDeriv (RoughForm.ofFunction I f) x ![w] = mvfderiv I f x w := by
        rw [mextDeriv_ofFunction_apply]
        rfl
      rw [hof, hcast, RoughForm.wedge_apply_one_one, hdv, hdw, RoughForm.ofFunction_wedge_apply,
        hcast'] at hleib
      rw [hleib]
      ring
    have hv0 : alpha.1 x ![v] = 0 := RoughForm.mem_ker.mp hv
    have hw0 : alpha.1 x ![w] = 0 := RoughForm.mem_ker.mp hw
    rw [hd_apply, h x v hv w hw, hv0, hw0]
    ring
  · intro h x v hv w hw
    exact h alpha.1 alpha.isSmoothForm (fun _ ↦ le_rfl) x v hv w hw

end CoreDefinitions

section SymmetriesAndCInfSymmetries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth vector field `X` is a symmetry of the distribution $\mathcal{Z} = \mathcal{S}(Z)$ if
$[X, Z_i](x) \in \mathcal{Z}(x)$ for every $i$ and every $x \in M$. -/
@[expose] def IsDistributionSymmetry {r : ℕ} (Z : Fin r → SmoothVF I M) (X : SmoothVF I M) : Prop :=
  ∀ i : Fin r, ∀ x : M, mlieBracket I X (Z i) x ∈ spanDistribution Z x

/-- Definition 2.1: a smooth vector field `X`
is a $\mathcal{C}^{\infty}$-symmetry of $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_r\})$ if
$\{Z_1,\ldots,Z_r,X\}$ is pointwise linearly independent on `M` and there exist smooth functions
$\lambda_i, c_{ik} \in C^\infty(M, \mathbb{R})$ such that
$[X, Z_i] = \lambda_i X + \sum_{k=1}^r c_{ik} Z_k$ for all $i$. -/
@[expose] def IsCInfSymmetry {r : ℕ} (Z : Fin r → SmoothVF I M) (X : SmoothVF I M) : Prop :=
  (∀ x : M, LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ Z i x) (X x))) ∧
    ∀ i : Fin r, ∃ (lam : C^∞⟮I, M; ℝ⟯) (c : Fin r → C^∞⟮I, M; ℝ⟯),
      ∀ x : M, mlieBracket I X (Z i) x = lam x • X x + ∑ k : Fin r, c k x • Z k x

private theorem exists_smooth_coords_of_mem_spanDistribution {r : ℕ}
    {Z : Fin r → SmoothVF I M} (hZ : IsRankDistribution Z) (W : SmoothVF I M)
    (hW : ∀ x : M, W x ∈ spanDistribution Z x) :
    ∃ c : Fin r → C^∞⟮I, M; ℝ⟯, ∀ x : M, W x = ∑ k : Fin r, c k x • Z k x := by
  let c_fun : M → Fin r → ℝ := fun x ↦
    Classical.choose ((mem_spanDistribution_iff Z x (W x)).mp (hW x))
  have hc_eq : ∀ x : M, ∑ k : Fin r, c_fun x k • Z k x = W x := fun x ↦
    Classical.choose_spec ((mem_spanDistribution_iff Z x (W x)).mp (hW x))
  have hZ_frame := hZ.isDistributionFrameOn
  have hc_sm : ContMDiff I 𝓘(ℝ, Fin r → ℝ) ∞ c_fun := by
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    have hxe : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    obtain ⟨L, hL, hLinv⟩ := ContMDiffAt.exists_contMDiffAt_leftInverse
      (IsSubbundleFrameOn.contMDiffAt_trivOperator (𝕜 := ℝ) (𝕜' := ℝ) (F := E) (n := ∞)
        (X := fun k x ↦ Z k x) (fun k ↦ (Z k).contMDiff x₀) hxe)
      (.of_injective_of_finiteDimensional_domain
        (hZ_frame.isSubbundleFrameOn.injective_trivOperator (Set.mem_univ x₀)))
    have heW : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y : M ↦ (e ⟨y, W y⟩).2) x₀ :=
      (contMDiffAt_totalSpace_iff.1 (W.contMDiff x₀)).2
    have hc_loc : ContMDiffAt I 𝓘(ℝ, Fin r → ℝ) ∞
        (fun y : M ↦ L y (e ⟨y, W y⟩).2) x₀ := hL.clm_apply heW
    refine hc_loc.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hxe, hLinv] with y hy_base hy_inv
    have htriv : (e ⟨y, W y⟩).2 =
        IsSubbundleFrameOn.trivOperator ℝ E (fun k z ↦ Z k z) x₀ y (c_fun y) := by
      rw [← hc_eq y, IsSubbundleFrameOn.trivOperator_apply hy_base]
    rw [htriv, hy_inv]
  refine ⟨fun k ↦ ⟨fun x ↦ c_fun x k, ?_⟩, fun x ↦ (hc_eq x).symm⟩
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) k).contMDiff.comp hc_sm

/-- Remark 2.1 (1): a symmetry `Y` of $\mathcal{Z}$ with $\{Z_1,\ldots,Z_r,Y\}$ pointwise linearly
independent is a $\mathcal{C}^\infty$-symmetry with $\lambda_i = 0$. -/
theorem isCInfSymmetry_of_isDistributionSymmetry [CompleteSpace E] {r : ℕ}
    {Z : Fin r → SmoothVF I M} {Y : SmoothVF I M}
    (hind : ∀ x : M, LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ Z i x) (Y x)))
    (hsym : IsDistributionSymmetry Z Y) :
    IsCInfSymmetry Z Y := by
  have hZ : IsRankDistribution Z := fun x ↦ by
    simpa [Function.comp_def, Fin.snoc_castSucc] using
      (hind x).comp Fin.castSucc (Fin.castSucc_injective r)
  refine ⟨hind, fun i ↦ ?_⟩
  let br : SmoothVF I M :=
    ⟨mlieBracket I Y (Z i), contMDiff_mlieBracket Y.contMDiff (Z i).contMDiff⟩
  obtain ⟨c, hc⟩ := exists_smooth_coords_of_mem_spanDistribution hZ br (hsym i)
  exact ⟨0, c, fun x ↦ by simpa [br] using hc x⟩

/-- Remark 2.1 (3): in corank 1 (`r + 1 = finrank ℝ E`), any smooth vector field `X` such that
$\{Z_1,\ldots,Z_{n-1},X\}$ is pointwise linearly independent on `M` is automatically a
$\mathcal{C}^{\infty}$-symmetry of $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_{n-1}\})$. -/
theorem isCInfSymmetry_corank_one [FiniteDimensional ℝ E] {r : ℕ} {Z : Fin r → SmoothVF I M}
    {X : SmoothVF I M}
    (hr : r + 1 = Module.finrank ℝ E)
    (hind : ∀ x : M, LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ Z i x) (X x))) :
    IsCInfSymmetry Z X := by
  refine ⟨hind, fun i ↦ ?_⟩
  let frame : Fin (r + 1) → SmoothVF I M := Fin.snoc Z X
  have hframe_li : ∀ x : M, LinearIndependent ℝ (fun j : Fin (r + 1) ↦ frame j x) := by
    intro x
    convert hind x using 1
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp [frame]
  have hframe_gen : ∀ x : M,
      ⊤ ≤ Submodule.span ℝ (Set.range (fun j : Fin (r + 1) ↦ frame j x)) := by
    intro x
    have heq : Submodule.span ℝ (Set.range (fun j : Fin (r + 1) ↦ frame j x)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card (hframe_li x), Fintype.card_fin]
      exact hr
    exact heq.ge
  have hloc : IsLocalFrameOn I E ∞ (fun j x ↦ frame j x) Set.univ :=
    { linearIndependent := fun _ ↦ hframe_li _
      generating := fun _ ↦ hframe_gen _
      contMDiffOn := fun j ↦ (frame j).contMDiff.contMDiffOn }
  let br : SmoothVF I M :=
    { toFun := mlieBracket I X (Z i)
      contMDiff_toFun := contMDiff_mlieBracket X.contMDiff (Z i).contMDiff }
  have hcoeff_sm : ∀ j : Fin (r + 1),
      ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ hloc.coeff j x (br x)) := by
    intro j
    rw [← contMDiffOn_univ]
    exact hloc.contMDiffOn_coeff isOpen_univ le_rfl br.contMDiff.contMDiffOn j
  let lam : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x ↦ hloc.coeff (Fin.last r) x (br x), hcoeff_sm (Fin.last r)⟩
  let c : Fin r → C^∞⟮I, M; ℝ⟯ := fun k ↦
    ⟨fun x ↦ hloc.coeff k.castSucc x (br x), hcoeff_sm k.castSucc⟩
  refine ⟨lam, c, fun x ↦ ?_⟩
  have hdecomp := hloc.coeff_sum_eq (fun y ↦ br y) (Set.mem_univ x)
  rw [Fin.sum_univ_castSucc] at hdecomp
  simpa [br, lam, c, frame, add_comm] using hdecomp

/-- Leibniz formula for the Lie bracket `[h • X, Z]` of a rescaled smooth vector field
(Eq. (10)). -/
theorem mlieBracket_smul_left_apply [FiniteDimensional ℝ E] (h : C^∞⟮I, M; ℝ⟯)
    (X Z : SmoothVF I M) (x : M) :
    mlieBracket I (h • X) Z x =
      -(vfDeriv Z h x) • X x + h x • mlieBracket I X Z x := by
  have h_eq : (⇑(h • X) : (y : M) → TangentSpace I y) = ⇑h • ⇑X := by
    ext y; exact smul_vf_apply h X y
  rw [h_eq]
  have hsm := mlieBracket_smul_left (I := I) (f := h) (V := X) (W := Z) (x := x)
    (h.contMDiff.mdifferentiableAt (by simp))
    (X.contMDiff.mdifferentiableAt (by simp))
  simpa [vfDeriv_apply, add_comm] using hsm

/-- Proposition 2.1 (1): if `X` is a
$\mathcal{C}^{\infty}$-symmetry of $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_r\})$ and
$h \in C^\infty(M, \mathbb{R})$ is nowhere-vanishing on `M`, then `h • X` is also a
$\mathcal{C}^{\infty}$-symmetry of $\mathcal{Z}$. -/
theorem IsCInfSymmetry.smul [FiniteDimensional ℝ E] {r : ℕ} {Z : Fin r → SmoothVF I M}
    {X : SmoothVF I M} (hX : IsCInfSymmetry Z X) {h : C^∞⟮I, M; ℝ⟯}
    (hh : ∀ x : M, h x ≠ 0) :
    IsCInfSymmetry Z (h • X) := by
  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
  · have hli := hX.1 x
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, smul_vf_apply] at ha
    have ha' : ∑ i : Fin r, a i.castSucc • Z i x + (a (Fin.last r) * h x) • X x = 0 := by
      simpa [smul_smul] using ha
    let a' : Fin (r + 1) → ℝ :=
      Fin.snoc (fun i : Fin r ↦ a i.castSucc) (a (Fin.last r) * h x)
    let vfam : Fin (r + 1) → TangentSpace I x :=
      Fin.snoc (fun i : Fin r ↦ Z i x) (X x)
    have ha'' : ∑ j : Fin (r + 1), a' j • vfam j = 0 := by
      rw [Fin.sum_univ_castSucc]
      simpa [a', vfam] using ha'
    have hzero := hli a' ha''
    intro j
    refine Fin.lastCases ?_ ?_ j
    · have hlast : a' (Fin.last r) = 0 := hzero (Fin.last r)
      simp only [a', Fin.snoc_last, mul_eq_zero] at hlast
      exact hlast.resolve_right (hh x)
    · intro k
      simpa [a'] using hzero k.castSucc
  · obtain ⟨lam, c, hbr⟩ := hX.2 i
    let hinv : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun x ↦ (h x)⁻¹, h.contMDiff.inv₀ hh⟩
    let lam' : C^∞⟮I, M; ℝ⟯ := lam - vfDeriv (Z i) h * hinv
    let c' : Fin r → C^∞⟮I, M; ℝ⟯ := fun k ↦ h * c k
    refine ⟨lam', c', fun x ↦ ?_⟩
    rw [mlieBracket_smul_left_apply, hbr x, smul_vf_apply]
    have hcoeff : lam' x * h x = h x * lam x - vfDeriv (Z i) h x := by
      change (lam x - vfDeriv (Z i) h x * (h x)⁻¹) * h x = h x * lam x - vfDeriv (Z i) h x
      have hcancel : (h x)⁻¹ * h x = 1 := inv_mul_cancel₀ (hh x)
      calc
        (lam x - vfDeriv (Z i) h x * (h x)⁻¹) * h x
            = h x * lam x - vfDeriv (Z i) h x * ((h x)⁻¹ * h x) := by ring
        _ = h x * lam x - vfDeriv (Z i) h x := by rw [hcancel, mul_one]
    calc
      -(vfDeriv (Z i) h x) • X x + h x • (lam x • X x + ∑ k : Fin r, c k x • Z k x)
          = (h x * lam x - vfDeriv (Z i) h x) • X x +
              ∑ k : Fin r, (h x * c k x) • Z k x := by
            rw [smul_add, Finset.smul_sum, sub_smul, neg_smul, mul_smul]
            simp only [mul_smul]
            abel
      _ = (lam' x * h x) • X x + ∑ k : Fin r, (h x * c k x) • Z k x := by
            rw [hcoeff]
      _ = lam' x • (h x • X x) + ∑ k : Fin r, c' k x • Z k x := by
            rw [mul_smul]
            rfl

/-- Proposition 2.1 (2): if `Y` is a symmetry of $\mathcal{Z}$ with $\{Z_1,\ldots,Z_r,Y\}$
linearly independent, and $h \in C^\infty(M, \mathbb{R})$ is nowhere-vanishing, then `h • Y` is a
$\mathcal{C}^{\infty}$-symmetry of $\mathcal{Z}$. -/
theorem IsDistributionSymmetry.smul_isCInfSymmetry [FiniteDimensional ℝ E] {r : ℕ}
    {Z : Fin r → SmoothVF I M} {Y : SmoothVF I M}
    (hind : ∀ x : M, LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ Z i x) (Y x)))
    (hsym : IsDistributionSymmetry Z Y)
    {h : C^∞⟮I, M; ℝ⟯} (hh : ∀ x : M, h x ≠ 0) :
    IsCInfSymmetry Z (h • Y) :=
  (isCInfSymmetry_of_isDistributionSymmetry hind hsym).smul hh

/-- Corollary 2.1: a nowhere-vanishing smooth function
$f \in C^\infty(M, \mathbb{R})$ is a symmetrizing factor of `X` with respect to $\mathcal{Z}$ if
`f • X` is a symmetry of $\mathcal{Z}$. -/
@[expose] def IsSymmetrizingFactor {r : ℕ} (Z : Fin r → SmoothVF I M) (X : SmoothVF I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  (∀ x : M, f x ≠ 0) ∧ IsDistributionSymmetry Z (f • X)

/-- Corollary 2.1: for a $\mathcal{C}^{\infty}$-symmetry `X` of
$\mathcal{Z}$ satisfying $[X, Z_i] = \lambda_i X + \sum_{k=1}^r c_{ik} Z_k$, a nowhere-vanishing
smooth function `f` is a symmetrizing factor of `X` with respect to $\mathcal{Z}$ if and only if
$Z_i(f) = \lambda_i f$ for all $i = 1,\ldots,r$. -/
theorem isSymmetrizingFactor_iff [FiniteDimensional ℝ E] {r : ℕ} {Z : Fin r → SmoothVF I M}
    {X : SmoothVF I M}
    (hind : ∀ x : M, LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ Z i x) (X x)))
    {lam : Fin r → C^∞⟮I, M; ℝ⟯} {c : Fin r → Fin r → C^∞⟮I, M; ℝ⟯}
    (hbr : ∀ i : Fin r, ∀ x : M,
      mlieBracket I X (Z i) x = lam i x • X x + ∑ k : Fin r, c i k x • Z k x)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetrizingFactor Z X f ↔
      ∀ i : Fin r, ∀ x : M, vfDeriv (Z i) f x = lam i x * f x := by
  refine ⟨fun ⟨_, hsym⟩ i x ↦ ?_, fun hpde ↦ ⟨hf, fun i x ↦ ?_⟩⟩
  · have hmem : mlieBracket I (f • X) (Z i) x ∈ spanDistribution Z x := hsym i x
    rw [mem_spanDistribution_iff] at hmem
    obtain ⟨d, hd⟩ := hmem
    rw [mlieBracket_smul_left_apply, hbr i x] at hd
    have hcomb : (f x * lam i x - vfDeriv (Z i) f x) • X x +
        ∑ k : Fin r, (f x * c i k x - d k) • Z k x = 0 := by
      have h1 : -(vfDeriv (Z i) f x) • X x +
          f x • (lam i x • X x + ∑ k : Fin r, c i k x • Z k x) - ∑ k : Fin r, d k • Z k x = 0 := by
        rw [hd, sub_self]
      calc
        (f x * lam i x - vfDeriv (Z i) f x) • X x +
            ∑ k : Fin r, (f x * c i k x - d k) • Z k x
            = -(vfDeriv (Z i) f x) • X x +
                f x • (lam i x • X x + ∑ k : Fin r, c i k x • Z k x) -
                ∑ k : Fin r, d k • Z k x := by
              rw [smul_add, Finset.smul_sum, sub_smul, neg_smul, mul_smul]
              simp only [sub_smul, mul_smul, Finset.sum_sub_distrib]
              abel
        _ = 0 := h1
    have hli := hind x
    rw [Fintype.linearIndependent_iff] at hli
    let coeff : Fin (r + 1) → ℝ :=
      Fin.snoc (fun k : Fin r ↦ f x * c i k x - d k) (f x * lam i x - vfDeriv (Z i) f x)
    let vfam : Fin (r + 1) → TangentSpace I x :=
      Fin.snoc (fun k : Fin r ↦ Z k x) (X x)
    have hsum0 : ∑ j : Fin (r + 1), coeff j • vfam j = 0 := by
      rw [Fin.sum_univ_castSucc]
      simpa [coeff, vfam, add_comm] using hcomb
    have hlast : coeff (Fin.last r) = 0 := hli coeff hsum0 (Fin.last r)
    simp only [coeff, Fin.snoc_last, sub_eq_zero] at hlast
    linarith [hlast]
  · rw [mlieBracket_smul_left_apply, hbr i x, hpde i x]
    have hzero : -(lam i x * f x) • X x +
        f x • (lam i x • X x + ∑ k : Fin r, c i k x • Z k x) =
        ∑ k : Fin r, (f x * c i k x) • Z k x := by
      rw [smul_add, Finset.smul_sum, neg_smul, mul_smul]
      simp only [mul_smul]
      module
    rw [hzero, mem_spanDistribution_iff]
    exact ⟨fun k ↦ f x * c i k x, rfl⟩

end SymmetriesAndCInfSymmetries

end Papers.arxiv_2305_07509
