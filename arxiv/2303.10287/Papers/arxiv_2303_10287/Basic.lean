module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Truncated Multivariate Normal Exponential Family: Core Definitions and Integrals

Foundational definitions and positive-orthant integral identities for the one-sided truncated
multivariate normal exponential family studied by Levine, Richards, and Su (`arXiv:2303.10287v3`).

## Main declarations

- `Papers.arxiv_2303_10287.SymMat`, `Papers.arxiv_2303_10287.posOrthant`,
  `Papers.arxiv_2303_10287.orthantLebesgue`: symmetric matrix parameter carrier, open positive
  orthant $\mathbb{R}_+^d$, and Lebesgue measure restricted to $\mathbb{R}_+^d$.
- `Papers.arxiv_2303_10287.sufficientStat`, `Papers.arxiv_2303_10287.natLinearForm`,
  `Papers.arxiv_2303_10287.laplaceTransform`, `Papers.arxiv_2303_10287.naturalParamSpace`,
  `Papers.arxiv_2303_10287.cgf`, `Papers.arxiv_2303_10287.nefDensity`,
  `Papers.arxiv_2303_10287.nefMeasure`, `Papers.arxiv_2303_10287.IsRegularExpFamily`:
  sufficient statistics $T(\mathbf{t})$, Laplace transform
  $L_T(\boldsymbol{\theta}, \boldsymbol{\Theta})$, natural parameter space $\mathcal{D}$,
  cumulant-generating function $K_T$, exponential-family density
  $p(\mathbf{t}; \boldsymbol{\theta}, \boldsymbol{\Theta})$, and regularity.
- `Papers.arxiv_2303_10287.symPosSemidefRank`, `Papers.arxiv_2303_10287.omegaZero`,
  `Papers.arxiv_2303_10287.omegaRank`, `Papers.arxiv_2303_10287.omegaFull`:
  rank-$r$ positive semidefinite symmetric matrices $\mathcal{S}_r^{d \times d}$ and the parameter
  strata $\mathcal{D}_0, \mathcal{D}_r, \mathcal{D}_d$ (denoted $\Omega_0, \Omega_r, \Omega_d$ in
  earlier versions).
- `Papers.arxiv_2303_10287.setIntegral_Ioi_exp_mul`,
  `Papers.arxiv_2303_10287.setIntegral_Ioi_mul_exp_mul`,
  `Papers.arxiv_2303_10287.setIntegral_Ioi_sq_mul_exp_mul`,
  `Papers.arxiv_2303_10287.omegaFull_subset_naturalParamSpace`:
  one-dimensional exponential moment evaluations on $(0, \infty)$ and integrability on
  $\mathcal{D}_d$.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`):
  - `\label{eq_LT_omega}`,
    `\label{eq_KT_cgf}`: `sufficientStat`, `laplaceTransform`, `naturalParamSpace`, `cgf`.
  - `\label{eq_trunc_normal_nef_pdf}`: `nefDensity`, `nefMeasure`.
  - `\label{eq_A_0}`, `\label{eq_A_d}`: `omegaZero`, `omegaRank`, `omegaFull`.

## Formalization notes

None in this foundational module; see `Papers/arxiv_2303_10287/README.md` (`## Formalization Notes`)
for the strict inclusion $\bigcup_{r=0}^d \mathcal{D}_r \subsetneq \mathcal{D}$ when $d \ge 2$.
-/

public section

namespace Papers.arxiv_2303_10287

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### Carriers and Positive Orthant Measure -/

/-- The real vector space $\mathcal{S}^{d \times d}$ of symmetric $d \times d$ real matrices. -/
abbrev SymMat (d : ℕ) := selfAdjoint (Matrix (Fin d) (Fin d) ℝ)

/-- A matrix in `SymMat d` is symmetric in the sense of `Matrix.IsSymm`. -/
theorem symMat_isSymm {d : ℕ} (M : SymMat d) : (M : Matrix (Fin d) (Fin d) ℝ).IsSymm :=
  M.2

/-- Construct a `SymMat d` from a symmetric $d \times d$ real matrix. -/
def mkSymMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) : SymMat d :=
  ⟨A, hA⟩

@[simp]
theorem coe_mkSymMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) :
    ((mkSymMat A hA : SymMat d) : Matrix (Fin d) (Fin d) ℝ) = A := by
  rw [mkSymMat]

/-- The open positive orthant
$\mathbb{R}_+^d = \{\mathbf{x} \in \mathbb{R}^d : x_i > 0\ \forall i\}$. -/
def posOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 < x i}

/-- The closed nonnegative orthant
$\{\mathbf{x} \in \mathbb{R}^d : x_i \ge 0\ \forall i\}$. -/
def nonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 ≤ x i}

@[simp]
theorem mem_posOrthant_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ posOrthant d ↔ ∀ i, 0 < x i := Iff.rfl

@[simp]
theorem mem_nonnegOrthant_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- `posOrthant d` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) := by
  have h : posOrthant d = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 < x i} := by
    ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

/-- `posOrthant d` is Borel measurable. -/
theorem measurableSet_posOrthant (d : ℕ) : MeasurableSet (posOrthant d) :=
  (isOpen_posOrthant d).measurableSet

/-- `posOrthant d` is nonempty for every dimension $d$. -/
theorem nonempty_posOrthant (d : ℕ) : (posOrthant d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_lt_one⟩

/-- Lebesgue measure on $\mathbb{R}^d$ restricted to the open positive orthant $\mathbb{R}_+^d$. -/
noncomputable def orthantLebesgue (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (posOrthant d)

theorem orthantLebesgue_def (d : ℕ) :
    orthantLebesgue d = volume.restrict (posOrthant d) := by
  rw [orthantLebesgue]

/-- `orthantLebesgue d` is nonzero because `posOrthant d` is nonempty and open. -/
instance instNeZeroOrthantLebesgue (d : ℕ) : NeZero (orthantLebesgue d) where
  out h0 := by
    rw [orthantLebesgue_def, Measure.restrict_eq_zero] at h0
    exact (isOpen_posOrthant d).measure_ne_zero volume (nonempty_posOrthant d) h0

/-- `orthantLebesgue d` is sigma-finite. -/
instance instSigmaFiniteOrthantLebesgue (d : ℕ) : SigmaFinite (orthantLebesgue d) := by
  rw [orthantLebesgue_def]
  infer_instance

/-! ### Sufficient Statistics, Laplace Transform, and Natural Parameter Space -/

/-- Upper-triangular index pairs $(i, j)$ with $1 \le i \le j \le d$. -/
abbrev UpperTriIdx (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- The sufficient-statistic vector
$T(\mathbf{t}) = \{t_i\}_{i=1}^d \cup \{t_i t_j\}_{1 \le i \le j \le d}$
of dimension $k = d + \frac{1}{2} d(d+1)$ (`eq_T_of_tt`). -/
noncomputable def sufficientStat (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ UpperTriIdx d) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ t i) (fun p ↦ t p.1.1 * t p.1.2))

@[simp]
theorem sufficientStat_inl {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sufficientStat d t (Sum.inl i) = t i := by
  rw [sufficientStat]; rfl

@[simp]
theorem sufficientStat_inr {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (p : UpperTriIdx d) :
    sufficientStat d t (Sum.inr p) = t p.1.1 * t p.1.2 := by
  rw [sufficientStat]; rfl

/-- Helper identity expanding `⟪u, A.toEuclideanLin v⟫` as a double coordinate sum. -/
private lemma inner_toEuclideanLin_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * u i * v j := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The natural-parameter linear-quadratic exponent
$\boldsymbol{\theta}'\mathbf{w} - \mathbf{w}'\boldsymbol{\Theta}\mathbf{w}$
(`eq_Laplace_transform`). -/
noncomputable def natLinearForm (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪θ, w⟫ - ⟪w, (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w⟫

theorem natLinearForm_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    (w : EuclideanSpace ℝ (Fin d)) :
    natLinearForm d θ M w =
      ⟪θ, w⟫ - ⟪w, (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w⟫ := by
  rw [natLinearForm]

/-- Expansion of `natLinearForm d θ M w` in coordinates. -/
theorem natLinearForm_eq_sum {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    (w : EuclideanSpace ℝ (Fin d)) :
    natLinearForm d θ M w =
      ∑ i, θ i * w i - ∑ i, ∑ j, (M : Matrix (Fin d) (Fin d) ℝ) i j * w i * w j := by
  rw [natLinearForm_def, inner_toEuclideanLin_eq_sum, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  refine congrArg₂ (· - ·) ?_ rfl
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (w.ofLp i) (θ.ofLp i)

/-- Symmetric matrix associated to a sufficient-statistic dual parameter
$\boldsymbol{\omega} \in \mathbb{R}^k$. -/
noncomputable def paramMatOfDual {d : ℕ} (ω : EuclideanSpace ℝ (Fin d ⊕ UpperTriIdx d)) :
    SymMat d :=
  mkSymMat (Matrix.of fun i j ↦
    if h : i = j then -ω (Sum.inr ⟨(i, j), le_of_eq h⟩)
    else if hij : i ≤ j then -(ω (Sum.inr ⟨(i, j), hij⟩) / 2)
    else -(ω (Sum.inr ⟨(j, i), le_of_not_ge hij⟩) / 2)) (by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      by_cases hle : i ≤ j
      · have hnot : ¬ j ≤ i := not_le.mpr (lt_of_le_of_ne hle hij)
        simp [hij, hji, hle, hnot]
      · have hle' : j ≤ i := le_of_not_ge hle
        simp [hij, hji, hle, hle'])

/-- Every linear combination `⟪ω, sufficientStat d w⟫` equals `natLinearForm d θ M w` for
explicit $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathbb{R}^d \times
\mathcal{S}^{d \times d}$. -/
theorem inner_sufficientStat_eq_natLinearForm {d : ℕ}
    (ω : EuclideanSpace ℝ (Fin d ⊕ UpperTriIdx d)) (w : EuclideanSpace ℝ (Fin d)) :
    ⟪ω, sufficientStat d w⟫ =
      natLinearForm d (WithLp.toLp 2 (fun i ↦ ω (Sum.inl i))) (paramMatOfDual ω) w := by
  rw [natLinearForm_eq_sum, PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, sufficientStat_inl, sufficientStat_inr,
    paramMatOfDual, coe_mkSymMat]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← Finset.sum_neg_distrib]
    have hsum_eq :
        ∑ p : UpperTriIdx d, w p.1.1 * w p.1.2 * ω (Sum.inr p) =
          ∑ i : Fin d, ∑ j : Fin d,
            if h : i = j then w i * w j * ω (Sum.inr ⟨(i, j), le_of_eq h⟩)
            else if hij : i ≤ j then (w i * w j * ω (Sum.inr ⟨(i, j), hij⟩)) / 2
            else (w j * w i * ω (Sum.inr ⟨(j, i), le_of_not_ge hij⟩)) / 2 := by
      rw [← Fintype.sum_prod_type']
      let f : Fin d × Fin d → UpperTriIdx d := fun q ↦
        if h : q.1 ≤ q.2 then ⟨(q.1, q.2), h⟩ else ⟨(q.2, q.1), le_of_not_ge h⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      obtain ⟨⟨a, b⟩, hab⟩ := p
      by_cases heq : a = b
      · subst heq
        have hfib : (Finset.univ.filter fun q : Fin d × Fin d ↦ f q = ⟨(a, a), le_rfl⟩) =
            {(a, a)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, f]
          split_ifs <;> simp [and_comm]
        rw [hfib, Finset.sum_singleton]
        simp
      · have hfib : (Finset.univ.filter fun q : Fin d × Fin d ↦ f q = ⟨(a, b), hab⟩) =
            {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, f]
          split_ifs with huv
          · simp only [Subtype.mk.injEq, Prod.mk.injEq]
            exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩, by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨rfl, rfl⟩
              · exact False.elim (heq (le_antisymm hab huv))⟩
          · simp only [Subtype.mk.injEq, Prod.mk.injEq]
            exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact False.elim (huv hab)
              · exact ⟨rfl, rfl⟩⟩
        have hne_pair : (a, b) ≠ (b, a) := fun h ↦ heq (Prod.mk.inj h).1
        have hnot_ba : ¬ b ≤ a := not_le.mpr (lt_of_le_of_ne hab heq)
        rw [hfib, Finset.sum_pair hne_pair]
        simp only [heq, ↓reduceDIte, hab, Ne.symm heq, hnot_ba]
        ring
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.of_apply]
    split_ifs <;> ring

/-- The Laplace transform $L_T(\boldsymbol{\theta}, \boldsymbol{\Theta}) =
\int_{\mathbf{w} > \mathbf{0}}
\exp(\boldsymbol{\theta}'\mathbf{w} - \mathbf{w}'\boldsymbol{\Theta}\mathbf{w})\,d\mathbf{w}$
(`eq_Laplace_transform`). -/
noncomputable def laplaceTransform (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : ℝ :=
  ∫ w, Real.exp (natLinearForm d θ M w) ∂(orthantLebesgue d)

theorem laplaceTransform_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    laplaceTransform d θ M =
      ∫ w, Real.exp (natLinearForm d θ M w) ∂(orthantLebesgue d) := by
  rw [laplaceTransform]

/-- The natural parameter space
$\mathcal{D} = \{(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathbb{R}^d \times
\mathcal{S}^{d \times d} : L_T(\boldsymbol{\theta}, \boldsymbol{\Theta}) < \infty\}$. -/
def naturalParamSpace (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | Integrable (fun w ↦ Real.exp (natLinearForm d p.1 p.2 w)) (orthantLebesgue d)}

@[simp]
theorem mem_naturalParamSpace_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ naturalParamSpace d ↔
      Integrable (fun w ↦ Real.exp (natLinearForm d p.1 p.2 w)) (orthantLebesgue d) := Iff.rfl

/-- `natLinearForm d θ M` is continuous in `w`. -/
theorem continuous_natLinearForm {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    Continuous (natLinearForm d θ M) := by
  have h : natLinearForm d θ M =
      fun w ↦ ⟪θ, w⟫ - ⟪w, (M : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w⟫ :=
    funext (natLinearForm_def d θ M)
  exact h ▸ (continuous_const.inner continuous_id).sub
    (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _))

/-- For every $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$, the Laplace transform
$L_T(\boldsymbol{\theta}, \boldsymbol{\Theta})$ is strictly positive. -/
theorem laplaceTransform_pos_of_mem {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp : p ∈ naturalParamSpace d) :
    0 < laplaceTransform d p.1 p.2 := by
  rw [laplaceTransform_def]
  have hpos_int : (∫ w, Real.exp (natLinearForm d p.1 p.2 w) ∂(orthantLebesgue d)) ≠ 0 := by
    intro h0
    have hae : (fun w ↦ Real.exp (natLinearForm d p.1 p.2 w)) =ᵐ[orthantLebesgue d] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun w ↦ Real.exp_nonneg _) hp).mp h0
    obtain ⟨w, hw⟩ := hae.exists
    exact (Real.exp_pos _).ne' hw
  exact lt_of_le_of_ne
    (integral_nonneg fun w ↦ Real.exp_nonneg _)
    (Ne.symm hpos_int)

/-- The cumulant-generating function $K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}) =
\log L_T(\boldsymbol{\theta}, \boldsymbol{\Theta})$ (`eq_KT_cgf`). -/
noncomputable def cgf (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : ℝ :=
  Real.log (laplaceTransform d θ M)

theorem cgf_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    cgf d θ M = Real.log (laplaceTransform d θ M) := by
  rw [cgf]

/-- The natural exponential-family probability density
$p(\mathbf{t}; \boldsymbol{\theta}, \boldsymbol{\Theta}) =
\exp(\boldsymbol{\theta}'\mathbf{t} - \mathbf{t}'\boldsymbol{\Theta}\mathbf{t} -
K_T(\boldsymbol{\theta}, \boldsymbol{\Theta}))$ for $\mathbf{t} \in \mathbb{R}_+^d$
(`eq_trunc_normal_nef_pdf`). -/
noncomputable def nefDensity (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (posOrthant d).indicator (fun w ↦ Real.exp (natLinearForm d θ M w - cgf d θ M)) t

@[simp]
theorem nefDensity_of_mem {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ posOrthant d) :
    nefDensity d θ M t = Real.exp (natLinearForm d θ M t - cgf d θ M) := by
  rw [nefDensity, indicator_of_mem ht]

@[simp]
theorem nefDensity_of_notMem {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∉ posOrthant d) :
    nefDensity d θ M t = 0 := by
  rw [nefDensity, indicator_of_notMem ht]

/-- The exponential-family measure
$p(\mathbf{t}; \boldsymbol{\theta}, \boldsymbol{\Theta})\,d\mathbf{t}$ on $\mathbb{R}_+^d$. -/
noncomputable def nefMeasure (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (orthantLebesgue d).withDensity (fun t ↦ ENNReal.ofReal (nefDensity d θ M t))

theorem nefMeasure_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    nefMeasure d θ M =
      (orthantLebesgue d).withDensity (fun t ↦ ENNReal.ofReal (nefDensity d θ M t)) := by
  rw [nefMeasure]

/-- An exponential family is *regular* if its natural parameter space $\mathcal{D}$ is open. -/
def IsRegularExpFamily (d : ℕ) : Prop :=
  IsOpen (naturalParamSpace d)

@[simp]
theorem isRegularExpFamily_iff (d : ℕ) :
    IsRegularExpFamily d ↔ IsOpen (naturalParamSpace d) := Iff.rfl

/-! ### Parameter Space Strata $\Omega_0, \Omega_r, \Omega_d$ -/

/-- The stratum $\mathcal{S}_r^{d \times d}$ of symmetric $d \times d$ positive semidefinite
matrices of rank $r$. -/
def symPosSemidefRank (d r : ℕ) : Set (SymMat d) :=
  {M | (M : Matrix (Fin d) (Fin d) ℝ).PosSemidef ∧ (M : Matrix (Fin d) (Fin d) ℝ).rank = r}

@[simp]
theorem mem_symPosSemidefRank_iff {d r : ℕ} {M : SymMat d} :
    M ∈ symPosSemidefRank d r ↔
      (M : Matrix (Fin d) (Fin d) ℝ).PosSemidef ∧ (M : Matrix (Fin d) (Fin d) ℝ).rank = r :=
  Iff.rfl

/-- Characterization of $\mathcal{S}_0^{d \times d} = \{\mathbf{0}\}$. -/
theorem symPosSemidefRank_zero_eq (d : ℕ) :
    symPosSemidefRank d 0 = {(0 : SymMat d)} := by
  ext M
  simp only [mem_symPosSemidefRank_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hpsd, hrank⟩
    classical
    rw [hpsd.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_eq_zero_iff] at hrank
    have heig0 : hpsd.isHermitian.eigenvalues = 0 := by
      ext i
      by_contra hne
      exact hrank.false ⟨i, hne⟩
    have hmat0 : (M : Matrix (Fin d) (Fin d) ℝ) = 0 :=
      hpsd.isHermitian.eigenvalues_eq_zero_iff.mp heig0
    exact Subtype.ext hmat0
  · rintro rfl
    exact ⟨Matrix.PosSemidef.zero, Matrix.rank_zero⟩

/-- Characterization of $\mathcal{S}_d^{d \times d}$ as symmetric positive definite matrices. -/
theorem mem_symPosSemidefRank_full_iff {d : ℕ} {M : SymMat d} :
    M ∈ symPosSemidefRank d d ↔ (M : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  simp only [mem_symPosSemidefRank_iff]
  constructor
  · rintro ⟨hpsd, hrank⟩
    classical
    rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
    intro i
    by_contra hle
    have heig0 : hpsd.isHermitian.eigenvalues i = 0 :=
      le_antisymm (not_lt.mp hle) (hpsd.eigenvalues_nonneg i)
    have hcard_lt : Fintype.card {j : Fin d // hpsd.isHermitian.eigenvalues j ≠ 0} < d := by
      let f : {j : Fin d // hpsd.isHermitian.eigenvalues j ≠ 0} → {j : Fin d // j ≠ i} :=
        fun j ↦ ⟨j.1, fun hij ↦ j.2 (hij ▸ heig0)⟩
      have hinj : Function.Injective f := fun a b hab ↦
        Subtype.ext (Subtype.mk.inj hab)
      have hlt : Fintype.card {j : Fin d // j ≠ i} < Fintype.card (Fin d) :=
        Fintype.card_subtype_lt (p := fun j : Fin d ↦ j ≠ i) (fun h : i ≠ i ↦ h rfl)
      simp only [Fintype.card_fin] at hlt
      exact (Fintype.card_le_of_injective f hinj).trans_lt hlt
    rw [hpsd.isHermitian.rank_eq_card_non_zero_eigs] at hrank
    omega
  · intro hpd
    refine ⟨hpd.posSemidef, ?_⟩
    classical
    rw [hpd.1.rank_eq_card_non_zero_eigs]
    have huniv : ∀ j : Fin d, hpd.1.eigenvalues j ≠ 0 := fun j ↦ (hpd.eigenvalues_pos j).ne'
    simp [huniv]

/-- The rank-$0$ natural parameter stratum
$\Omega_0 := \{(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathbb{R}^d \times
\mathcal{S}_0^{d \times d} : \boldsymbol{\theta} < \mathbf{0}\}$ (`eq_A_0`). -/
def omegaZero (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | p.2 ∈ symPosSemidefRank d 0 ∧ ∀ i, p.1 i < 0}

@[simp]
theorem mem_omegaZero_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ omegaZero d ↔ p.2 ∈ symPosSemidefRank d 0 ∧ ∀ i, p.1 i < 0 := Iff.rfl

/-- Orthogonal block columns $\mathbf{H}_1 \in \mathbb{R}^{d \times r}$ from an orthogonal
matrix $\mathbf{H} \in O(d)$ and $r \le d$. -/
def orthBlockLeft {d r : ℕ} (hr : r ≤ d) (H : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i k ↦ (H : Matrix (Fin d) (Fin d) ℝ) i (Fin.castLE hr k)

@[simp]
theorem orthBlockLeft_apply {d r : ℕ} (hr : r ≤ d) (H : Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) (k : Fin r) :
    orthBlockLeft hr H i k = (H : Matrix (Fin d) (Fin d) ℝ) i (Fin.castLE hr k) := by
  rw [orthBlockLeft, Matrix.of_apply]

/-- Orthogonal block columns $\mathbf{H}_2 \in \mathbb{R}^{d \times (d-r)}$ from an orthogonal
matrix $\mathbf{H} \in O(d)$ and $r \le d$. -/
def orthBlockRight {d r : ℕ} (hr : r ≤ d) (H : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin (d - r)) ℝ :=
  Matrix.of fun i l ↦
    (H : Matrix (Fin d) (Fin d) ℝ) i
      ((finSumFinEquiv (m := r) (n := d - r) (Sum.inr l)).cast (Nat.add_sub_of_le hr))

@[simp]
theorem orthBlockRight_apply {d r : ℕ} (hr : r ≤ d) (H : Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) (l : Fin (d - r)) :
    orthBlockRight hr H i l =
      (H : Matrix (Fin d) (Fin d) ℝ) i
        ((finSumFinEquiv (m := r) (n := d - r) (Sum.inr l)).cast (Nat.add_sub_of_le hr)) := by
  rw [orthBlockRight, Matrix.of_apply]

/-- The conditional finiteness condition in (`eq_A_r`) for rank-$r$ positive semidefinite
$\boldsymbol{\Theta}$ with orthogonal diagonalization
$\mathbf{H}'\boldsymbol{\Theta}\mathbf{H} =
\mathrm{diag}(\lambda_1,\ldots,\lambda_r,0,\ldots,0)$. -/
def rankSliceIntegrable (d r : ℕ) (hr : r ≤ d) (θ : EuclideanSpace ℝ (Fin d))
    (H : Matrix.orthogonalGroup (Fin d) ℝ) (lam : Fin r → ℝ) : Prop :=
  let H1 := orthBlockLeft hr H
  let H2 := orthBlockRight hr H
  let innerFn : (Fin r → ℝ) → (Fin (d - r) → ℝ) → ℝ := fun w1 w2 ↦
    ({v : Fin (d - r) → ℝ | ∀ i : Fin d,
        0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i}).indicator
      (fun v ↦ Real.exp (θ.ofLp ⬝ᵥ Matrix.mulVec H2 v)) w2
  let gaussWeight : (Fin r → ℝ) → ℝ := fun w1 ↦
    ∏ k : Fin r,
      Real.exp (-(lam k) *
        (w1 k - (Matrix.mulVec (Matrix.transpose H1) θ.ofLp) k / (2 * lam k)) ^ 2)
  (∀ᵐ w1 ∂(volume : Measure (Fin r → ℝ)), Integrable (innerFn w1) volume) ∧
    Integrable (fun w1 ↦ gaussWeight w1 * ∫ w2, innerFn w1 w2) volume

theorem rankSliceIntegrable_iff (d r : ℕ) (hr : r ≤ d) (θ : EuclideanSpace ℝ (Fin d))
    (H : Matrix.orthogonalGroup (Fin d) ℝ) (lam : Fin r → ℝ) :
    rankSliceIntegrable d r hr θ H lam ↔
      let H1 := orthBlockLeft hr H
      let H2 := orthBlockRight hr H
      let innerFn : (Fin r → ℝ) → (Fin (d - r) → ℝ) → ℝ := fun w1 w2 ↦
        ({v : Fin (d - r) → ℝ | ∀ i : Fin d,
            0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i}).indicator
          (fun v ↦ Real.exp (θ.ofLp ⬝ᵥ Matrix.mulVec H2 v)) w2
      let gaussWeight : (Fin r → ℝ) → ℝ := fun w1 ↦
        ∏ k : Fin r,
          Real.exp (-(lam k) *
            (w1 k - (Matrix.mulVec (Matrix.transpose H1) θ.ofLp) k / (2 * lam k)) ^ 2)
      (∀ᵐ w1 ∂(volume : Measure (Fin r → ℝ)), Integrable (innerFn w1) volume) ∧
        Integrable (fun w1 ↦ gaussWeight w1 * ∫ w2, innerFn w1 w2) volume := Iff.rfl

/-- The rank-$r$ natural parameter stratum $\Omega_r$ for $1 \le r \le d - 1$ (`eq_A_r`). -/
def omegaRank (d r : ℕ) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | 1 ≤ r ∧ r ≤ d - 1 ∧ p.2 ∈ symPosSemidefRank d r ∧
    ∃ (hr : r ≤ d) (H : Matrix.orthogonalGroup (Fin d) ℝ) (lam : Fin r → ℝ),
      (∀ k, 0 < lam k) ∧
      Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ) * (p.2 : Matrix (Fin d) (Fin d) ℝ) *
        (H : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.diagonal (fun idx : Fin d ↦
          Sum.elim lam 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
            (idx.cast (Nat.add_sub_of_le hr).symm))) ∧
      rankSliceIntegrable d r hr p.1 H lam}

@[simp]
theorem mem_omegaRank_iff {d r : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ omegaRank d r ↔
      1 ≤ r ∧ r ≤ d - 1 ∧ p.2 ∈ symPosSemidefRank d r ∧
        ∃ (hr : r ≤ d) (H : Matrix.orthogonalGroup (Fin d) ℝ) (lam : Fin r → ℝ),
          (∀ k, 0 < lam k) ∧
          Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ) * (p.2 : Matrix (Fin d) (Fin d) ℝ) *
            (H : Matrix (Fin d) (Fin d) ℝ) =
            Matrix.diagonal (fun idx : Fin d ↦
              Sum.elim lam 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
                (idx.cast (Nat.add_sub_of_le hr).symm))) ∧
          rankSliceIntegrable d r hr p.1 H lam := Iff.rfl

/-- The full-rank natural parameter stratum
$\Omega_d := \mathbb{R}^d \times \mathcal{S}_d^{d \times d}$ (`eq_A_d`). -/
def omegaFull (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | p.2 ∈ symPosSemidefRank d d}

@[simp]
theorem mem_omegaFull_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ omegaFull d ↔ (p.2 : Matrix (Fin d) (Fin d) ℝ).PosDef :=
  mem_symPosSemidefRank_full_iff

/-! ### Foundational One-Dimensional and Gaussian Integral Lemmas -/

/-- Integrability of $x \mapsto e^{a x}$ on $(0, \infty)$ for $a < 0$. -/
theorem integrableOn_Ioi_exp_mul {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (a * x)) (Ioi 0) := by
  have ha_pos : 0 < -a := neg_pos.mpr ha
  have h := integrableOn_exp_neg_mul_of_isBigO_exp (a := 0) (b := -a) (c := 0)
    (f := fun _ : ℝ ↦ (1 : ℝ))
    (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
    (by simpa using (Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) atTop)) ha_pos
  refine (h.mono_set Ioi_subset_Ici_self).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp

/-- Evaluation $\int_0^\infty e^{a x}\,dx = (-a)^{-1}$ for $a < 0$. -/
theorem setIntegral_Ioi_exp_mul {a : ℝ} (ha : a < 0) :
    ∫ x in Ioi (0 : ℝ), Real.exp (a * x) = (-a)⁻¹ := by
  have ha_ne : a ≠ 0 := ha.ne
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ a⁻¹ * Real.exp (a * t)) (Real.exp (a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (Real.exp (a * x) * a) x :=
      (Real.hasDerivAt_exp (a * x)).comp x h1
    convert h2.const_mul a⁻¹ using 1
    field_simp [ha_ne]
  have htend : Tendsto (fun t : ℝ ↦ a⁻¹ * Real.exp (a * t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg ha tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul a⁻¹
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_exp_mul ha) htend]
  rw [mul_zero, Real.exp_zero, mul_one, zero_sub]
  ring

/-- Integrability of $x \mapsto x e^{a x}$ on $(0, \infty)$ for $a < 0$. -/
theorem integrableOn_Ioi_mul_exp_mul {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (a * x)) (Ioi 0) := by
  have ha2 : 0 < (-a) / 2 := by linarith
  have hbig : (fun x : ℝ ↦ x) =O[atTop] fun x : ℝ ↦ Real.exp (((-a) / 2) * x) := by
    have ht : Tendsto (fun x : ℝ ↦ x / Real.exp (((-a) / 2) * x)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (b := (-a) / 2) ha2
      refine h.congr fun x ↦ ?_
      rw [Real.rpow_one, div_eq_mul_inv (a := x), ← Real.exp_neg]
      congr 2; ring
    exact (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun x hx ↦
      False.elim ((Real.exp_pos _).ne' hx))).mpr ht |>.isBigO
  have h := integrableOn_exp_neg_mul_of_isBigO_exp (a := (-a) / 2) (b := -a) (c := 0)
    (f := fun x : ℝ ↦ x)
    (continuousOn_id.locallyIntegrableOn measurableSet_Ici) hbig (by linarith)
  refine (h.mono_set Ioi_subset_Ici_self).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [neg_neg, mul_comm]

/-- Evaluation $\int_0^\infty x e^{a x}\,dx = (-a)^{-2}$ for $a < 0$. -/
theorem setIntegral_Ioi_mul_exp_mul {a : ℝ} (ha : a < 0) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (a * x) = (-a)⁻¹ ^ 2 := by
  have ha_ne : a ≠ 0 := ha.ne
  let F : ℝ → ℝ := fun t ↦ (a⁻¹ * t - a⁻¹ ^ 2) * Real.exp (a * t)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (x * Real.exp (a * x)) x := by
    intro x _
    have hpoly : HasDerivAt (fun t : ℝ ↦ a⁻¹ * t - a⁻¹ ^ 2) a⁻¹ x := by
      simpa using ((hasDerivAt_id x).const_mul a⁻¹).sub_const (a⁻¹ ^ 2)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (Real.exp (a * x) * a) x :=
      (Real.hasDerivAt_exp (a * x)).comp x (by simpa using (hasDerivAt_id x).const_mul a)
    convert hpoly.mul hexp using 1
    field_simp [ha_ne]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ha_pos : 0 < -a := neg_pos.mpr ha
    have ht1 : Tendsto (fun t : ℝ ↦ t * Real.exp (a * t)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (b := -a) ha_pos
      refine h.congr fun t ↦ ?_
      rw [Real.rpow_one]
      congr 2; ring
    have ht2 : Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg ha tendsto_id)
    have hrewrite : F = fun t : ℝ ↦
        a⁻¹ * (t * Real.exp (a * t)) - a⁻¹ ^ 2 * Real.exp (a * t) := by
      ext t; dsimp only [F]; ring
    rw [hrewrite]
    have hsub := (ht1.const_mul a⁻¹).sub (ht2.const_mul (a⁻¹ ^ 2))
    rwa [mul_zero, mul_zero, sub_zero] at hsub
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_mul_exp_mul ha) htend]
  dsimp only [F]
  rw [mul_zero, zero_sub, mul_zero, Real.exp_zero, mul_one]
  ring

/-- Integrability of $x \mapsto x^2 e^{a x}$ on $(0, \infty)$ for $a < 0$. -/
theorem integrableOn_Ioi_sq_mul_exp_mul {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (a * x)) (Ioi 0) := by
  have ha2 : 0 < (-a) / 2 := by linarith
  have hbig : (fun x : ℝ ↦ x ^ 2) =O[atTop] fun x : ℝ ↦ Real.exp (((-a) / 2) * x) := by
    have ht : Tendsto (fun x : ℝ ↦ x ^ 2 / Real.exp (((-a) / 2) * x)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (b := (-a) / 2) ha2
      refine h.congr fun x ↦ ?_
      rw [Real.rpow_two, div_eq_mul_inv (a := x ^ 2), ← Real.exp_neg]
      congr 2; ring
    exact (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun x hx ↦
      False.elim ((Real.exp_pos _).ne' hx))).mpr ht |>.isBigO
  have h := integrableOn_exp_neg_mul_of_isBigO_exp (a := (-a) / 2) (b := -a) (c := 0)
    (f := fun x : ℝ ↦ x ^ 2)
    ((continuous_pow 2).continuousOn.locallyIntegrableOn measurableSet_Ici) hbig
    (by linarith)
  refine (h.mono_set Ioi_subset_Ici_self).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [neg_neg, mul_comm]

/-- Evaluation $\int_0^\infty x^2 e^{a x}\,dx = 2 (-a)^{-3}$ for $a < 0$. -/
theorem setIntegral_Ioi_sq_mul_exp_mul {a : ℝ} (ha : a < 0) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (a * x) = 2 * (-a)⁻¹ ^ 3 := by
  have ha_ne : a ≠ 0 := ha.ne
  let F : ℝ → ℝ := fun t ↦ (a⁻¹ * t ^ 2 - 2 * a⁻¹ ^ 2 * t + 2 * a⁻¹ ^ 3) * Real.exp (a * t)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (x ^ 2 * Real.exp (a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ a⁻¹ * t ^ 2) (a⁻¹ * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul a⁻¹)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * a⁻¹ ^ 2 * t) (2 * a⁻¹ ^ 2 * 1) x :=
      (hasDerivAt_id x).const_mul (2 * a⁻¹ ^ 2)
    have hpoly : HasDerivAt (fun t : ℝ ↦ a⁻¹ * t ^ 2 - 2 * a⁻¹ ^ 2 * t + 2 * a⁻¹ ^ 3)
        (a⁻¹ * (2 * x) - 2 * a⁻¹ ^ 2 * 1) x :=
      (h1.sub h2).add_const (2 * a⁻¹ ^ 3)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (Real.exp (a * x) * a) x :=
      (Real.hasDerivAt_exp (a * x)).comp x (by simpa using (hasDerivAt_id x).const_mul a)
    convert hpoly.mul hexp using 1
    field_simp [ha_ne]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ha_pos : 0 < -a := neg_pos.mpr ha
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (a * t)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (b := -a) ha_pos
      refine h.congr fun t ↦ ?_
      rw [Real.rpow_two]
      congr 2; ring
    have ht1 : Tendsto (fun t : ℝ ↦ t * Real.exp (a * t)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (b := -a) ha_pos
      refine h.congr fun t ↦ ?_
      rw [Real.rpow_one]
      congr 2; ring
    have ht0 : Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg ha tendsto_id)
    have hrewrite : F = fun t : ℝ ↦
        a⁻¹ * (t ^ 2 * Real.exp (a * t)) -
          2 * a⁻¹ ^ 2 * (t * Real.exp (a * t)) +
          2 * a⁻¹ ^ 3 * Real.exp (a * t) := by
      ext t; dsimp only [F]; ring
    rw [hrewrite]
    have hadd := ((ht2.const_mul a⁻¹).sub (ht1.const_mul (2 * a⁻¹ ^ 2))).add
      (ht0.const_mul (2 * a⁻¹ ^ 3))
    rwa [mul_zero, mul_zero, mul_zero, sub_zero, add_zero] at hadd
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_sq_mul_exp_mul ha) htend]
  dsimp only [F]
  have hz2 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hz2, mul_zero, mul_zero, sub_zero, zero_add, mul_zero, Real.exp_zero, mul_one]
  ring

/-- Completing the square for a symmetric positive definite precision matrix $\boldsymbol{\Psi}$:
$\boldsymbol{\theta}'\mathbf{w} - \frac{1}{2}\mathbf{w}'\boldsymbol{\Psi}\mathbf{w} =
\frac{1}{2}\boldsymbol{\mu}'\boldsymbol{\Psi}\boldsymbol{\mu} -
\frac{1}{2}(\mathbf{w} - \boldsymbol{\mu})'\boldsymbol{\Psi}(\mathbf{w} - \boldsymbol{\mu})$
where $\boldsymbol{\mu} = \boldsymbol{\Psi}^{-1}\boldsymbol{\theta}$. -/
theorem complete_square_posDef {d : ℕ} {Ψ : Matrix (Fin d) (Fin d) ℝ} (hΨ : Ψ.PosDef)
    (θ w : EuclideanSpace ℝ (Fin d)) :
    ⟪θ, w⟫ - (1 / 2 : ℝ) * ⟪w, Ψ.toEuclideanLin w⟫ =
      (1 / 2 : ℝ) * ⟪Ψ⁻¹.toEuclideanLin θ, Ψ.toEuclideanLin (Ψ⁻¹.toEuclideanLin θ)⟫ -
        (1 / 2 : ℝ) * ⟪w - Ψ⁻¹.toEuclideanLin θ, Ψ.toEuclideanLin (w - Ψ⁻¹.toEuclideanLin θ)⟫ := by
  set μ : EuclideanSpace ℝ (Fin d) := Ψ⁻¹.toEuclideanLin θ
  have hΨ_mul : Ψ * Ψ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Ψ ((Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ.isUnit)
  have hΨμ : Ψ.toEuclideanLin μ = θ := by
    ext i
    simp only [μ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, hΨ_mul, Matrix.one_mulVec]
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪u, Ψ.toEuclideanLin v⟫ = ⟪v, Ψ.toEuclideanLin u⟫ := by
    intro u v
    rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Ψ j i = Ψ i j := congrFun (congrFun hΨ.1.eq i) j
    rw [hij]
    ring
  have hexp : ⟪w - μ, Ψ.toEuclideanLin (w - μ)⟫ =
      ⟪w, Ψ.toEuclideanLin w⟫ - 2 * ⟪θ, w⟫ + ⟪μ, Ψ.toEuclideanLin μ⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm μ w, hΨμ,
      real_inner_comm w θ]
    ring
  rw [hexp]
  ring

/-- Every pair $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \Omega_d$ (with $\boldsymbol{\Theta}$
symmetric positive definite) belongs to the natural parameter space $\mathcal{D}$ (`eq_A_d`). -/
theorem omegaFull_subset_naturalParamSpace (d : ℕ) :
    omegaFull d ⊆ naturalParamSpace d := by
  rintro ⟨θ, M⟩ hM
  rw [mem_omegaFull_iff] at hM
  rw [mem_naturalParamSpace_iff, orthantLebesgue_def]
  refine Integrable.integrableOn ?_
  let Ψ : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • (M : Matrix (Fin d) (Fin d) ℝ)
  have hΨ : Ψ.PosDef := hM.smul (by norm_num : (0 : ℝ) < 2)
  let covMat : Matrix (Fin d) (Fin d) ℝ := Ψ⁻¹
  have hcov : covMat.PosDef := hΨ.inv
  have hcov_inv : covMat⁻¹ = Ψ :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΨ.isUnit)
  let μ : EuclideanSpace ℝ (Fin d) := covMat.toEuclideanLin θ
  have hgauss : Integrable (multivariateGaussianPDFReal μ covMat) volume := by
    have hwith := multivariateGaussian_eq_withDensity hcov μ
    have hfin : ∫⁻ x, multivariateGaussianPDF μ covMat x ∂volume ≠ ⊤ := by
      have huniv : (volume.withDensity (multivariateGaussianPDF μ covMat)) univ = 1 := by
        rw [← hwith]; exact measure_univ
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
      rw [huniv]; exact ENNReal.one_ne_top
    refine ⟨(measurable_multivariateGaussianPDFReal μ covMat).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ a, ‖multivariateGaussianPDFReal μ covMat a‖ₑ ∂volume) =
        ∫⁻ x, multivariateGaussianPDF μ covMat x ∂volume := by
      refine lintegral_congr fun x ↦ ?_
      rw [multivariateGaussianPDF_def,
        Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg μ covMat x)]
    rw [heq]
    exact lt_top_iff_ne_top.mpr hfin
  let c : ℝ := ((2 * Real.pi) ^ (-(d : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2))⁻¹ *
    Real.exp ((1 / 2 : ℝ) * ⟪μ, Ψ.toEuclideanLin μ⟫)
  refine (hgauss.const_mul c).congr (ae_of_all _ fun w ↦ ?_)
  have hdet : 0 < covMat.det := hcov.det_pos
  have hconst_ne : (2 * Real.pi) ^ (-(d : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.rpow_pos_of_pos hdet _).ne'
  have hsq := complete_square_posDef hΨ θ w
  have hnat : natLinearForm d θ M w = ⟪θ, w⟫ - (1 / 2 : ℝ) * ⟪w, Ψ.toEuclideanLin w⟫ := by
    rw [natLinearForm_def, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
    have hsum2 : (∑ i, ∑ j, Ψ i j * w i * w j) =
        2 * ∑ i, ∑ j, (M : Matrix (Fin d) (Fin d) ℝ) i j * w i * w j := by
      simp only [Ψ, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum2]
    ring
  rw [multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, hcov_inv]
  have hcancel : c * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪w - μ, Ψ.toEuclideanLin (w - μ)⟫ / 2)) =
      Real.exp ((1 / 2 : ℝ) * ⟪μ, Ψ.toEuclideanLin μ⟫) *
        Real.exp (-⟪w - μ, Ψ.toEuclideanLin (w - μ)⟫ / 2) := by
    dsimp only [c]
    field_simp [hconst_ne]
  rw [hcancel, ← Real.exp_add, hnat, hsq]
  congr 1
  ring

end Papers.arxiv_2303_10287
