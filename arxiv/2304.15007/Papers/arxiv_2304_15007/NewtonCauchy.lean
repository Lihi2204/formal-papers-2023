module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.WeightedSobolev

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Newton's Second Law Cauchy Problem (`\eqref{newton0}`)

This module sets up the limit Cauchy problem (`\eqref{newton0}`) of Mainini and Percivale
(`arXiv:2304.15007`) on $\mathbb{R}^+ = (0, \infty)$:
$$
\begin{cases}
  m \mathbf{y}'' = \mathbf{f}, & t > 0, \\
  \mathbf{y}(0) = \mathbf{u}_0, \qquad \mathbf{y}'(0) = \mathbf{v}_0.
\end{cases}
$$

## Main declarations

* `IsNewtonCauchySolution`: predicate for `y ∈ W^{2,1}_{loc}(ℝ⁺; ℝ^N)` satisfying
  `m • w21SecondDeriv y t = f t` a.e. on `(0, ∞)` together with `w21TraceZero y = u₀` and
  `w21DerivTraceZero y = v₀`.
* `newtonCauchySolution`: the canonical $C^1([0, \infty); \mathbb{R}^N)$ solution
  $\overline{\mathbf{y}}(t) = \mathbf{u}_0 + t \mathbf{v}_0 +
  \int_0^t (t - s) m^{-1} \mathbf{f}(s)\,ds$.
* `IsNewtonCauchySolution.w21Rep_eq_taylor`, `newtonCauchySolution_eq_taylor`: Taylor-integral
  formula on `[0, ∞)` when `m > 0` and `f ∈ L^∞(ℝ⁺; ℝ^N)`.
* `isNewtonCauchySolution_newtonCauchySolution`, `newtonCauchySolution_secondDeriv_memLp_top`,
  `newtonCauchySolution_isW2InfOn`: existence and $W^{2,\infty}((0, T); \mathbb{R}^N)$
  regularity of `newtonCauchySolution` for `m > 0`.
* `isNewtonCauchySolution_unique`, `existsUnique_newtonCauchySolution`: uniqueness and
  unique existence of solutions to `\eqref{newton0}` for `m > 0`.

## Source correspondence

* `main.tex` (`\eqref{newton0}`, lines 367–373, 400–406).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

private lemma memLp_top_integrableOn_Ioo {f : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f ∞ (volume.restrict (Ioi 0))) (T : ℝ) :
    IntegrableOn f (Ioo 0 T) volume := by
  have hsub : MemLp f ∞ (volume.restrict (Ioo 0 T)) :=
    hf.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hfin : Fact ((volume.restrict (Ioo (0 : ℝ) T)) univ < ⊤) :=
    ⟨by simp [Real.volume_Ioo]⟩
  exact hsub.integrable le_top

/-! ### Cauchy problem for Newton's second law (`\eqref{newton0}`) -/

section CauchyProblem

/-- Predicate expressing that `y : ℝ → EuclideanSpace ℝ (Fin N)` solves Newton's second law
Cauchy problem (`\eqref{newton0}`) on `ℝ⁺ = (0, ∞)`:
`y ∈ W^{2,1}_{loc}(ℝ⁺; ℝ^N)`, `m y'' = f` a.e. on `(0, ∞)`, `y(0) = u₀`, and `y'(0) = v₀`. -/
def IsNewtonCauchySolution (m : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (f y : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsW21Loc y ∧
    ((fun t ↦ m • w21SecondDeriv y t) =ᵐ[volume.restrict (Ioi 0)] f) ∧
    w21TraceZero y = u₀ ∧
    w21DerivTraceZero y = v₀

/-- Definitional characterization of `IsNewtonCauchySolution`. -/
@[simp, grind =]
theorem isNewtonCauchySolution_iff (m : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (f y : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsNewtonCauchySolution m u₀ v₀ f y ↔
      IsW21Loc y ∧
        ((fun t ↦ m • w21SecondDeriv y t) =ᵐ[volume.restrict (Ioi 0)] f) ∧
        w21TraceZero y = u₀ ∧
        w21DerivTraceZero y = v₀ :=
  Iff.rfl

/-- Sobolev regularity component of `IsNewtonCauchySolution`. -/
theorem IsNewtonCauchySolution.isW21Loc {m : ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N)}
    {f y : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsNewtonCauchySolution m u₀ v₀ f y) :
    IsW21Loc y :=
  h.1

/-- Differential equation component `m y'' = f` a.e. on `(0, ∞)` of
`IsNewtonCauchySolution`. -/
theorem IsNewtonCauchySolution.secondDeriv_ae_eq {m : ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N)}
    {f y : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsNewtonCauchySolution m u₀ v₀ f y) :
    (fun t ↦ m • w21SecondDeriv y t) =ᵐ[volume.restrict (Ioi 0)] f :=
  h.2.1

/-- Divided differential equation `y'' = m⁻¹ f` a.e. on `(0, ∞)` when `m > 0`. -/
theorem IsNewtonCauchySolution.secondDeriv_ae_eq_inv {m : ℝ} (hm : 0 < m)
    {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {f y : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsNewtonCauchySolution m u₀ v₀ f y) :
    w21SecondDeriv y =ᵐ[volume.restrict (Ioi 0)] fun t ↦ m⁻¹ • f t := by
  filter_upwards [h.secondDeriv_ae_eq] with t ht
  rw [← ht, inv_smul_smul₀ hm.ne']

/-- Initial position trace component `y(0) = u₀` of `IsNewtonCauchySolution`. -/
theorem IsNewtonCauchySolution.traceZero {m : ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N)}
    {f y : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsNewtonCauchySolution m u₀ v₀ f y) :
    w21TraceZero y = u₀ :=
  h.2.2.1

/-- Initial velocity trace component `y'(0) = v₀` of `IsNewtonCauchySolution`. -/
theorem IsNewtonCauchySolution.derivTraceZero {m : ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N)}
    {f y : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsNewtonCauchySolution m u₀ v₀ f y) :
    w21DerivTraceZero y = v₀ :=
  h.2.2.2

/-- Canonical `C¹([0, ∞); ℝ^N)` solution `ȳ` of Newton's second law Cauchy problem
(`\eqref{newton0}`): `ȳ(t) = u₀ + t v₀ + ∫₀^t (t - s) m⁻¹ f(s) ds`. -/
def newtonCauchySolution (m : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (f : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ → EuclideanSpace ℝ (Fin N) :=
  w21FromSecondDeriv u₀ v₀ (fun t ↦ m⁻¹ • f t)

/-- Definitional expansion of `newtonCauchySolution`. -/
theorem newtonCauchySolution_def (m : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (f : ℝ → EuclideanSpace ℝ (Fin N)) :
    newtonCauchySolution m u₀ v₀ f = w21FromSecondDeriv u₀ v₀ (fun t ↦ m⁻¹ • f t) := by
  rfl

/-- Initial value `ȳ(0) = u₀` of `newtonCauchySolution`. -/
@[simp]
theorem newtonCauchySolution_zero (m : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (f : ℝ → EuclideanSpace ℝ (Fin N)) :
    newtonCauchySolution m u₀ v₀ f 0 = u₀ :=
  w21FromSecondDeriv_zero u₀ v₀ (fun t ↦ m⁻¹ • f t)

/-- `newtonCauchySolution m u₀ v₀ f` solves the Cauchy problem (`\eqref{newton0}`) for
`m > 0`. -/
theorem isNewtonCauchySolution_newtonCauchySolution {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f ∞ (volume.restrict (Ioi 0))) :
    IsNewtonCauchySolution m u₀ v₀ f (newtonCauchySolution m u₀ v₀ f) := by
  have hloc : ∀ T : ℝ, 0 < T → IntegrableOn (fun s ↦ m⁻¹ • f s) (Ioo 0 T) volume := fun T _ ↦
    (memLp_top_integrableOn_Ioo hf T).smul m⁻¹
  have hd := hasW21LocDeriv_w21FromSecondDeriv u₀ v₀ hloc
  have hsec :
      (fun t ↦ m • w21SecondDeriv (newtonCauchySolution m u₀ v₀ f) t) =ᵐ[
        volume.restrict (Ioi 0)] f := by
    filter_upwards [w21SecondDeriv_ae_eq_w21FromSecondDeriv u₀ v₀ hloc] with t ht
    rw [newtonCauchySolution_def, ht, smul_inv_smul₀ hm.ne']
  exact (isNewtonCauchySolution_iff m u₀ v₀ f (newtonCauchySolution m u₀ v₀ f)).2
    ⟨hd.isW21Loc, hsec, w21TraceZero_w21FromSecondDeriv u₀ v₀ hloc,
      w21DerivTraceZero_w21FromSecondDeriv u₀ v₀ hloc⟩

/-- Taylor-integral representation of `w21Rep y` on `[0, ∞)` for any solution `y` of
`\eqref{newton0}` when `m > 0`. -/
theorem IsNewtonCauchySolution.w21Rep_eq_taylor {m : ℝ} (hm : 0 < m)
    {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {f y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : IsNewtonCauchySolution m u₀ v₀ f y) {t : ℝ} (ht : 0 ≤ t) :
    w21Rep y t = u₀ + t • v₀ + ∫ s in (0 : ℝ)..t, (t - s) • (m⁻¹ • f s) := by
  rw [w21Rep_eq_taylor_integral hy.isW21Loc ht, hy.traceZero, hy.derivTraceZero]
  congr 1
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  refine intervalIntegral.integral_congr_ae ?_
  have hsub := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioi_self (a := t) (b := 0)) (hy.secondDeriv_ae_eq_inv hm)
  rw [restrict_Ioo_eq_restrict_Ioc] at hsub
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsub] with s hs hmem
  rw [uIoc_of_le htpos.le] at hmem
  rw [hs hmem]

/-- Taylor-integral formula for `newtonCauchySolution` at `t ≥ 0` when `m > 0`. -/
theorem newtonCauchySolution_eq_taylor {m : ℝ} (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hf : MemLp f ∞ (volume.restrict (Ioi 0)))
    {t : ℝ} (ht : 0 ≤ t) :
    newtonCauchySolution m u₀ v₀ f t =
      u₀ + t • v₀ + ∫ s in (0 : ℝ)..t, (t - s) • (m⁻¹ • f s) := by
  have hloc : ∀ T : ℝ, 0 < T → IntegrableOn (fun s ↦ m⁻¹ • f s) (Ioo 0 T) volume := fun T _ ↦
    (memLp_top_integrableOn_Ioo hf T).smul m⁻¹
  have hsol := isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hf
  rw [newtonCauchySolution_def, ← w21Rep_eqOn_w21FromSecondDeriv u₀ v₀ hloc ht,
    ← newtonCauchySolution_def]
  exact hsol.w21Rep_eq_taylor hm ht

/-- `newtonCauchySolution` belongs to `L^∞(0, ∞)` in its second derivative when `m > 0`. -/
theorem newtonCauchySolution_secondDeriv_memLp_top {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f ∞ (volume.restrict (Ioi 0))) :
    MemLp (w21SecondDeriv (newtonCauchySolution m u₀ v₀ f)) ∞ (volume.restrict (Ioi 0)) := by
  have hsol := isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hf
  exact (hf.const_smul m⁻¹).ae_eq (hsol.secondDeriv_ae_eq_inv hm).symm

/-- For every `T > 0` and `m > 0`, `newtonCauchySolution m u₀ v₀ f` belongs to
`W^{2,∞}((0, T); ℝ^N)`. -/
theorem newtonCauchySolution_isW2InfOn {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f ∞ (volume.restrict (Ioi 0))) {T : ℝ} (hT : 0 < T) :
    MeasureTheory.IsW2InfOn (newtonCauchySolution m u₀ v₀ f) T := by
  have hsol := isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hf
  have hsec := newtonCauchySolution_secondDeriv_memLp_top hm u₀ v₀ hf
  exact hsol.isW21Loc.isW2InfOn_of_memLp_secondDeriv hT
    (hsec.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))

/-- Uniqueness of solutions to Newton's second law Cauchy problem (`\eqref{newton0}`) for
`m > 0`: any two solutions agree a.e. on `(0, ∞)` and coincide everywhere on `[0, ∞)` in their
canonical `C¹` representatives `w21Rep` and `w21FirstDerivRep`. -/
theorem isNewtonCauchySolution_unique {m : ℝ} (hm : 0 < m)
    {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {f y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₁ : IsNewtonCauchySolution m u₀ v₀ f y₁)
    (hy₂ : IsNewtonCauchySolution m u₀ v₀ f y₂) :
    (y₁ =ᵐ[volume.restrict (Ioi 0)] y₂) ∧
      (∀ t : ℝ, 0 ≤ t → w21Rep y₁ t = w21Rep y₂ t) ∧
      (∀ t : ℝ, 0 ≤ t → w21FirstDerivRep y₁ t = w21FirstDerivRep y₂ t) := by
  have hsec_eq : w21SecondDeriv y₁ =ᵐ[volume.restrict (Ioi 0)] w21SecondDeriv y₂ := by
    filter_upwards [hy₁.secondDeriv_ae_eq, hy₂.secondDeriv_ae_eq] with t ht₁ ht₂
    calc w21SecondDeriv y₁ t
        = m⁻¹ • (m • w21SecondDeriv y₁ t) := (inv_smul_smul₀ hm.ne' _).symm
      _ = m⁻¹ • (m • w21SecondDeriv y₂ t) := by rw [ht₁, ht₂]
      _ = w21SecondDeriv y₂ t := inv_smul_smul₀ hm.ne' _
  have hrep : ∀ t : ℝ, 0 ≤ t → w21Rep y₁ t = w21Rep y₂ t := fun t ht ↦
    (hy₁.w21Rep_eq_taylor hm ht).trans (hy₂.w21Rep_eq_taylor hm ht).symm
  have hdrep : ∀ t : ℝ, 0 ≤ t → w21FirstDerivRep y₁ t = w21FirstDerivRep y₂ t := by
    intro t ht
    have h1 := (absolutelyContinuousOnInterval_w21FirstDerivRep
      hy₁.isW21Loc ht).integral_eq_sub_of_ae_hasDerivAt
      (by
        rw [uIoc_of_le ht]
        exact ((ae_restrict_iff' measurableSet_Icc).1
          (ae_hasDerivAt_w21FirstDerivRep hy₁.isW21Loc ht)).mono
          fun _ hs hmem ↦ hs (Ioc_subset_Icc_self hmem))
    have h2 := (absolutelyContinuousOnInterval_w21FirstDerivRep
      hy₂.isW21Loc ht).integral_eq_sub_of_ae_hasDerivAt
      (by
        rw [uIoc_of_le ht]
        exact ((ae_restrict_iff' measurableSet_Icc).1
          (ae_hasDerivAt_w21FirstDerivRep hy₂.isW21Loc ht)).mono
          fun _ hs hmem ↦ hs (Ioc_subset_Icc_self hmem))
    rw [w21FirstDerivRep_zero, hy₁.derivTraceZero] at h1
    rw [w21FirstDerivRep_zero, hy₂.derivTraceZero] at h2
    have hint_eq : ∫ s in (0 : ℝ)..t, w21SecondDeriv y₁ s =
        ∫ s in (0 : ℝ)..t, w21SecondDeriv y₂ s := by
      rcases ht.eq_or_lt with rfl | htpos
      · simp
      refine intervalIntegral.integral_congr_ae ?_
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioi_self (a := t) (b := 0)) hsec_eq
      rw [restrict_Ioo_eq_restrict_Ioc] at hsub
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsub] with s hs hmem
      rw [uIoc_of_le htpos.le] at hmem
      exact hs hmem
    rw [hint_eq] at h1
    exact sub_left_inj.mp (h1.symm.trans h2)
  have hae : y₁ =ᵐ[volume.restrict (Ioi 0)] y₂ := by
    refine (ae_eq_w21Rep hy₁.isW21Loc).trans ?_
    refine EventuallyEq.trans ?_ (ae_eq_w21Rep hy₂.isW21Loc).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hrep t (mem_Ioi.mp ht).le
  exact ⟨hae, hrep, hdrep⟩

/-- Existence and uniqueness on `ℝ⁺` of the solution `ȳ` to Newton's second law Cauchy problem
(`\eqref{newton0}`) for `m > 0`. -/
theorem existsUnique_newtonCauchySolution {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f ∞ (volume.restrict (Ioi 0))) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
      IsNewtonCauchySolution m u₀ v₀ f y ∧
        ∀ z : ℝ → EuclideanSpace ℝ (Fin N),
          IsNewtonCauchySolution m u₀ v₀ f z → z =ᵐ[volume.restrict (Ioi 0)] y :=
  ⟨newtonCauchySolution m u₀ v₀ f,
    isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hf,
    fun _ hz ↦ (isNewtonCauchySolution_unique hm hz
      (isNewtonCauchySolution_newtonCauchySolution hm u₀ v₀ hf)).1⟩

end CauchyProblem

end Papers.arxiv_2304_15007
