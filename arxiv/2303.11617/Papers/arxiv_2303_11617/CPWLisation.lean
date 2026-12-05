module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.PL.Gluing
public import PaperLib.Topology.PL.Interval
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2303_11617.AsymptoticClass

import PaperLib.Topology.PL.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# CPWL Approximation Space (`arXiv:2303.11617`, Section 4.2)

Formalization of Definition 1 (`Z(ρ)`, `P(ρ)`, `z(ρ)`, `κ(ρ)`), extended tangents `T[ρ, x]`,
tangent intersection `c(x, y)`, two-tangent CPWL approximant `T[ρ, x, y]`, approximation space
`\mathcal{A}_n(\rho)`, best `L^p` approximant predicate `\pi_{n,p}[\rho]`, and concrete
memberships `\mathrm{ReLU} \in \mathcal{A}_2(\mathrm{ReLU}_\varepsilon)` and
`hardTanh \in \mathcal{A}_3(\tanh)`.

## Main declarations

- **Definition 1 & trichotomy**: `erealIoo`, `erealIcc`, `zeroSecondDerivSet`, `zeroFrontier`,
  `extZeroSet`, `IsCompatibleInterval`, `erealIoo_trichotomy`, `compatibleInterval_trichotomy`,
  `CompatiblePartition`, `compatiblePartition_reluSmoothSqrt`, `compatiblePartition_tanh`.
- **Tangents & two-tangent CPWL interpolant**: `extSlope`, `extIntercept`, `extTangent`,
  `tangentCross`, `safeTangentCross`, `twoTangentApprox`, `tangentCross_mem_erealIoo_of_pos`,
  `tangentCross_mem_erealIoo_of_neg`, `twoTangentApprox_lt_self_of_pos`,
  `self_lt_twoTangentApprox_of_neg`, `continuous_twoTangentApprox`,
  `isPiecewiseAffineOn_twoTangentApprox`.
- **Approximation space & examples**: `TangentNodes`, `cpwlFromNodes`, `cpwlApproxSpace`,
  `IsBestLpApprox`, `hardTanh`, `isPiecewiseAffineOn_cpwlFromNodes`, `lipschitzWith_cpwlFromNodes`,
  `relu_mem_cpwlApproxSpace_reluSmoothSqrt`, `hardTanh_mem_cpwlApproxSpace_tanh`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 32–54, 95–99 (Definition 1,
  `T[ρ, x]`, `c(x, y)`, `T[ρ, x, y]`, `\mathcal{A}_n(\rho)`, `\pi_{n, p}[\rho]`,
  `ReLU ∈ \mathcal{A}_2(\mathrm{ReLU}_\varepsilon)`, `hardTanh ∈ \mathcal{A}_3(\tanh)`).

## Formalization Notes

- Definition 1 (`4.cpwlisation.tex` lines 34–36) assumes `Z(\rho)` finite and `1 \le \kappa(\rho)`
  for all `\rho \in \mathcal{A}`; counterexamples are proved in `AsymptoticClass.lean`. Here
  `CompatiblePartition` explicitly models finite induced partitions and `TangentNodes` indexes
  extended node sequences `S : Fin n → EReal` with `S 0 = ⊥` and `S (last) = ⊤`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Extended Real Intervals & Definition 1 (`P(\rho)`, `Z(\rho)`) -/

section ExtendedIntervals

/-- Open real interval `(a, b) ∩ ℝ` associated with extended real endpoints `a, b : EReal`. -/
def erealIoo (a b : EReal) : Set ℝ := {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}

/-- Closed real interval `[a, b] ∩ ℝ` associated with extended real endpoints `a, b : EReal`. -/
def erealIcc (a b : EReal) : Set ℝ := {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b}

@[simp, grind =] lemma mem_erealIoo_iff {a b : EReal} {x : ℝ} :
    x ∈ erealIoo a b ↔ a < (x : EReal) ∧ (x : EReal) < b := Iff.rfl

@[simp, grind =] lemma mem_erealIcc_iff {a b : EReal} {x : ℝ} :
    x ∈ erealIcc a b ↔ a ≤ (x : EReal) ∧ (x : EReal) ≤ b := Iff.rfl

lemma erealIoo_subset_erealIcc (a b : EReal) : erealIoo a b ⊆ erealIcc a b :=
  fun _ h ↦ ⟨h.1.le, h.2.le⟩

lemma erealIoo_bot_top : erealIoo ⊥ ⊤ = Set.univ := by
  ext x; simp [EReal.bot_lt_coe, EReal.coe_lt_top]

lemma erealIcc_bot_top : erealIcc ⊥ ⊤ = Set.univ := by ext x; simp

lemma erealIoo_coe_coe (a b : ℝ) : erealIoo (a : EReal) (b : EReal) = Set.Ioo a b := by
  ext x; simp [EReal.coe_lt_coe_iff]

lemma erealIcc_coe_coe (a b : ℝ) : erealIcc (a : EReal) (b : EReal) = Set.Icc a b := by
  ext x; simp [EReal.coe_le_coe_iff]

lemma erealIoo_bot_coe (b : ℝ) : erealIoo ⊥ (b : EReal) = Set.Iio b := by
  ext x; simp [EReal.bot_lt_coe, EReal.coe_lt_coe_iff]

lemma erealIoo_coe_top (a : ℝ) : erealIoo (a : EReal) ⊤ = Set.Ioi a := by
  ext x; simp [EReal.coe_lt_top, EReal.coe_lt_coe_iff]

lemma isOpen_erealIoo (a b : EReal) : IsOpen (erealIoo a b) := by
  have h1 : IsOpen {x : ℝ | a < (x : EReal)} := by
    induction a using EReal.rec with
    | bot => simp [EReal.bot_lt_coe, isOpen_univ]
    | coe r =>
      have : {x : ℝ | (r : EReal) < (x : EReal)} = Set.Ioi r := by
        ext x; simp [EReal.coe_lt_coe_iff]
      rw [this]; exact isOpen_Ioi
    | top => simp
  have h2 : IsOpen {x : ℝ | (x : EReal) < b} := by
    induction b using EReal.rec with
    | bot => simp
    | coe s =>
      have : {x : ℝ | (x : EReal) < (s : EReal)} = Set.Iio s := by
        ext x; simp [EReal.coe_lt_coe_iff]
      rw [this]; exact isOpen_Iio
    | top => simp [EReal.coe_lt_top, isOpen_univ]
  exact h1.inter h2

lemma convex_erealIoo (a b : EReal) : Convex ℝ (erealIoo a b) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy u v hu hv huv
  have hlo : min x y ≤ u * x + v * y := by
    calc min x y = u * min x y + v * min x y := by rw [← add_mul, huv, one_mul]
      _ ≤ u * x + v * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le)
  have hhi : u * x + v * y ≤ max x y := by
    calc u * x + v * y ≤ u * max x y + v * max x y :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le)
      _ = max x y := by rw [← add_mul, huv, one_mul]
  have ha : a < ((u * x + v * y : ℝ) : EReal) := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy] at hlo
      exact lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr hlo)
    · rw [min_eq_right hyx] at hlo
      exact lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.mpr hlo)
  have hb : ((u * x + v * y : ℝ) : EReal) < b := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy] at hhi
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hhi) hy.2
    · rw [max_eq_left hyx] at hhi
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hhi) hx.2
  exact ⟨ha, hb⟩

lemma convex_erealIcc (a b : EReal) : Convex ℝ (erealIcc a b) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy u v hu hv huv
  have hlo : min x y ≤ u * x + v * y := by
    calc min x y = u * min x y + v * min x y := by rw [← add_mul, huv, one_mul]
      _ ≤ u * x + v * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le)
  have hhi : u * x + v * y ≤ max x y := by
    calc u * x + v * y ≤ u * max x y + v * max x y :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le)
      _ = max x y := by rw [← add_mul, huv, one_mul]
  have ha : a ≤ ((u * x + v * y : ℝ) : EReal) := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy] at hlo
      exact le_trans hx.1 (EReal.coe_le_coe_iff.mpr hlo)
    · rw [min_eq_right hyx] at hlo
      exact le_trans hy.1 (EReal.coe_le_coe_iff.mpr hlo)
  have hb : ((u * x + v * y : ℝ) : EReal) ≤ b := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy] at hhi
      exact le_trans (EReal.coe_le_coe_iff.mpr hhi) hy.2
    · rw [max_eq_left hyx] at hhi
      exact le_trans (EReal.coe_le_coe_iff.mpr hhi) hx.2
  exact ⟨ha, hb⟩

lemma isPreconnected_erealIoo (a b : EReal) : IsPreconnected (erealIoo a b) :=
  (convex_erealIoo a b).isPreconnected

lemma erealIoo_nonempty {a b : EReal} (hab : a < b) : (erealIoo a b).Nonempty := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact absurd hab (lt_irrefl _)
    | coe s => exact ⟨s - 1, ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩
    | top => exact ⟨0, ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩⟩
  | coe r =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at hab
      exact ⟨(r + s) / 2, ⟨EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩⟩
    | top => exact ⟨r + 1, ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩⟩
  | top => exact absurd hab (not_lt_of_ge le_top)

lemma erealIoo_mono {a₁ b₁ a₂ b₂ : EReal} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    erealIoo a₁ b₁ ⊆ erealIoo a₂ b₂ :=
  fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩

end ExtendedIntervals

section CompatiblePartition

/-- Set `{x : ℝ | ρ'' x = 0}` where the second derivative of `ρ` vanishes. -/
def zeroSecondDerivSet (ρ : ℝ → ℝ) : Set ℝ := {x : ℝ | deriv (deriv ρ) x = 0}

/-- Topological frontier `∂ Z_0(ρ)` separating zeros from nonzeros of `ρ''`. -/
def zeroFrontier (ρ : ℝ → ℝ) : Set ℝ := frontier (zeroSecondDerivSet ρ)

/-- Extended boundary set `Z(ρ) = ∂ Z_0(ρ) ∪ {-∞, +∞}` in `EReal`. -/
def extZeroSet (ρ : ℝ → ℝ) : Set EReal :=
  {z : EReal | z = ⊥ ∨ z = ⊤ ∨ ∃ x : ℝ, z = (x : EReal) ∧ x ∈ zeroFrontier ρ}

lemma bot_mem_extZeroSet (ρ : ℝ → ℝ) : (⊥ : EReal) ∈ extZeroSet ρ := Or.inl rfl
lemma top_mem_extZeroSet (ρ : ℝ → ℝ) : (⊤ : EReal) ∈ extZeroSet ρ := Or.inr (Or.inl rfl)
lemma coe_mem_extZeroSet_iff (ρ : ℝ → ℝ) (x : ℝ) :
    (x : EReal) ∈ extZeroSet ρ ↔ x ∈ zeroFrontier ρ := by
  simp [extZeroSet, EReal.coe_ne_bot, EReal.coe_ne_top]

/-- Open interval `(a, b)` in `EReal` is compatible for `ρ` (Definition 1): `a < b`,
`a, b ∈ Z(ρ)`, and `(a, b) ∩ ∂ Z_0(ρ) = ∅`. -/
def IsCompatibleInterval (ρ : ℝ → ℝ) (a b : EReal) : Prop :=
  a < b ∧ a ∈ extZeroSet ρ ∧ b ∈ extZeroSet ρ ∧ Disjoint (erealIoo a b) (zeroFrontier ρ)

lemma isCompatibleInterval_def (ρ : ℝ → ℝ) (a b : EReal) :
    IsCompatibleInterval ρ a b ↔
      a < b ∧ a ∈ extZeroSet ρ ∧ b ∈ extZeroSet ρ ∧ Disjoint (erealIoo a b) (zeroFrontier ρ) :=
  Iff.rfl

private lemma deriv_no_pos_to_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hne : ∀ x ∈ I, deriv f x ≠ 0)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hfa : 0 < deriv f a)
    (hfb : deriv f b < 0) : False := by
  obtain ⟨w, hwIcc, hwmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
    hf.continuous.continuousOn
  have hwa : w ≠ a := by
    intro hwa_eq
    have ht : Tendsto (slope f a) (𝓝[>] a) (𝓝 (deriv f a)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hf a).hasDerivAt).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    have hev : ∀ᶠ y in 𝓝[>] a, y ∈ Set.Icc a b ∧ f a < f y := by
      filter_upwards [ht.eventually (eventually_gt_nhds hfa),
        Ioc_mem_nhdsGT hab] with y hy hyIoc
      rw [slope_def_field] at hy
      have hsub : 0 < y - a := sub_pos.mpr hyIoc.1
      have hmul := mul_pos hy hsub
      rw [div_mul_cancel₀ _ hsub.ne'] at hmul
      exact ⟨Set.Ioc_subset_Icc_self hyIoc, by linarith⟩
    obtain ⟨y, hyIcc, hfy⟩ := hev.exists
    exact hfy.not_ge (hwa_eq ▸ hwmax hyIcc)
  have hwb : w ≠ b := by
    intro hwb_eq
    have ht : Tendsto (slope f b) (𝓝[<] b) (𝓝 (deriv f b)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hf b).hasDerivAt).mono_left
        (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt (Set.mem_Iio.mp hx))
    have hev : ∀ᶠ y in 𝓝[<] b, y ∈ Set.Icc a b ∧ f b < f y := by
      filter_upwards [ht.eventually (eventually_lt_nhds hfb),
        Ico_mem_nhdsLT hab] with y hy hyIco
      rw [slope_def_field] at hy
      have hsub : y - b < 0 := sub_neg.mpr hyIco.2
      have hmul := mul_pos_of_neg_of_neg hy hsub
      rw [div_mul_cancel₀ _ hsub.ne] at hmul
      exact ⟨Set.Ico_subset_Icc_self hyIco, by linarith⟩
    obtain ⟨y, hyIcc, hfy⟩ := hev.exists
    exact hfy.not_ge (hwb_eq ▸ hwmax hyIcc)
  have hwIoo : w ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hwIcc.1 hwa.symm, lt_of_le_of_ne hwIcc.2 hwb⟩
  have hwmax_loc : IsLocalMax f w := hwmax.isLocalMax (Icc_mem_nhds hwIoo.1 hwIoo.2)
  exact hne w ((convex_iff_ordConnected.mp hI_conv).out ha hb (Set.Ioo_subset_Icc_self hwIoo))
    hwmax_loc.deriv_eq_zero

private lemma deriv_neg_fun {f : ℝ → ℝ} (x : ℝ) : deriv (fun t ↦ -f t) x = -deriv f x :=
  deriv.neg

/-- Trichotomy on any open interval `(a, b)` disjoint from `frontier {x | ρ'' x = 0}`: either
`ρ'' ≡ 0` on `(a, b)`, `0 < ρ''` everywhere on `(a, b)`, or `ρ'' < 0` everywhere on `(a, b)`. -/
theorem erealIoo_trichotomy {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {a b : EReal} (hab : a < b) (hdisj : Disjoint (erealIoo a b) (zeroFrontier ρ)) :
    (∀ x ∈ erealIoo a b, deriv (deriv ρ) x = 0) ∨
    (∀ x ∈ erealIoo a b, 0 < deriv (deriv ρ) x) ∨
    (∀ x ∈ erealIoo a b, deriv (deriv ρ) x < 0) := by
  let I := erealIoo a b
  let S := zeroSecondDerivSet ρ
  have hsub : I ⊆ interior S ∪ (closure S)ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure S
    · left; by_contra hint
      exact (Set.disjoint_left.mp hdisj hx) ⟨hcl, hint⟩
    · exact Or.inr hcl
  rcases (isPreconnected_erealIoo a b).subset_or_subset isOpen_interior
      isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun x hx hnot ↦ hnot (subset_closure (interior_subset hx))) hsub
      with hzero | hnz
  · exact Or.inl fun x hx ↦ interior_subset (hzero hx)
  · right
    have hne : ∀ x ∈ I, deriv (deriv ρ) x ≠ 0 :=
      fun x hx h0 ↦ hnz hx (subset_closure h0)
    obtain ⟨x₀, hx₀⟩ := erealIoo_nonempty hab
    rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
    · right; intro x hx
      rcases lt_trichotomy x x₀ with hxx₀ | rfl | hx₀x
      · refine lt_of_le_of_ne (le_of_not_gt fun hpos ↦ ?_) (hne x hx)
        exact deriv_no_pos_to_neg hρ.diff_two (convex_erealIoo a b) hne hx hx₀ hxx₀ hpos hneg
      · exact hneg
      · refine lt_of_le_of_ne (le_of_not_gt fun hpos ↦ ?_) (hne x hx)
        have hneg' : 0 < deriv (-deriv ρ) x₀ := by
          rw [show deriv (-deriv ρ) x₀ = -deriv (deriv ρ) x₀ from deriv.neg]
          exact neg_pos.mpr hneg
        have hpos' : deriv (-deriv ρ) x < 0 := by
          rw [show deriv (-deriv ρ) x = -deriv (deriv ρ) x from deriv.neg]
          exact neg_neg_iff_pos.mpr hpos
        exact deriv_no_pos_to_neg hρ.diff_two.neg (convex_erealIoo a b)
          (fun t ht ↦ by
            rw [show deriv (-deriv ρ) t = -deriv (deriv ρ) t from deriv.neg]
            exact neg_ne_zero.mpr (hne t ht))
          hx₀ hx hx₀x hneg' hpos'
    · left; intro x hx
      rcases lt_trichotomy x x₀ with hxx₀ | rfl | hx₀x
      · refine lt_of_le_of_ne (le_of_not_gt fun hneg ↦ ?_) (hne x hx).symm
        have hneg' : 0 < deriv (-deriv ρ) x := by
          rw [show deriv (-deriv ρ) x = -deriv (deriv ρ) x from deriv.neg]
          exact neg_pos.mpr hneg
        have hpos' : deriv (-deriv ρ) x₀ < 0 := by
          rw [show deriv (-deriv ρ) x₀ = -deriv (deriv ρ) x₀ from deriv.neg]
          exact neg_neg_iff_pos.mpr hpos
        exact deriv_no_pos_to_neg hρ.diff_two.neg (convex_erealIoo a b)
          (fun t ht ↦ by
            rw [show deriv (-deriv ρ) t = -deriv (deriv ρ) t from deriv.neg]
            exact neg_ne_zero.mpr (hne t ht))
          hx hx₀ hxx₀ hneg' hpos'
      · exact hpos
      · refine lt_of_le_of_ne (le_of_not_gt fun hneg ↦ ?_) (hne x hx).symm
        exact deriv_no_pos_to_neg hρ.diff_two (convex_erealIoo a b) hne hx₀ hx hx₀x hpos hneg

/-- **Definition 1 Trichotomy**: on any compatible interval `I = (a, b)` for
`ρ ∈ \mathcal{A}^\alpha`, either `ρ'' ≡ 0` on `I`, `0 < ρ''` everywhere on `I`, or `ρ'' < 0`
everywhere on `I`. -/
theorem compatibleInterval_trichotomy {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {a b : EReal} (hI : IsCompatibleInterval ρ a b) :
    (∀ x ∈ erealIoo a b, deriv (deriv ρ) x = 0) ∨
    (∀ x ∈ erealIoo a b, 0 < deriv (deriv ρ) x) ∨
    (∀ x ∈ erealIoo a b, deriv (deriv ρ) x < 0) :=
  erealIoo_trichotomy hρ hI.1 hI.2.2.2

/-- Finite compatible partition `P(ρ)` induced by an activation `ρ` (Definition 1). -/
structure CompatiblePartition (ρ : ℝ → ℝ) where
  /-- Number of finite interior points in `Z(ρ)`. -/
  numInterior : ℕ
  /-- Strictly increasing sequence `ξ_0 < ... < ξ_{numInterior + 1}` enumerating `Z(ρ)`. -/
  nodes : Fin (numInterior + 2) → EReal
  /-- Strict monotonicity of `nodes`. -/
  strictMono_nodes : StrictMono nodes
  /-- First endpoint is `-∞`. -/
  nodes_zero : nodes 0 = ⊥
  /-- Last endpoint is `+∞`. -/
  nodes_last : nodes (Fin.last (numInterior + 1)) = ⊤
  /-- The nodes enumerate `Z(ρ)` exactly. -/
  range_nodes : Set.range nodes = extZeroSet ρ

namespace CompatiblePartition

/-- Total number `z(ρ) = |Z(ρ)| = numInterior + 2` of extended nodes. -/
def z {ρ : ℝ → ℝ} (P : CompatiblePartition ρ) : ℕ := P.numInterior + 2

/-- Number `P.numInterior + 1` of compatible intervals in `P(ρ)`. -/
def numIntervals {ρ : ℝ → ℝ} (P : CompatiblePartition ρ) : ℕ := P.numInterior + 1

/-- The `i`-th open compatible interval `(ξ_i, ξ_{i+1})` in `P(ρ)`. -/
def interval {ρ : ℝ → ℝ} (P : CompatiblePartition ρ) (i : Fin (P.numInterior + 1)) : Set ℝ :=
  erealIoo (P.nodes i.castSucc) (P.nodes i.succ)

/-- Each `P.interval i` satisfies `IsCompatibleInterval ρ`. -/
theorem isCompatibleInterval {ρ : ℝ → ℝ} (P : CompatiblePartition ρ)
    (i : Fin (P.numInterior + 1)) :
    IsCompatibleInterval ρ (P.nodes i.castSucc) (P.nodes i.succ) := by
  refine ⟨P.strictMono_nodes i.castSucc_lt_succ, ?_, ?_, ?_⟩
  · exact P.range_nodes ▸ ⟨i.castSucc, rfl⟩
  · exact P.range_nodes ▸ ⟨i.succ, rfl⟩
  · refine Set.disjoint_left.mpr fun x hx hxZ ↦ ?_
    have hmem : (x : EReal) ∈ extZeroSet ρ := (coe_mem_extZeroSet_iff ρ x).mpr hxZ
    rw [← P.range_nodes] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hlt1 : (i.castSucc : Fin (P.numInterior + 2)).1 < j.1 :=
      P.strictMono_nodes.lt_iff_lt.mp (hj ▸ hx.1)
    have hlt2 : j.1 < (i.succ : Fin (P.numInterior + 2)).1 :=
      P.strictMono_nodes.lt_iff_lt.mp (hj ▸ hx.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2
    omega

/-- Number `κ(ρ)` of compatible intervals in `P(ρ)` where `ρ` is not affine. -/
noncomputable def nonLinearCount {ρ : ℝ → ℝ} (P : CompatiblePartition ρ) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun i : Fin (P.numInterior + 1) ↦
    ¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0).card

lemma nonLinearCount_eq_numIntervals {ρ : ℝ → ℝ} (P : CompatiblePartition ρ)
    (h : ∀ i : Fin (P.numInterior + 1), ¬ ∀ x ∈ P.interval i, deriv (deriv ρ) x = 0) :
    P.nonLinearCount = P.numIntervals := by
  let _ := Classical.propDecidable
  dsimp only [nonLinearCount, numIntervals]
  rw [Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i⟩,
    Finset.card_fin]

theorem nonLinearCount_le {ρ : ℝ → ℝ} (P : CompatiblePartition ρ) :
    P.nonLinearCount ≤ P.numIntervals := by
  let _ := Classical.propDecidable
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)

theorem z_ge_two {ρ : ℝ → ℝ} (P : CompatiblePartition ρ) : 2 ≤ P.z := by
  dsimp [z]; omega

end CompatiblePartition

/-- Finite compatible partition of `reluSmoothSqrt ε` (`ε > 0`): `Z = {-∞, +∞}`, `z = 2`,
`κ = 1`. -/
noncomputable def compatiblePartition_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) :
    CompatiblePartition (reluSmoothSqrt ε) where
  numInterior := 0
  nodes := fun i ↦ if i = 0 then ⊥ else ⊤
  strictMono_nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [bot_lt_top]
  nodes_zero := rfl
  nodes_last := by simp
  range_nodes := by
    have hzero : zeroSecondDerivSet (reluSmoothSqrt ε) = ∅ := by
      ext x; simp [zeroSecondDerivSet, (secondDeriv_reluSmoothSqrt_pos hε x).ne']
    have hfront : zeroFrontier (reluSmoothSqrt ε) = ∅ := by simp [zeroFrontier, hzero]
    ext z
    simp only [Set.mem_range, extZeroSet, hfront, Set.mem_empty_iff_false, and_false,
      exists_false, or_false, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

theorem nonLinearCount_compatiblePartition_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) :
    (compatiblePartition_reluSmoothSqrt hε).nonLinearCount = 1 :=
  CompatiblePartition.nonLinearCount_eq_numIntervals _ fun i h ↦ by
    have hx : (0 : ℝ) ∈ (compatiblePartition_reluSmoothSqrt hε).interval i := by
      fin_cases i
      exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    exact (secondDeriv_reluSmoothSqrt_pos hε 0).ne' (h 0 hx)

/-- Finite compatible partition of `Real.tanh`: `Z = {-∞, 0, +∞}`, `z = 3`, `κ = 2`. -/
noncomputable def compatiblePartition_tanh : CompatiblePartition Real.tanh where
  numInterior := 1
  nodes := ![⊥, (0 : EReal), ⊤]
  strictMono_nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  nodes_zero := rfl
  nodes_last := rfl
  range_nodes := by
    have hzero : zeroSecondDerivSet Real.tanh = {0} := by
      ext x; exact secondDeriv_tanh_eq_zero_iff x
    have hfront : zeroFrontier Real.tanh = {0} := by
      rw [zeroFrontier, hzero, isClosed_singleton.frontier_eq, interior_singleton, sdiff_empty]
    ext z
    simp only [Set.mem_range, extZeroSet, hfront, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | ⟨x, rfl, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩

theorem nonLinearCount_compatiblePartition_tanh :
    compatiblePartition_tanh.nonLinearCount = 2 :=
  CompatiblePartition.nonLinearCount_eq_numIntervals _ fun i h ↦ by
    fin_cases i
    · have hx : (-1 : ℝ) ∈ compatiblePartition_tanh.interval 0 :=
        ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
      exact (secondDeriv_tanh_eq_zero_iff (-1)).not.mpr (by norm_num) (h (-1) hx)
    · have hx : (1 : ℝ) ∈ compatiblePartition_tanh.interval 1 :=
        ⟨EReal.coe_lt_coe_iff.mpr (by norm_num), EReal.coe_lt_top _⟩
      exact (secondDeriv_tanh_eq_zero_iff 1).not.mpr (by norm_num) (h 1 hx)

end CompatiblePartition

/-! ### Extended Tangents `T[ρ, x]`, Intersection `c(x, y)`, and `T[ρ, x, y]` -/

section ExtendedTangents

/-- Slope of the extended tangent line `T[ρ, x]` at `x : EReal`. -/
def extSlope (ρ : ℝ → ℝ) (x : EReal) : ℝ :=
  match x with
  | ⊥ => slantSlopeNeg ρ
  | ⊤ => slantSlopePos ρ
  | (r : ℝ) => deriv ρ r

@[simp] lemma extSlope_bot (ρ : ℝ → ℝ) : extSlope ρ ⊥ = slantSlopeNeg ρ := rfl
@[simp] lemma extSlope_top (ρ : ℝ → ℝ) : extSlope ρ ⊤ = slantSlopePos ρ := rfl
@[simp] lemma extSlope_coe (ρ : ℝ → ℝ) (r : ℝ) : extSlope ρ (r : EReal) = deriv ρ r := rfl

/-- Intercept of the extended tangent line `T[ρ, x]` at `x : EReal`. -/
def extIntercept (ρ : ℝ → ℝ) (x : EReal) : ℝ :=
  match x with
  | ⊥ => slantInterceptNeg ρ
  | ⊤ => slantInterceptPos ρ
  | (r : ℝ) => ρ r - deriv ρ r * r

@[simp] lemma extIntercept_bot (ρ : ℝ → ℝ) : extIntercept ρ ⊥ = slantInterceptNeg ρ := rfl
@[simp] lemma extIntercept_top (ρ : ℝ → ℝ) : extIntercept ρ ⊤ = slantInterceptPos ρ := rfl
@[simp] lemma extIntercept_coe (ρ : ℝ → ℝ) (r : ℝ) :
    extIntercept ρ (r : EReal) = ρ r - deriv ρ r * r := rfl

/-- Extended tangent `T[ρ, x]` at `x : EReal`, returning the classical tangent line for finite
`x ∈ ℝ` and the slant asymptote `ρ_{±∞}` at `x = ±∞`. -/
def extTangent (ρ : ℝ → ℝ) (x : EReal) (t : ℝ) : ℝ :=
  extSlope ρ x * t + extIntercept ρ x

lemma extTangent_def (ρ : ℝ → ℝ) (x : EReal) (t : ℝ) :
    extTangent ρ x t = extSlope ρ x * t + extIntercept ρ x := rfl

@[simp, grind =] lemma extTangent_bot (ρ : ℝ → ℝ) (t : ℝ) :
    extTangent ρ ⊥ t = slantAsymptoteNeg ρ t := rfl

@[simp, grind =] lemma extTangent_top (ρ : ℝ → ℝ) (t : ℝ) :
    extTangent ρ ⊤ t = slantAsymptotePos ρ t := rfl

@[simp, grind =] lemma extTangent_coe (ρ : ℝ → ℝ) (r t : ℝ) :
    extTangent ρ (r : EReal) t = ρ r + deriv ρ r * (t - r) := by
  simp only [extTangent, extSlope_coe, extIntercept_coe]; ring

lemma continuous_extTangent (ρ : ℝ → ℝ) (x : EReal) : Continuous (extTangent ρ x) := by
  rw [show extTangent ρ x = fun t ↦ extSlope ρ x * t + extIntercept ρ x from
    funext (extTangent_def ρ x)]
  fun_prop

lemma hasDerivAt_extTangent (ρ : ℝ → ℝ) (x : EReal) (t : ℝ) :
    HasDerivAt (extTangent ρ x) (extSlope ρ x) t := by
  rw [show extTangent ρ x = fun s ↦ extSlope ρ x * s + extIntercept ρ x from
    funext (extTangent_def ρ x)]
  convert ((hasDerivAt_id' t).const_mul (extSlope ρ x)).add_const (extIntercept ρ x) using 1
  ring

@[simp, grind =] lemma deriv_extTangent (ρ : ℝ → ℝ) (x : EReal) (t : ℝ) :
    deriv (extTangent ρ x) t = extSlope ρ x := (hasDerivAt_extTangent ρ x t).deriv

lemma extSlope_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x : EReal) :
    extSlope (fun t ↦ -ρ t) x = -extSlope ρ x := by
  cases x using EReal.rec with
  | bot =>
    simp only [extSlope_bot, slantSlopeNeg_def, show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from
      funext fun t ↦ (hρ.diff_one t).hasDerivAt.neg.deriv,
      show deriv (fun t ↦ -deriv ρ t) = fun t ↦ -deriv (deriv ρ) t from
      funext fun t ↦ (hρ.diff_two t).hasDerivAt.neg.deriv, integral_neg]
    ring
  | top =>
    simp only [extSlope_top, slantSlopePos_def, show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from
      funext fun t ↦ (hρ.diff_one t).hasDerivAt.neg.deriv,
      show deriv (fun t ↦ -deriv ρ t) = fun t ↦ -deriv (deriv ρ) t from
      funext fun t ↦ (hρ.diff_two t).hasDerivAt.neg.deriv, integral_neg]
    ring
  | coe r =>
    simp only [extSlope_coe, show deriv (fun t ↦ -ρ t) r = -deriv ρ r from deriv.neg]

lemma extIntercept_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x : EReal) :
    extIntercept (fun t ↦ -ρ t) x = -extIntercept ρ x := by
  cases x using EReal.rec with
  | bot =>
    simp only [extIntercept_bot, slantInterceptNeg_def, slantSlopeNeg_def,
      show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from
        funext fun t ↦ (hρ.diff_one t).hasDerivAt.neg.deriv,
      show deriv (fun t ↦ -deriv ρ t) = fun t ↦ -deriv (deriv ρ) t from
        funext fun t ↦ (hρ.diff_two t).hasDerivAt.neg.deriv, integral_neg,
      show (fun t ↦ -deriv ρ t - (-deriv ρ 0 - -∫ u in Set.Iic 0, deriv (deriv ρ) u)) =
        fun t ↦ -(deriv ρ t - (deriv ρ 0 - ∫ u in Set.Iic 0, deriv (deriv ρ) u)) by ext t; ring]
    ring
  | top =>
    simp only [extIntercept_top, slantInterceptPos_def, slantSlopePos_def,
      show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from
        funext fun t ↦ (hρ.diff_one t).hasDerivAt.neg.deriv,
      show deriv (fun t ↦ -deriv ρ t) = fun t ↦ -deriv (deriv ρ) t from
        funext fun t ↦ (hρ.diff_two t).hasDerivAt.neg.deriv, integral_neg,
      show (fun t ↦ -deriv ρ t - (-deriv ρ 0 + -∫ u in Set.Ioi 0, deriv (deriv ρ) u)) =
        fun t ↦ -(deriv ρ t - (deriv ρ 0 + ∫ u in Set.Ioi 0, deriv (deriv ρ) u)) by ext t; ring]
    ring
  | coe r =>
    simp only [extIntercept_coe, show deriv (fun t ↦ -ρ t) r = -deriv ρ r from deriv.neg]; ring

lemma extTangent_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x : EReal) (t : ℝ) :
    extTangent (fun u ↦ -ρ u) x t = -extTangent ρ x t := by
  simp only [extTangent_def, extSlope_neg hρ, extIntercept_neg hρ]; ring

/-- Intersection abscissa `c(x, y)` of the extended tangents `T[ρ, x]` and `T[ρ, y]`. -/
def tangentCross (ρ : ℝ → ℝ) (x y : EReal) : ℝ :=
  -(extIntercept ρ y - extIntercept ρ x) / (extSlope ρ y - extSlope ρ x)

lemma tangentCross_def (ρ : ℝ → ℝ) (x y : EReal) :
    tangentCross ρ x y = -(extIntercept ρ y - extIntercept ρ x) / (extSlope ρ y - extSlope ρ x) :=
  rfl

lemma tangentCross_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x y : EReal) :
    tangentCross (fun u ↦ -ρ u) x y = tangentCross ρ x y := by
  simp only [tangentCross_def, extIntercept_neg hρ, extSlope_neg hρ]
  by_cases h : extSlope ρ y - extSlope ρ x = 0
  · have h' : -extSlope ρ y - -extSlope ρ x = 0 := by linarith
    simp [h, h']
  · have h' : -extSlope ρ y - -extSlope ρ x ≠ 0 := fun h0 ↦ h (by linarith)
    field_simp; ring

/-- When `extSlope ρ x ≠ extSlope ρ y`, `T[ρ, x]` and `T[ρ, y]` intersect at
`tangentCross ρ x y`. -/
theorem extTangent_tangentCross_eq {ρ : ℝ → ℝ} {x y : EReal}
    (hne : extSlope ρ x ≠ extSlope ρ y) :
    extTangent ρ x (tangentCross ρ x y) = extTangent ρ y (tangentCross ρ x y) := by
  have hsub : extSlope ρ y - extSlope ρ x ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [extTangent_def, tangentCross_def]
  field_simp [hsub]; ring

/-- Two-tangent CPWL approximant `T[ρ, x, y]`: equals `T[ρ, x]` on `(-∞, c(x, y)]` and
`T[ρ, y]` on `(c(x, y), +∞)`. -/
def twoTangentApprox (ρ : ℝ → ℝ) (x y : EReal) (t : ℝ) : ℝ :=
  if t ≤ tangentCross ρ x y then extTangent ρ x t else extTangent ρ y t

lemma twoTangentApprox_def (ρ : ℝ → ℝ) (x y : EReal) (t : ℝ) :
    twoTangentApprox ρ x y t =
      if t ≤ tangentCross ρ x y then extTangent ρ x t else extTangent ρ y t := rfl

lemma twoTangentApprox_of_le {ρ : ℝ → ℝ} {x y : EReal} {t : ℝ} (ht : t ≤ tangentCross ρ x y) :
    twoTangentApprox ρ x y t = extTangent ρ x t := by simp [twoTangentApprox, ht]

lemma twoTangentApprox_of_gt {ρ : ℝ → ℝ} {x y : EReal} {t : ℝ} (ht : tangentCross ρ x y < t) :
    twoTangentApprox ρ x y t = extTangent ρ y t := by
  simp [twoTangentApprox, not_le.mpr ht]

lemma twoTangentApprox_of_ge {ρ : ℝ → ℝ} {x y : EReal} (hne : extSlope ρ x ≠ extSlope ρ y)
    {t : ℝ} (ht : tangentCross ρ x y ≤ t) :
    twoTangentApprox ρ x y t = extTangent ρ y t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [twoTangentApprox_of_le le_rfl, extTangent_tangentCross_eq hne]
  · exact twoTangentApprox_of_gt hlt

theorem continuous_twoTangentApprox {ρ : ℝ → ℝ} {x y : EReal}
    (hne : extSlope ρ x ≠ extSlope ρ y) : Continuous (twoTangentApprox ρ x y) := by
  change Continuous fun t : ℝ ↦
    if t ≤ tangentCross ρ x y then extTangent ρ x t else extTangent ρ y t
  exact continuous_if_le continuous_id continuous_const
    (continuous_extTangent ρ x).continuousOn (continuous_extTangent ρ y).continuousOn
    fun t ht ↦ ht ▸ extTangent_tangentCross_eq hne

theorem isPiecewiseAffineOn_twoTangentApprox {ρ : ℝ → ℝ} {x y : EReal}
    (hne : extSlope ρ x ≠ extSlope ρ y) :
    TauCeti.IsPiecewiseAffineOn (twoTangentApprox ρ x y) Set.univ := by
  rw [show twoTangentApprox ρ x y = (Set.Iic (tangentCross ρ x y)).piecewise
    (extTangent ρ x) (extTangent ρ y) from funext fun _ ↦ rfl]
  refine TauCeti.IsPiecewiseAffineOn.piecewise_of_isConvexPolyhedron
    (V := Set.univ) (P := Set.Iic (tangentCross ρ x y)) (Q := Set.Ici (tangentCross ρ x y)) ?_ ?_
    (TauCeti.isConvexPolyhedron_Iic _) (TauCeti.isConvexPolyhedron_Ici _) ?_ ?_
  · rw [show extTangent ρ x =
      ⇑((extSlope ρ x • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ ℝ (extIntercept ρ x)) from funext fun _ ↦ rfl]
    exact TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _
  · rw [show extTangent ρ y =
      ⇑((extSlope ρ y • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ ℝ (extIntercept ρ y)) from funext fun _ ↦ rfl]
    exact TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _
  · intro t ht
    have hteq : t = tangentCross ρ x y := le_antisymm ht.2.1 ht.2.2
    subst hteq; exact extTangent_tangentCross_eq hne
  · intro t _; exact le_total t (tangentCross ρ x y)

private lemma strictMonoOn_deriv_of_pos {ρ : ℝ → ℝ}
    (hρ₂ : Differentiable ℝ (deriv ρ)) {a b : EReal}
    (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t) :
    StrictMonoOn (deriv ρ) (erealIcc a b) := by
  intro u hu v hv huv
  have hsub : Set.Ioo u v ⊆ erealIoo a b := fun t ht ↦
    ⟨lt_of_le_of_lt hu.1 (by exact_mod_cast ht.1), lt_of_lt_of_le (by exact_mod_cast ht.2) hv.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv ρ) (deriv (deriv ρ)) huv
    hρ₂.continuous.continuousOn (fun t _ ↦ (hρ₂ t).hasDerivAt)
  have hcpos := hpos c (hsub hc)
  have hden : 0 < v - u := sub_pos.mpr huv
  have hdiff : 0 < deriv ρ v - deriv ρ u := by
    have := mul_pos hcpos hden
    rwa [hslope, div_mul_cancel₀ _ hden.ne'] at this
  linarith

private lemma deriv_neg' {f : ℝ → ℝ} (x : ℝ) : deriv (fun t ↦ -f t) x = -deriv f x := by
  exact deriv.neg

private lemma deriv_comp_neg' {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  simpa [Function.comp_def] using ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv

private lemma secondDeriv_comp_neg' {ρ : ℝ → ℝ}
    (h₁ : Differentiable ℝ ρ) (h₂ : Differentiable ℝ (deriv ρ)) (x : ℝ) :
    deriv (deriv (fun t ↦ ρ (-t))) x = deriv (deriv ρ) (-x) := by
  rw [show deriv (fun t ↦ ρ (-t)) = fun t ↦ -deriv ρ (-t) from funext (deriv_comp_neg' h₁)]
  simpa [Function.comp_def] using ((h₂ (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg.deriv

private lemma slantSlopeNeg_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    slantSlopeNeg (fun t ↦ ρ (-t)) = -slantSlopePos ρ := by
  have h := slantSlopePos_comp_neg hρ.comp_neg
  have heq : (fun t ↦ ρ (- -t)) = ρ := funext fun t ↦ by rw [neg_neg]
  rw [heq] at h; linarith

private lemma slantInterceptNeg_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    slantInterceptNeg (fun t ↦ ρ (-t)) = slantInterceptPos ρ := by
  have h := slantInterceptPos_comp_neg hρ.comp_neg
  have heq : (fun t ↦ ρ (- -t)) = ρ := funext fun t ↦ by rw [neg_neg]
  rw [heq] at h; exact h.symm

lemma extSlope_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x : EReal) :
    extSlope (fun t ↦ ρ (-t)) (-x) = -extSlope ρ x := by
  induction x using EReal.rec with
  | bot => exact slantSlopePos_comp_neg hρ
  | top => exact slantSlopeNeg_comp_neg hρ
  | coe r =>
    rw [← EReal.coe_neg, extSlope_coe, deriv_comp_neg' hρ.diff_one, neg_neg, extSlope_coe]

lemma extIntercept_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x : EReal) :
    extIntercept (fun t ↦ ρ (-t)) (-x) = extIntercept ρ x := by
  induction x using EReal.rec with
  | bot => exact slantInterceptPos_comp_neg hρ
  | top => exact slantInterceptNeg_comp_neg hρ
  | coe r =>
    rw [← EReal.coe_neg, extIntercept_coe, neg_neg, deriv_comp_neg' hρ.diff_one, neg_neg,
      extIntercept_coe]
    ring

lemma extTangent_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) (x : EReal) (t : ℝ) :
    extTangent (fun s ↦ ρ (-s)) (-x) (-t) = extTangent ρ x t := by
  simp only [extTangent_def, extSlope_comp_neg hρ, extIntercept_comp_neg hρ]; ring

private lemma mem_erealIoo_neg_iff {a b : EReal} {t : ℝ} :
    -t ∈ erealIoo (-b) (-a) ↔ t ∈ erealIoo a b := by
  simp only [mem_erealIoo_iff, EReal.coe_neg, EReal.neg_lt_neg_iff, and_comm]

private lemma mem_erealIcc_neg_iff {a b : EReal} {t : ℝ} :
    -t ∈ erealIcc (-b) (-a) ↔ t ∈ erealIcc a b := by
  simp only [mem_erealIcc_iff, EReal.coe_neg, EReal.neg_le_neg_iff, and_comm]

private lemma InAsymptoticClass.neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ) :
    InAsymptoticClass α (fun t ↦ -ρ t) where
  diff_one := hρ.diff_one.neg
  diff_two := by
    rw [show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from funext deriv_neg']
    exact hρ.diff_two.neg
  bdd_secondDeriv := by
    obtain ⟨M, _, hM⟩ := hρ.exists_bound_secondDeriv; refine ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    rw [show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from funext deriv_neg', deriv_neg',
      abs_neg]
    exact hM x
  bdd_weighted_secondDeriv := by
    obtain ⟨C, _, hC⟩ := hρ.exists_bound_weighted_secondDeriv
    refine ⟨C, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    rw [show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from funext deriv_neg', deriv_neg',
      abs_neg]
    exact hC x
  analytic_at_zeros x hx := by
    rw [show deriv (fun t ↦ -ρ t) = fun t ↦ -deriv ρ t from funext deriv_neg', deriv_neg',
      neg_eq_zero] at hx
    exact (hρ.analytic_at_zeros x hx).neg

private lemma extTangent_lt_of_pos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {a b : EReal} (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t)
    {x : EReal} (hx : a ≤ x) {u : ℝ} (hu : u ∈ erealIcc a b) (hxu : x < (u : EReal)) :
    extSlope ρ x < deriv ρ u ∧ extTangent ρ x u < ρ u := by
  have hm := strictMonoOn_deriv_of_pos hρ.diff_two hpos
  induction x using EReal.rec with
  | bot =>
    have ha_bot : a = ⊥ := le_bot_iff.mp hx
    subst ha_bot
    have hu_sub : ∀ s : ℝ, s ≤ u → s ∈ erealIcc ⊥ b := fun s hsu ↦
      ⟨bot_le, le_trans (EReal.coe_le_coe_iff.mpr hsu) hu.2⟩
    have hsl_lt : ∀ s : ℝ, s ≤ u → slantSlopeNeg ρ < deriv ρ s := by
      intro s hsu
      have h1 : slantSlopeNeg ρ ≤ deriv ρ (s - 1) := le_of_tendsto
        (tendsto_deriv_atBot_slantSlopeNeg hα hρ)
        (by filter_upwards [eventually_le_atBot (s - 1)] with t ht
            rcases eq_or_lt_of_le ht with rfl | hlt
            · rfl
            · exact (hm (hu_sub t (by linarith)) (hu_sub (s - 1) (by linarith)) hlt).le)
      exact lt_of_le_of_lt h1 (hm (hu_sub (s - 1) (by linarith)) (hu_sub s hsu) (by linarith))
    refine ⟨hsl_lt u le_rfl, ?_⟩
    let g : ℝ → ℝ := fun t ↦ ρ t - extTangent ρ ⊥ t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv ρ t - slantSlopeNeg ρ) t := fun t ↦
      (hρ.diff_one t).hasDerivAt.sub (hasDerivAt_extTangent ρ ⊥ t)
    have hg_mono : ∀ s t : ℝ, s < t → t ≤ u → g s < g t := by
      intro s t hst htu
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun z ↦ deriv ρ z - slantSlopeNeg ρ)
        hst (hρ.continuous.sub (continuous_extTangent ρ ⊥)).continuousOn (fun z _ ↦ hg_deriv z)
      have hcpos : 0 < deriv ρ c - slantSlopeNeg ρ := sub_pos.mpr (hsl_lt c (hc.2.le.trans htu))
      have hden : 0 < t - s := sub_pos.mpr hst
      nlinarith [mul_pos hcpos hden,
        show g t - g s = (deriv ρ c - slantSlopeNeg ρ) * (t - s) by
          rw [hslope, div_mul_cancel₀ _ hden.ne']]
    have hg_lim : Tendsto g atBot (𝓝 0) := tendsto_sub_slantAsymptoteNeg hα hρ
    have hg_nonneg : 0 ≤ g (u - 1) := le_of_tendsto hg_lim (by
      filter_upwards [eventually_le_atBot (u - 1)] with s hs
      rcases eq_or_lt_of_le hs with rfl | hlt
      · rfl
      · exact (hg_mono s (u - 1) hlt (by linarith)).le)
    have hgu : 0 < g u := lt_of_le_of_lt hg_nonneg (hg_mono (u - 1) u (by linarith) le_rfl)
    change 0 < ρ u - extTangent ρ ⊥ u at hgu
    linarith
  | top => exact absurd hxu (not_lt_of_ge le_top)
  | coe r =>
    rw [EReal.coe_lt_coe_iff] at hxu
    have hr_mem : r ∈ erealIcc a b := ⟨hx, le_trans (EReal.coe_le_coe_iff.mpr hxu.le) hu.2⟩
    refine ⟨hm hr_mem hu hxu, ?_⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ρ (deriv ρ) hxu
      hρ.continuous.continuousOn (fun t _ ↦ (hρ.diff_one t).hasDerivAt)
    have hcmem : c ∈ erealIcc a b :=
      ⟨le_trans hx (EReal.coe_le_coe_iff.mpr hc.1.le),
       le_trans (EReal.coe_le_coe_iff.mpr hc.2.le) hu.2⟩
    have hcd : deriv ρ r < deriv ρ c := hm hr_mem hcmem hc.1
    have hden : 0 < u - r := sub_pos.mpr hxu
    have heq : ρ u - ρ r = deriv ρ c * (u - r) := by rw [hslope, div_mul_cancel₀ _ hden.ne']
    rw [extTangent_coe]; nlinarith

private lemma extTangent_lt_of_pos_right {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t)
    {y : EReal} (hy : y ≤ b) {u : ℝ} (hu : u ∈ erealIcc a b) (huy : (u : EReal) < y) :
    deriv ρ u < extSlope ρ y ∧ extTangent ρ y u < ρ u := by
  have hpos' : ∀ t ∈ erealIoo (-b) (-a), 0 < deriv (deriv fun s ↦ ρ (-s)) t := fun t ht ↦ by
    rw [secondDeriv_comp_neg' hρ.diff_one hρ.diff_two t]
    exact hpos (-t) (mem_erealIoo_neg_iff.mp (by simpa using ht))
  obtain ⟨hsl, htan⟩ := extTangent_lt_of_pos hα hρ.comp_neg hpos' (EReal.neg_le_neg_iff.mpr hy)
    (mem_erealIcc_neg_iff.mpr hu) (EReal.neg_lt_neg_iff.mpr huy)
  rw [extSlope_comp_neg hρ, deriv_comp_neg' hρ.diff_one (-u), neg_neg] at hsl
  rw [extTangent_comp_neg hρ, neg_neg] at htan
  exact ⟨by linarith, htan⟩

private lemma extTangent_gt_of_neg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hneg : ∀ t ∈ erealIoo a b, deriv (deriv ρ) t < 0)
    {x : EReal} (hx : a ≤ x) {u : ℝ} (hu : u ∈ erealIcc a b) (hxu : x < (u : EReal)) :
    deriv ρ u < extSlope ρ x ∧ ρ u < extTangent ρ x u := by
  have hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv fun s ↦ -ρ s) t := fun t ht ↦ by
    rw [show deriv (fun s ↦ -ρ s) = fun s ↦ -deriv ρ s from funext deriv_neg', deriv_neg']
    exact neg_pos.mpr (hneg t ht)
  obtain ⟨hsl, htan⟩ := extTangent_lt_of_pos hα hρ.neg hpos hx hu hxu
  rw [extSlope_neg hρ, deriv_neg'] at hsl
  rw [extTangent_neg hρ] at htan
  exact ⟨by linarith, by linarith⟩

private lemma extTangent_gt_of_neg_right {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hneg : ∀ t ∈ erealIoo a b, deriv (deriv ρ) t < 0)
    {y : EReal} (hy : y ≤ b) {u : ℝ} (hu : u ∈ erealIcc a b) (huy : (u : EReal) < y) :
    extSlope ρ y < deriv ρ u ∧ ρ u < extTangent ρ y u := by
  have hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv fun s ↦ -ρ s) t := fun t ht ↦ by
    rw [show deriv (fun s ↦ -ρ s) = fun s ↦ -deriv ρ s from funext deriv_neg', deriv_neg']
    exact neg_pos.mpr (hneg t ht)
  obtain ⟨hsl, htan⟩ := extTangent_lt_of_pos_right hα hρ.neg hpos hy hu huy
  rw [extSlope_neg hρ, deriv_neg'] at hsl
  rw [extTangent_neg hρ] at htan
  exact ⟨by linarith, by linarith⟩

theorem extSlope_lt_extSlope_of_pos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {a b : EReal} (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t)
    {x y : EReal} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    extSlope ρ x < extSlope ρ y := by
  obtain ⟨m, hxm, hmy⟩ := erealIoo_nonempty hxy
  have hm : m ∈ erealIcc a b := ⟨hx.trans hxm.le, hmy.le.trans hy⟩
  exact lt_trans (extTangent_lt_of_pos hα hρ hpos hx hm hxm).1
    (extTangent_lt_of_pos_right hα hρ hpos hy hm hmy).1

theorem extSlope_gt_extSlope_of_neg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {a b : EReal} (hneg : ∀ t ∈ erealIoo a b, deriv (deriv ρ) t < 0)
    {x y : EReal} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    extSlope ρ y < extSlope ρ x := by
  obtain ⟨m, hxm, hmy⟩ := erealIoo_nonempty hxy
  have hm : m ∈ erealIcc a b := ⟨hx.trans hxm.le, hmy.le.trans hy⟩
  exact lt_trans (extTangent_gt_of_neg_right hα hρ hneg hy hm hmy).1
    (extTangent_gt_of_neg hα hρ hneg hx hm hxm).1

private lemma tangentCross_mem_erealIoo_of_pos_aux {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t)
    {x y : EReal} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    tangentCross ρ x y ∈ erealIoo x y := by
  have hsl : extSlope ρ x < extSlope ρ y := extSlope_lt_extSlope_of_pos hα hρ hpos hx hxy hy
  have hdiff : 0 < extSlope ρ y - extSlope ρ x := sub_pos.mpr hsl
  have hc_eq : extTangent ρ y (tangentCross ρ x y) - extTangent ρ x (tangentCross ρ x y) = 0 := by
    rw [extTangent_tangentCross_eq hsl.ne, sub_self]
  constructor
  · cases x using EReal.rec with
    | bot => exact EReal.bot_lt_coe _
    | top => exact absurd hxy (not_lt_of_ge le_top)
    | coe r =>
      rw [EReal.coe_lt_coe_iff]
      have hrmem : r ∈ erealIcc a b := ⟨hx, hxy.le.trans hy⟩
      have hlt : extTangent ρ y r < ρ r :=
        (extTangent_lt_of_pos_right hα hρ hpos hy hrmem hxy).2
      have hxr : extTangent ρ (r : EReal) r = ρ r := by simp
      have hlin : (extSlope ρ y - extSlope ρ (r : EReal)) * (tangentCross ρ (r : EReal) y - r) =
          (extTangent ρ y (tangentCross ρ (r : EReal) y) -
            extTangent ρ (r : EReal) (tangentCross ρ (r : EReal) y)) -
          (extTangent ρ y r - extTangent ρ (r : EReal) r) := by
        simp only [extTangent_def]; ring
      nlinarith [hlin]
  · cases y using EReal.rec with
    | bot => exact absurd hxy (not_lt_of_ge bot_le)
    | top => exact EReal.coe_lt_top _
    | coe s =>
      rw [EReal.coe_lt_coe_iff]
      have hsmem : s ∈ erealIcc a b := ⟨hx.trans hxy.le, hy⟩
      have hlt : extTangent ρ x s < ρ s :=
        (extTangent_lt_of_pos hα hρ hpos hx hsmem hxy).2
      have hys : extTangent ρ (s : EReal) s = ρ s := by simp
      have hlin : (extSlope ρ (s : EReal) - extSlope ρ x) * (s - tangentCross ρ x (s : EReal)) =
          (extTangent ρ (s : EReal) s - extTangent ρ x s) -
          (extTangent ρ (s : EReal) (tangentCross ρ x (s : EReal)) -
            extTangent ρ x (tangentCross ρ x (s : EReal))) := by
        simp only [extTangent_def]; ring
      nlinarith [hlin]

/-- On a strictly convex compatible interval, `c(x, y) ∈ (x, y)`. -/
theorem tangentCross_mem_erealIoo_of_pos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t)
    {x y : EReal} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    tangentCross ρ x y ∈ erealIoo x y :=
  tangentCross_mem_erealIoo_of_pos_aux hα hρ hpos hx hxy hy

/-- On a strictly concave compatible interval, `c(x, y) ∈ (x, y)`. -/
theorem tangentCross_mem_erealIoo_of_neg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hneg : ∀ t ∈ erealIoo a b, deriv (deriv ρ) t < 0)
    {x y : EReal} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    tangentCross ρ x y ∈ erealIoo x y := by
  have hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv fun s ↦ -ρ s) t := fun t ht ↦ by
    rw [show deriv (fun s ↦ -ρ s) = fun s ↦ -deriv ρ s from funext deriv_neg', deriv_neg']
    exact neg_pos.mpr (hneg t ht)
  rw [← tangentCross_neg hρ]
  exact tangentCross_mem_erealIoo_of_pos hα hρ.neg hpos hx hxy hy

/-- On a strictly convex interval `(a, b)`, `T[ρ, x, y] < ρ` everywhere on `(x, y)`. -/
theorem twoTangentApprox_lt_self_of_pos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t)
    {x y : EReal} (hx : a ≤ x) (hy : y ≤ b) {t : ℝ} (ht : t ∈ erealIoo x y) :
    twoTangentApprox ρ x y t < ρ t := by
  have ht_ab : t ∈ erealIcc a b := ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  by_cases htc : t ≤ tangentCross ρ x y
  · rw [twoTangentApprox_of_le htc]
    exact (extTangent_lt_of_pos hα hρ hpos hx ht_ab ht.1).2
  · rw [twoTangentApprox_of_gt (not_le.mp htc)]
    exact (extTangent_lt_of_pos_right hα hρ hpos hy ht_ab ht.2).2

/-- On a strictly convex interval `(a, b)`, `T[ρ, x, y] ≤ ρ` everywhere on `[x, y]`. -/
theorem twoTangentApprox_le_self_of_pos {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hpos : ∀ t ∈ erealIoo a b, 0 < deriv (deriv ρ) t)
    {x y : EReal} (hx : a ≤ x) (hy : y ≤ b) {t : ℝ} (ht : t ∈ erealIcc x y) :
    twoTangentApprox ρ x y t ≤ ρ t := by
  have ht_ab : t ∈ erealIcc a b := ⟨hx.trans ht.1, ht.2.trans hy⟩
  by_cases htc : t ≤ tangentCross ρ x y
  · rw [twoTangentApprox_of_le htc]
    rcases eq_or_lt_of_le ht.1 with hxt | hxt
    · cases x using EReal.rec with
      | bot => simp at hxt
      | top => simp at hxt
      | coe r => obtain rfl : r = t := EReal.coe_injective hxt; simp [extTangent_coe]
    · exact (extTangent_lt_of_pos hα hρ hpos hx ht_ab hxt).2.le
  · rw [twoTangentApprox_of_gt (not_le.mp htc)]
    rcases eq_or_lt_of_le ht.2 with hty | hty
    · cases y using EReal.rec with
      | bot => simp at hty
      | top => simp at hty
      | coe s => obtain rfl : t = s := EReal.coe_injective hty; simp [extTangent_coe]
    · exact (extTangent_lt_of_pos_right hα hρ hpos hy ht_ab hty).2.le

/-- On a strictly concave interval `(a, b)`, `ρ < T[ρ, x, y]` everywhere on `(x, y)`. -/
theorem self_lt_twoTangentApprox_of_neg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hneg : ∀ t ∈ erealIoo a b, deriv (deriv ρ) t < 0)
    {x y : EReal} (hx : a ≤ x) (hy : y ≤ b) {t : ℝ} (ht : t ∈ erealIoo x y) :
    ρ t < twoTangentApprox ρ x y t := by
  have ht_ab : t ∈ erealIcc a b := ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  by_cases htc : t ≤ tangentCross ρ x y
  · rw [twoTangentApprox_of_le htc]
    exact (extTangent_gt_of_neg hα hρ hneg hx ht_ab ht.1).2
  · rw [twoTangentApprox_of_gt (not_le.mp htc)]
    exact (extTangent_gt_of_neg_right hα hρ hneg hy ht_ab ht.2).2

/-- On a strictly concave interval `(a, b)`, `ρ ≤ T[ρ, x, y]` everywhere on `[x, y]`. -/
theorem self_le_twoTangentApprox_of_neg {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal}
    (hneg : ∀ t ∈ erealIoo a b, deriv (deriv ρ) t < 0)
    {x y : EReal} (hx : a ≤ x) (hy : y ≤ b) {t : ℝ} (ht : t ∈ erealIcc x y) :
    ρ t ≤ twoTangentApprox ρ x y t := by
  have ht_ab : t ∈ erealIcc a b := ⟨hx.trans ht.1, ht.2.trans hy⟩
  by_cases htc : t ≤ tangentCross ρ x y
  · rw [twoTangentApprox_of_le htc]
    rcases eq_or_lt_of_le ht.1 with hxt | hxt
    · cases x using EReal.rec with
      | bot => simp at hxt
      | top => simp at hxt
      | coe r => obtain rfl : r = t := EReal.coe_injective hxt; simp [extTangent_coe]
    · exact (extTangent_gt_of_neg hα hρ hneg hx ht_ab hxt).2.le
  · rw [twoTangentApprox_of_gt (not_le.mp htc)]
    rcases eq_or_lt_of_le ht.2 with hty | hty
    · cases y using EReal.rec with
      | bot => simp at hty
      | top => simp at hty
      | coe s => obtain rfl : t = s := EReal.coe_injective hty; simp [extTangent_coe]
    · exact (extTangent_gt_of_neg_right hα hρ hneg hy ht_ab hty).2.le

/-- Derivative of `twoTangentApprox ρ x y` strictly to the left of `tangentCross ρ x y`. -/
theorem hasDerivAt_twoTangentApprox_of_lt {ρ : ℝ → ℝ} {x y : EReal} {t : ℝ}
    (ht : t < tangentCross ρ x y) :
    HasDerivAt (twoTangentApprox ρ x y) (extSlope ρ x) t := by
  refine (hasDerivAt_extTangent ρ x t).congr_of_eventuallyEq ?_
  filter_upwards [eventually_of_mem (Iio_mem_nhds ht) fun _ h ↦ le_of_lt h] with s hs
  exact twoTangentApprox_of_le hs

/-- Derivative of `twoTangentApprox ρ x y` strictly to the right of `tangentCross ρ x y`. -/
theorem hasDerivAt_twoTangentApprox_of_gt {ρ : ℝ → ℝ} {x y : EReal} {t : ℝ}
    (ht : tangentCross ρ x y < t) :
    HasDerivAt (twoTangentApprox ρ x y) (extSlope ρ y) t := by
  refine (hasDerivAt_extTangent ρ y t).congr_of_eventuallyEq ?_
  filter_upwards [eventually_of_mem (Ioi_mem_nhds ht) fun _ h ↦ h] with s hs
  exact twoTangentApprox_of_gt hs

private lemma eq_of_hasDerivAt_eq_zero_on_Icc {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf_cont : Continuous f) (hf_deriv : ∀ c ∈ Set.Ioo u v, HasDerivAt f 0 c) : f u = f v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt
      hf_cont.continuousOn (fun t ht ↦ hf_deriv t ht)
    have hden : (v - u) ≠ 0 := (sub_pos.mpr hlt).ne'
    have hdiv := div_eq_zero_iff.mp hslope.symm
    linarith [hdiv.resolve_right hden]

lemma affine_on_erealIoo_of_secondDeriv_eq_zero {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {a b : EReal} (hab : a < b)
    (hzero : ∀ t ∈ erealIoo a b, deriv (deriv ρ) t = 0) :
    ∃ A B : ℝ, (∀ t ∈ erealIcc a b, deriv ρ t = A ∧ ρ t = A * t + B) ∧
      ∀ x : EReal, a ≤ x → x ≤ b → extSlope ρ x = A ∧ extIntercept ρ x = B := by
  obtain ⟨m, hma, hmb⟩ := erealIoo_nonempty hab
  let A : ℝ := deriv ρ m
  let B : ℝ := ρ m - A * m
  have hd_oo : ∀ t ∈ erealIoo a b, deriv ρ t = A := fun t ht ↦ by
    rcases lt_trichotomy t m with htm | rfl | hmt
    · exact eq_of_hasDerivAt_eq_zero_on_Icc htm.le hρ.continuous_deriv fun c hc ↦ by
        have hmem : c ∈ erealIoo a b :=
          ⟨ht.1.trans (EReal.coe_lt_coe_iff.mpr hc.1),
           (EReal.coe_lt_coe_iff.mpr hc.2).trans hmb⟩
        simpa [hzero c hmem] using (hρ.diff_two c).hasDerivAt
    · rfl
    · exact (eq_of_hasDerivAt_eq_zero_on_Icc hmt.le hρ.continuous_deriv fun c hc ↦ by
        have hmem : c ∈ erealIoo a b :=
          ⟨hma.trans (EReal.coe_lt_coe_iff.mpr hc.1),
           (EReal.coe_lt_coe_iff.mpr hc.2).trans ht.2⟩
        simpa [hzero c hmem] using (hρ.diff_two c).hasDerivAt).symm
  have hr_oo : ∀ t ∈ erealIoo a b, ρ t = A * t + B := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ ρ s - (A * s + B)
    have hg_cont : Continuous g :=
      hρ.continuous.sub ((continuous_const.mul continuous_id).add continuous_const)
    have hg_deriv : ∀ c ∈ erealIoo a b, HasDerivAt g 0 c := fun c hc ↦ by
      have hd := (hρ.diff_one c).hasDerivAt.fun_sub (((hasDerivAt_id' c).const_mul A).add_const B)
      convert hd using 1
      rw [hd_oo c hc]; ring
    have hgm : g m = 0 := by simp [g, B]
    rcases lt_trichotomy t m with htm | rfl | hmt
    · have := eq_of_hasDerivAt_eq_zero_on_Icc htm.le hg_cont fun c hc ↦
        hg_deriv c ⟨ht.1.trans (EReal.coe_lt_coe_iff.mpr hc.1),
          (EReal.coe_lt_coe_iff.mpr hc.2).trans hmb⟩
      dsimp [g] at this; linarith
    · simp [B]
    · have := eq_of_hasDerivAt_eq_zero_on_Icc hmt.le hg_cont fun c hc ↦
        hg_deriv c ⟨hma.trans (EReal.coe_lt_coe_iff.mpr hc.1),
          (EReal.coe_lt_coe_iff.mpr hc.2).trans ht.2⟩
      dsimp [g] at this; linarith
  have hd_cc : ∀ t ∈ erealIcc a b, deriv ρ t = A := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.1 with hat | hta
    · rcases lt_or_eq_of_le ht.2 with htb | hbt
      · exact hd_oo t ⟨hat, htb⟩
      · have hlim : Tendsto (fun n : ℕ ↦ t - (t - m) / ((n : ℝ) + 1)) atTop (𝓝 t) := by
          have h0 : Tendsto (fun n : ℕ ↦ (t - m) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        have hmt : m < t := EReal.coe_lt_coe_iff.mp (hmb.trans_eq hbt.symm)
        have hev : (fun n : ℕ ↦ A) =ᶠ[atTop] fun n ↦ deriv ρ (t - (t - m) / ((n : ℝ) + 1)) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          have hmem : t - (t - m) / ((n : ℝ) + 1) ∈ erealIoo a b := by
            have h1 : m < t - (t - m) / ((n : ℝ) + 1) := by
              have : (t - m) / ((n : ℝ) + 1) < t - m := by
                rw [div_lt_iff₀ (by positivity)]; nlinarith
              linarith
            have h2 : t - (t - m) / ((n : ℝ) + 1) < t := by
              have : 0 < (t - m) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hmt) (by positivity)
              linarith
            exact ⟨hma.trans (EReal.coe_lt_coe_iff.mpr h1),
              (EReal.coe_lt_coe_iff.mpr h2).trans_le ht.2⟩
          exact (hd_oo _ hmem).symm
        have htend : Tendsto (fun n : ℕ ↦ deriv ρ (t - (t - m) / ((n : ℝ) + 1))) atTop
            (𝓝 (deriv ρ t)) :=
          hρ.continuous_deriv.continuousAt.tendsto.comp hlim
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev)
    · have hlim : Tendsto (fun n : ℕ ↦ t + (m - t) / ((n : ℝ) + 1)) atTop (𝓝 t) := by
        have h0 : Tendsto (fun n : ℕ ↦ (m - t) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0
      have htm : t < m := EReal.coe_lt_coe_iff.mp (hta.symm.trans_lt hma)
      have hev : (fun n : ℕ ↦ A) =ᶠ[atTop] fun n ↦ deriv ρ (t + (m - t) / ((n : ℝ) + 1)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hmem : t + (m - t) / ((n : ℝ) + 1) ∈ erealIoo a b := by
          have h1 : t < t + (m - t) / ((n : ℝ) + 1) := by
            have : 0 < (m - t) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr htm) (by positivity)
            linarith
          have h2 : t + (m - t) / ((n : ℝ) + 1) < m := by
            have : (m - t) / ((n : ℝ) + 1) < m - t := by
              rw [div_lt_iff₀ (by positivity)]; nlinarith
            linarith
          exact ⟨ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr h1),
            (EReal.coe_lt_coe_iff.mpr h2).trans hmb⟩
        exact (hd_oo _ hmem).symm
      have htend : Tendsto (fun n : ℕ ↦ deriv ρ (t + (m - t) / ((n : ℝ) + 1))) atTop
          (𝓝 (deriv ρ t)) :=
        hρ.continuous_deriv.continuousAt.tendsto.comp hlim
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev)
  have hr_cc : ∀ t ∈ erealIcc a b, ρ t = A * t + B := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ ρ s - (A * s + B)
    have hg_cont : Continuous g :=
      hρ.continuous.sub ((continuous_const.mul continuous_id).add continuous_const)
    have hg_deriv : ∀ c ∈ erealIoo a b, HasDerivAt g 0 c := fun c hc ↦ by
      have hd := (hρ.diff_one c).hasDerivAt.fun_sub (((hasDerivAt_id' c).const_mul A).add_const B)
      convert hd using 1
      rw [hd_oo c hc]; ring
    have hgm : g m = 0 := by simp [g, B]
    rcases lt_trichotomy t m with htm | rfl | hmt
    · have := eq_of_hasDerivAt_eq_zero_on_Icc htm.le hg_cont fun c hc ↦
        hg_deriv c ⟨ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr hc.1),
          (EReal.coe_lt_coe_iff.mpr hc.2).trans hmb⟩
      dsimp [g] at this; linarith
    · simp [B]
    · have := eq_of_hasDerivAt_eq_zero_on_Icc hmt.le hg_cont fun c hc ↦
        hg_deriv c ⟨hma.trans (EReal.coe_lt_coe_iff.mpr hc.1),
          (EReal.coe_lt_coe_iff.mpr hc.2).trans_le ht.2⟩
      dsimp [g] at this; linarith
  refine ⟨A, B, fun t ht ↦ ⟨hd_cc t ht, hr_cc t ht⟩, fun x hax hxb ↦ ?_⟩
  cases x using EReal.rec with
  | bot =>
    have ha_bot : a = ⊥ := le_bot_iff.mp hax
    subst ha_bot
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atBot] fun t ↦ ρ t - (A * t + B) := by
      filter_upwards [eventually_le_atBot (m - 1)] with t ht
      have hmem : t ∈ erealIoo ⊥ b := ⟨EReal.bot_lt_coe t,
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hmb⟩
      rw [hr_oo t hmem, sub_self]
    have hlim : Tendsto (fun t : ℝ ↦ ρ t - (A * t + B)) atBot (𝓝 0) :=
      tendsto_const_nhds.congr' hev
    obtain ⟨hA, hB⟩ := slantAsymptoteNeg_unique hα hρ hlim
    exact ⟨hA.symm, hB.symm⟩
  | top =>
    have hb_top : b = ⊤ := top_le_iff.mp hxb
    subst hb_top
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atTop] fun t ↦ ρ t - (A * t + B) := by
      filter_upwards [eventually_ge_atTop (m + 1)] with t ht
      have hmem : t ∈ erealIoo a ⊤ := ⟨hma.trans (EReal.coe_lt_coe_iff.mpr (by linarith)),
        EReal.coe_lt_top t⟩
      rw [hr_oo t hmem, sub_self]
    have hlim : Tendsto (fun t : ℝ ↦ ρ t - (A * t + B)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' hev
    obtain ⟨hA, hB⟩ := slantAsymptotePos_unique hα hρ hlim
    exact ⟨hA.symm, hB.symm⟩
  | coe r =>
    have hrmem : r ∈ erealIcc a b := ⟨hax, hxb⟩
    have h1 : extSlope ρ (r : EReal) = deriv ρ r := rfl
    have h2 : extIntercept ρ (r : EReal) = ρ r - deriv ρ r * r := rfl
    rw [h1, h2, hr_cc r hrmem, hd_cc r hrmem]
    exact ⟨rfl, by ring⟩

/-- Canonical finite point strictly inside `erealIoo x y` when `x < y`. -/
def erealMidpoint (x y : EReal) : ℝ :=
  match x, y with
  | ⊥, ⊤ => 0
  | ⊥, (s : ℝ) => s - 1
  | (r : ℝ), ⊤ => r + 1
  | (r : ℝ), (s : ℝ) => (r + s) / 2
  | _, _ => 0

@[simp] lemma erealMidpoint_bot_top : erealMidpoint ⊥ ⊤ = 0 := rfl
@[simp] lemma erealMidpoint_bot_coe (s : ℝ) : erealMidpoint ⊥ (s : EReal) = s - 1 := rfl
@[simp] lemma erealMidpoint_coe_top (r : ℝ) : erealMidpoint (r : EReal) ⊤ = r + 1 := rfl
@[simp] lemma erealMidpoint_coe_coe (r s : ℝ) :
    erealMidpoint (r : EReal) (s : EReal) = (r + s) / 2 := rfl

lemma erealMidpoint_mem_erealIoo {x y : EReal} (hxy : x < y) :
    erealMidpoint x y ∈ erealIoo x y := by
  induction x using EReal.rec with
  | bot =>
    induction y using EReal.rec with
    | bot => exact absurd hxy (lt_irrefl _)
    | coe s => exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by simp)⟩
    | top => exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  | coe r =>
    induction y using EReal.rec with
    | bot => exact absurd hxy (not_lt_of_ge bot_le)
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at hxy
      exact ⟨EReal.coe_lt_coe_iff.mpr (by simp; linarith),
        EReal.coe_lt_coe_iff.mpr (by simp; linarith)⟩
    | top => exact ⟨EReal.coe_lt_coe_iff.mpr (by simp), EReal.coe_lt_top _⟩
  | top => exact absurd hxy (not_lt_of_ge le_top)

/-- Extended tangent intersection `safeTangentCross ρ x y`, agreeing with `tangentCross ρ x y`
whenever slopes differ and defaulting to `erealMidpoint x y` on affine segments. -/
def safeTangentCross (ρ : ℝ → ℝ) (x y : EReal) : ℝ :=
  if extSlope ρ x = extSlope ρ y then erealMidpoint x y else tangentCross ρ x y

lemma safeTangentCross_eq_of_ne {ρ : ℝ → ℝ} {x y : EReal} (hne : extSlope ρ x ≠ extSlope ρ y) :
    safeTangentCross ρ x y = tangentCross ρ x y := by
  simp [safeTangentCross, hne]

lemma safeTangentCross_mem_erealIoo {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {x y : EReal} (hxy : x < y)
    (hdisj : Disjoint (erealIoo x y) (zeroFrontier ρ)) :
    safeTangentCross ρ x y ∈ erealIoo x y := by
  rcases erealIoo_trichotomy hρ hxy hdisj with hzero | hpos | hneg
  · obtain ⟨A, B, _, hslope⟩ := affine_on_erealIoo_of_secondDeriv_eq_zero hα hρ hxy hzero
    have hxeq := (hslope x le_rfl hxy.le).1
    have hyeq := (hslope y hxy.le le_rfl).1
    simp only [safeTangentCross, hxeq, hyeq, ↓reduceIte]
    exact erealMidpoint_mem_erealIoo hxy
  · have hne : extSlope ρ x ≠ extSlope ρ y :=
      (extSlope_lt_extSlope_of_pos hα hρ hpos le_rfl hxy le_rfl).ne
    rw [safeTangentCross_eq_of_ne hne]
    exact tangentCross_mem_erealIoo_of_pos hα hρ hpos le_rfl hxy le_rfl
  · have hne : extSlope ρ x ≠ extSlope ρ y :=
      (extSlope_gt_extSlope_of_neg hα hρ hneg le_rfl hxy le_rfl).ne'
    rw [safeTangentCross_eq_of_ne hne]
    exact tangentCross_mem_erealIoo_of_neg hα hρ hneg le_rfl hxy le_rfl

lemma extTangent_safeTangentCross_eq {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {x y : EReal} (hxy : x < y)
    (hdisj : Disjoint (erealIoo x y) (zeroFrontier ρ)) :
    extTangent ρ x (safeTangentCross ρ x y) = extTangent ρ y (safeTangentCross ρ x y) := by
  by_cases hne : extSlope ρ x = extSlope ρ y
  · rcases erealIoo_trichotomy hρ hxy hdisj with hzero | hpos | hneg
    · obtain ⟨A, B, _, hslope⟩ := affine_on_erealIoo_of_secondDeriv_eq_zero hα hρ hxy hzero
      obtain ⟨hx1, hx2⟩ := hslope x le_rfl hxy.le
      obtain ⟨hy1, hy2⟩ := hslope y hxy.le le_rfl
      simp only [extTangent_def, hx1, hx2, hy1, hy2]
    · exact absurd hne (extSlope_lt_extSlope_of_pos hα hρ hpos le_rfl hxy le_rfl).ne
    · exact absurd hne (extSlope_gt_extSlope_of_neg hα hρ hneg le_rfl hxy le_rfl).ne'
  · rw [safeTangentCross_eq_of_ne hne]
    exact extTangent_tangentCross_eq hne

end ExtendedTangents

end Papers.arxiv_2303_11617
