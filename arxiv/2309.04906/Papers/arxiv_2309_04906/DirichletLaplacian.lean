module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.LinearPMap

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Complex $L^2(0, l)$, Sobolev Subspaces, and the One-Dimensional Dirichlet Laplacian

This module constructs the concrete complex Lebesgue space `L2Interval l` ($L^2(0, l; \mathbb{C})$),
the homogeneous first-order Sobolev subspace `h1ZeroSubmodule l` ($H_0^1(0, l; \mathbb{C})$), the
weak spatial derivative `weakDeriv`, the second-order Dirichlet domain `h2DirichletSubmodule l`
($H^2(0, l; \mathbb{C}) \cap H_0^1(0, l; \mathbb{C})$), and the unbounded Dirichlet Laplacian
`dirichletLaplacian` ($A = -\partial_{xx}$) together with sesquilinear integration by parts under
standard Lean axioms for `arXiv:2309.04906v1`.

## Main declarations

* `Papers.«arxiv-2309.04906».L2Interval`, `toL2Interval`, `inner_eq_l2IntervalPairing_swap`
* `Papers.«arxiv-2309.04906».MemH1Zero`, `h1ZeroSubmodule`, `weakDeriv`
* `Papers.«arxiv-2309.04906».MemH2Dirichlet`, `h2DirichletSubmodule`,
  `dirichletLaplacianLinearMap`, `dirichletLaplacian`
* `Papers.«arxiv-2309.04906».inner_dirichletLaplacian_left`, `inner_dirichletLaplacian_right`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 2, lines 317–339 and 365–366: definition of
  $A : \mathfrak{D}(A) = H^2(0, l) \cap H_0^1(0, l) \to L^2(0, l)$, $A := -\partial_{xx}$, and
  integration by parts $\langle A z, z \rangle = \|z_x\|^2$ under homogeneous Dirichlet
  boundary conditions.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2309_04906

/-- Concrete complex Lebesgue Hilbert space $L^2(0, l; \mathbb{C})$ on `Set.Ioo 0 l`. -/
abbrev L2Interval (l : ℝ) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 l))

/-! ### 1. Complex $L^2(0, l)$, Sobolev Subspaces $H_0^1(0, l)$ & $\mathfrak{D}(A)$, and $A$ -/

section SobolevAndLaplacian

/-- Lift a function in `TauCeti.IsInL2Interval 0 l` to its equivalence class in `L2Interval l`. -/
def toL2Interval {l : ℝ} (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval 0 l f) : L2Interval l :=
  (TauCeti.isInL2Interval_iff.mp hf).toLp f

theorem coeFn_toL2Interval {l : ℝ} (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval 0 l f) :
    (toL2Interval f hf : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f :=
  (TauCeti.isInL2Interval_iff.mp hf).coeFn_toLp

theorem toL2Interval_eq_iff {l : ℝ} {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval 0 l f) (hg : TauCeti.IsInL2Interval 0 l g) :
    toL2Interval f hf = toL2Interval g hg ↔ f =ᵐ[volume.restrict (Ioo 0 l)] g :=
  MemLp.toLp_eq_toLp_iff (TauCeti.isInL2Interval_iff.mp hf) (TauCeti.isInL2Interval_iff.mp hg)

theorem toL2Interval_add {l : ℝ} {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval 0 l f) (hg : TauCeti.IsInL2Interval 0 l g) :
    toL2Interval (f + g) (hf.add hg) = toL2Interval f hf + toL2Interval g hg :=
  MemLp.toLp_add (TauCeti.isInL2Interval_iff.mp hf) (TauCeti.isInL2Interval_iff.mp hg)

theorem toL2Interval_smul {l : ℝ} (c : ℂ) {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval 0 l f) :
    toL2Interval (c • f) (hf.const_smul c) = c • toL2Interval f hf :=
  MemLp.toLp_const_smul c (TauCeti.isInL2Interval_iff.mp hf)

/-- Sesquilinear bridge between Mathlib's inner product on `L2Interval l` (conjugate-linear in the
first slot) and `TauCeti.l2IntervalPairing 0 l` (linear in the first slot): for `0 ≤ l`,
`⟪u, v⟫_ℂ = l2IntervalPairing 0 l v u`. -/
theorem inner_eq_l2IntervalPairing_swap {l : ℝ} (hl : 0 ≤ l) (u v : L2Interval l)
    {f g : ℝ → ℂ} (hu : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f)
    (hv : (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] g) :
    ⟪u, v⟫_ℂ = TauCeti.l2IntervalPairing 0 l g f := by
  rw [MeasureTheory.L2.inner_def, TauCeti.l2IntervalPairing_apply,
    intervalIntegral.integral_of_le hl, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hu,
    (ae_restrict_iff' measurableSet_Ioo).mp hv] with x hux hvx hx
  rw [RCLike.inner_apply, hux hx, hvx hx, Complex.star_def, mul_comm]

/-- Specialization of `inner_eq_l2IntervalPairing_swap` to `toL2Interval` classes. -/
theorem inner_toL2Interval_eq_pairing {l : ℝ} (hl : 0 ≤ l) {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval 0 l f) (hg : TauCeti.IsInL2Interval 0 l g) :
    ⟪toL2Interval f hf, toL2Interval g hg⟫_ℂ = TauCeti.l2IntervalPairing 0 l g f :=
  inner_eq_l2IntervalPairing_swap hl _ _ (coeFn_toL2Interval f hf) (coeFn_toL2Interval g hg)

private lemma deriv_ae_eq_of_continuousOn_ae_eq {l : ℝ} {f₁ f₂ : ℝ → ℂ}
    (hf₁ : ContinuousOn f₁ (Ioo 0 l)) (hf₂ : ContinuousOn f₂ (Ioo 0 l))
    (hae : f₁ =ᵐ[volume.restrict (Ioo 0 l)] f₂) :
    deriv f₁ =ᵐ[volume.restrict (Ioo 0 l)] deriv f₂ := by
  have heq : EqOn f₁ f₂ (Ioo 0 l) := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hf₁ hf₂
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun x hx ↦
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ heq hy)

private lemma deriv_add_ae_eq {l : ℝ} (hl : 0 ≤ l) {f g : ℝ → ℂ}
    (hf : TauCeti.IsInH1Interval 0 l f) (hg : TauCeti.IsInH1Interval 0 l g) :
    deriv (f + g) =ᵐ[volume.restrict (Ioo 0 l)] deriv f + deriv g := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_hasDerivAt hl, hg.ae_hasDerivAt hl] with x hfx hgx hx
  have hx' : x ∈ uIoc 0 l := uIoc_of_le hl ▸ Ioo_subset_Ioc_self hx
  exact ((hfx hx').add (hgx hx')).deriv

private lemma deriv_smul_ae_eq {l : ℝ} (hl : 0 ≤ l) (c : ℂ) {f : ℝ → ℂ}
    (hf : TauCeti.IsInH1Interval 0 l f) :
    deriv (c • f) =ᵐ[volume.restrict (Ioo 0 l)] c • deriv f := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_hasDerivAt hl] with x hfx hx
  have hx' : x ∈ uIoc 0 l := uIoc_of_le hl ▸ Ioo_subset_Ioc_self hx
  exact ((hfx hx').const_smul c).deriv

/-- Membership in the homogeneous first-order Sobolev space $H_0^1(0, l; \mathbb{C})$ viewed inside
`L2Interval l`. -/
def MemH1Zero (l : ℝ) (u : L2Interval l) : Prop :=
  ∃ f : ℝ → ℂ, TauCeti.IsInH1ZeroInterval 0 l f ∧
    (u : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] f

theorem memH1Zero_def (l : ℝ) (u : L2Interval l) :
    MemH1Zero l u = (∃ f : ℝ → ℂ, TauCeti.IsInH1ZeroInterval 0 l f ∧
      (u : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] f) := by rfl

@[simp, grind =]
theorem memH1Zero_iff (l : ℝ) (u : L2Interval l) :
    MemH1Zero l u ↔ ∃ f : ℝ → ℂ, TauCeti.IsInH1ZeroInterval 0 l f ∧
      (u : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] f := Iff.rfl

theorem memH1Zero_zero (l : ℝ) : MemH1Zero l 0 :=
  ⟨0, TauCeti.isInH1ZeroInterval_zero 0 l, Lp.coeFn_zero ℂ 2 _⟩

theorem MemH1Zero.add {l : ℝ} {u v : L2Interval l} (hu : MemH1Zero l u) (hv : MemH1Zero l v) :
    MemH1Zero l (u + v) := by
  obtain ⟨f, hf, huf⟩ := hu; obtain ⟨g, hg, hvg⟩ := hv
  exact ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (huf.add hvg)⟩

theorem MemH1Zero.smul {l : ℝ} (c : ℂ) {u : L2Interval l} (hu : MemH1Zero l u) :
    MemH1Zero l (c • u) := by
  obtain ⟨f, hf, huf⟩ := hu
  exact ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (huf.const_smul c)⟩

/-- Homogeneous first-order Sobolev space $H_0^1(0, l; \mathbb{C})$ as a complex submodule of
`L2Interval l`. -/
def h1ZeroSubmodule (l : ℝ) : Submodule ℂ (L2Interval l) where
  carrier := {u | MemH1Zero l u}
  zero_mem' := memH1Zero_zero l
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

theorem h1ZeroSubmodule_def (l : ℝ) :
    (h1ZeroSubmodule l : Set (L2Interval l)) = {u | MemH1Zero l u} := by rfl

@[simp, grind =]
theorem mem_h1ZeroSubmodule_iff (l : ℝ) (u : L2Interval l) :
    u ∈ h1ZeroSubmodule l ↔ MemH1Zero l u := Iff.rfl

theorem toL2Interval_mem_h1ZeroSubmodule {l : ℝ} {f : ℝ → ℂ}
    (hf : TauCeti.IsInH1ZeroInterval 0 l f) :
    toL2Interval f hf.isInH1Interval.isInL2Interval ∈ h1ZeroSubmodule l :=
  ⟨f, hf, coeFn_toL2Interval f hf.isInH1Interval.isInL2Interval⟩

private def weakDerivRaw {l : ℝ} (u : h1ZeroSubmodule l) : L2Interval l :=
  toL2Interval (deriv (mem_h1ZeroSubmodule_iff l u.1 |>.mp u.2).choose)
    (TauCeti.isInL2Interval_iff.mpr
      (mem_h1ZeroSubmodule_iff l u.1 |>.mp u.2).choose_spec.1.isInH1Interval.memLp_deriv)

private lemma weakDerivRaw_eq_toL2Interval {l : ℝ} (u : h1ZeroSubmodule l)
    {f : ℝ → ℂ} (hf : TauCeti.IsInH1ZeroInterval 0 l f)
    (huf : ((u : L2Interval l) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f) :
    weakDerivRaw u =
      toL2Interval (deriv f) (TauCeti.isInL2Interval_iff.mpr hf.isInH1Interval.memLp_deriv) := by
  rw [weakDerivRaw, toL2Interval_eq_iff]
  have hspec := (mem_h1ZeroSubmodule_iff l u.1 |>.mp u.2).choose_spec
  exact deriv_ae_eq_of_continuousOn_ae_eq
    (hspec.1.isInH1Interval.continuousOn.mono Ioo_subset_Icc_self)
    (hf.isInH1Interval.continuousOn.mono Ioo_subset_Icc_self)
    (hspec.2.symm.trans huf)

/-- Weak spatial derivative $\partial_x : H_0^1(0, l; \mathbb{C}) \to L^2(0, l; \mathbb{C})$ sending
each `u : h1ZeroSubmodule l` to the unique `L2Interval l` class a.e. equal to `deriv f` on
`Ioo 0 l` for any representative `f ∈ H_0^1(0, l)`. -/
def weakDeriv (l : ℝ) (hl : 0 < l) : h1ZeroSubmodule l →ₗ[ℂ] L2Interval l where
  toFun := weakDerivRaw
  map_add' u v := by
    obtain ⟨fu, hfu, hufu⟩ := mem_h1ZeroSubmodule_iff l u.1 |>.mp u.2
    obtain ⟨fv, hfv, hvfv⟩ := mem_h1ZeroSubmodule_iff l v.1 |>.mp v.2
    rw [weakDerivRaw_eq_toL2Interval u hfu hufu, weakDerivRaw_eq_toL2Interval v hfv hvfv,
      weakDerivRaw_eq_toL2Interval (u + v) (hfu.add hfv)
        ((Lp.coeFn_add (u : L2Interval l) (v : L2Interval l)).trans (hufu.add hvfv)),
      ← toL2Interval_add, toL2Interval_eq_iff]
    exact deriv_add_ae_eq hl.le hfu.isInH1Interval hfv.isInH1Interval
  map_smul' c u := by
    obtain ⟨fu, hfu, hufu⟩ := mem_h1ZeroSubmodule_iff l u.1 |>.mp u.2
    simp only [RingHom.id_apply]
    rw [weakDerivRaw_eq_toL2Interval u hfu hufu,
      weakDerivRaw_eq_toL2Interval (c • u) (hfu.const_smul c)
        ((Lp.coeFn_smul c (u : L2Interval l)).trans (hufu.const_smul c)),
      ← toL2Interval_smul, toL2Interval_eq_iff]
    exact deriv_smul_ae_eq hl.le c hfu.isInH1Interval

/-- Characterization of `weakDeriv` via any representative `f ∈ H_0^1(0, l; \mathbb{C})`. -/
theorem weakDeriv_eq_toL2Interval {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l)
    {f : ℝ → ℂ} (hf : TauCeti.IsInH1ZeroInterval 0 l f)
    (huf : ((u : L2Interval l) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f) :
    weakDeriv l hl u =
      toL2Interval (deriv f) (TauCeti.isInL2Interval_iff.mpr hf.isInH1Interval.memLp_deriv) :=
  weakDerivRaw_eq_toL2Interval u hf huf

theorem coeFn_weakDeriv_ae_eq {l : ℝ} (hl : 0 < l) (u : h1ZeroSubmodule l)
    {f : ℝ → ℂ} (hf : TauCeti.IsInH1ZeroInterval 0 l f)
    (huf : ((u : L2Interval l) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f) :
    (weakDeriv l hl u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] deriv f := by
  rw [weakDeriv_eq_toL2Interval hl u hf huf]
  exact coeFn_toL2Interval (deriv f) _

/-- Second-order Dirichlet Sobolev predicate $\mathfrak{D}(A) = H^2(0, l; \mathbb{C}) \cap
H_0^1(0, l; \mathbb{C})$ inside `L2Interval l`. -/
def MemH2Dirichlet (l : ℝ) (u : L2Interval l) : Prop :=
  ∃ f g : ℝ → ℂ, TauCeti.IsInH1ZeroInterval 0 l f ∧ TauCeti.IsInH1Interval 0 l g ∧
    (u : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] f ∧
    deriv f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] g

theorem memH2Dirichlet_def (l : ℝ) (u : L2Interval l) :
    MemH2Dirichlet l u = (∃ f g : ℝ → ℂ, TauCeti.IsInH1ZeroInterval 0 l f ∧
      TauCeti.IsInH1Interval 0 l g ∧
      (u : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] f ∧
      deriv f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] g) := by rfl

@[simp, grind =]
theorem memH2Dirichlet_iff (l : ℝ) (u : L2Interval l) :
    MemH2Dirichlet l u ↔ ∃ f g : ℝ → ℂ, TauCeti.IsInH1ZeroInterval 0 l f ∧
      TauCeti.IsInH1Interval 0 l g ∧
      (u : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] f ∧
      deriv f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 l)] g := Iff.rfl

theorem MemH2Dirichlet.memH1Zero {l : ℝ} {u : L2Interval l} (hu : MemH2Dirichlet l u) :
    MemH1Zero l u := by
  obtain ⟨f, _, hf, _, huf, _⟩ := hu
  exact ⟨f, hf, huf⟩

theorem memH2Dirichlet_zero (l : ℝ) : MemH2Dirichlet l 0 :=
  ⟨0, 0, TauCeti.isInH1ZeroInterval_zero 0 l, TauCeti.isInH1Interval_zero 0 l,
    Lp.coeFn_zero ℂ 2 _, by simp [EventuallyEq]⟩

theorem MemH2Dirichlet.add {l : ℝ} {u v : L2Interval l}
    (hu : MemH2Dirichlet l u) (hv : MemH2Dirichlet l v) :
    MemH2Dirichlet l (u + v) := by
  rcases le_or_gt l 0 with hl | hl
  · refine ⟨0, 0, TauCeti.isInH1ZeroInterval_zero 0 l, TauCeti.isInH1Interval_zero 0 l, ?_, ?_⟩ <;>
      simp [Ioo_eq_empty_of_le hl, EventuallyEq]
  obtain ⟨fu, gu, hfu, hgu, hufu, hdfu⟩ := hu
  obtain ⟨fv, gv, hfv, hgv, hvfv, hdfv⟩ := hv
  exact ⟨fu + fv, gu + gv, hfu.add hfv, hgu.add hgv,
    (Lp.coeFn_add u v).trans (hufu.add hvfv),
    (deriv_add_ae_eq hl.le hfu.isInH1Interval hfv.isInH1Interval).trans (hdfu.add hdfv)⟩

theorem MemH2Dirichlet.smul {l : ℝ} (c : ℂ) {u : L2Interval l} (hu : MemH2Dirichlet l u) :
    MemH2Dirichlet l (c • u) := by
  rcases le_or_gt l 0 with hl | hl
  · refine ⟨0, 0, TauCeti.isInH1ZeroInterval_zero 0 l, TauCeti.isInH1Interval_zero 0 l, ?_, ?_⟩ <;>
      simp [Ioo_eq_empty_of_le hl, EventuallyEq]
  obtain ⟨fu, gu, hfu, hgu, hufu, hdfu⟩ := hu
  exact ⟨c • fu, c • gu, hfu.const_smul c, hgu.const_smul c,
    (Lp.coeFn_smul c u).trans (hufu.const_smul c),
    (deriv_smul_ae_eq hl.le c hfu.isInH1Interval).trans (hdfu.const_smul c)⟩

/-- Domain submodule $\mathfrak{D}(A) = H^2(0, l; \mathbb{C}) \cap H_0^1(0, l; \mathbb{C})$ inside
`L2Interval l`. -/
def h2DirichletSubmodule (l : ℝ) : Submodule ℂ (L2Interval l) where
  carrier := {u | MemH2Dirichlet l u}
  zero_mem' := memH2Dirichlet_zero l
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

theorem h2DirichletSubmodule_def (l : ℝ) :
    (h2DirichletSubmodule l : Set (L2Interval l)) = {u | MemH2Dirichlet l u} := by rfl

@[simp, grind =]
theorem mem_h2DirichletSubmodule_iff (l : ℝ) (u : L2Interval l) :
    u ∈ h2DirichletSubmodule l ↔ MemH2Dirichlet l u := Iff.rfl

theorem h2DirichletSubmodule_le_h1ZeroSubmodule (l : ℝ) :
    h2DirichletSubmodule l ≤ h1ZeroSubmodule l := fun _ hu ↦ hu.memH1Zero

/-- Uniqueness of the second weak derivative `deriv g` on `Ioo 0 l` for representatives of
`MemH2Dirichlet l u`. -/
private lemma h2Dirichlet_deriv_ae_unique {l : ℝ} {u : L2Interval l}
    {f₁ g₁ f₂ g₂ : ℝ → ℂ}
    (hf₁ : TauCeti.IsInH1ZeroInterval 0 l f₁) (hg₁ : TauCeti.IsInH1Interval 0 l g₁)
    (huf₁ : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f₁)
    (hdf₁ : deriv f₁ =ᵐ[volume.restrict (Ioo 0 l)] g₁)
    (hf₂ : TauCeti.IsInH1ZeroInterval 0 l f₂) (hg₂ : TauCeti.IsInH1Interval 0 l g₂)
    (huf₂ : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f₂)
    (hdf₂ : deriv f₂ =ᵐ[volume.restrict (Ioo 0 l)] g₂) :
    deriv g₁ =ᵐ[volume.restrict (Ioo 0 l)] deriv g₂ := by
  have hdf : deriv f₁ =ᵐ[volume.restrict (Ioo 0 l)] deriv f₂ :=
    deriv_ae_eq_of_continuousOn_ae_eq (hf₁.isInH1Interval.continuousOn.mono Ioo_subset_Icc_self)
      (hf₂.isInH1Interval.continuousOn.mono Ioo_subset_Icc_self) (huf₁.symm.trans huf₂)
  exact deriv_ae_eq_of_continuousOn_ae_eq (hg₁.continuousOn.mono Ioo_subset_Icc_self)
    (hg₂.continuousOn.mono Ioo_subset_Icc_self) (hdf₁.symm.trans (hdf.trans hdf₂))

private def dirichletLaplacianRaw {l : ℝ} (u : h2DirichletSubmodule l) : L2Interval l :=
  let h := mem_h2DirichletSubmodule_iff l u.1 |>.mp u.2
  toL2Interval (-deriv h.choose_spec.choose)
    (TauCeti.isInL2Interval_iff.mpr h.choose_spec.choose_spec.2.1.memLp_deriv).neg

private lemma dirichletLaplacianRaw_eq_toL2Interval {l : ℝ} (u : h2DirichletSubmodule l)
    {f g : ℝ → ℂ} (hf : TauCeti.IsInH1ZeroInterval 0 l f) (hg : TauCeti.IsInH1Interval 0 l g)
    (huf : ((u : L2Interval l) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f)
    (hdf : deriv f =ᵐ[volume.restrict (Ioo 0 l)] g) :
    dirichletLaplacianRaw u =
      toL2Interval (-deriv g) (TauCeti.isInL2Interval_iff.mpr hg.memLp_deriv).neg := by
  rw [dirichletLaplacianRaw, toL2Interval_eq_iff]
  obtain ⟨hfu, hgu, hufu, hdfu⟩ :=
    (mem_h2DirichletSubmodule_iff l u.1 |>.mp u.2).choose_spec.choose_spec
  exact (h2Dirichlet_deriv_ae_unique hfu hgu hufu hdfu hf hg huf hdf).neg

/-- Linear action of $-\partial_{xx}$ on `h2DirichletSubmodule l`. -/
def dirichletLaplacianLinearMap (l : ℝ) (hl : 0 < l) :
    h2DirichletSubmodule l →ₗ[ℂ] L2Interval l where
  toFun := dirichletLaplacianRaw
  map_add' u v := by
    obtain ⟨fu, gu, hfu, hgu, hufu, hdfu⟩ := mem_h2DirichletSubmodule_iff l u.1 |>.mp u.2
    obtain ⟨fv, gv, hfv, hgv, hvfv, hdfv⟩ := mem_h2DirichletSubmodule_iff l v.1 |>.mp v.2
    have hdf_sum :=
      (deriv_add_ae_eq hl.le hfu.isInH1Interval hfv.isInH1Interval).trans (hdfu.add hdfv)
    rw [dirichletLaplacianRaw_eq_toL2Interval u hfu hgu hufu hdfu,
      dirichletLaplacianRaw_eq_toL2Interval v hfv hgv hvfv hdfv,
      dirichletLaplacianRaw_eq_toL2Interval (u + v) (hfu.add hfv) (hgu.add hgv)
        ((Lp.coeFn_add (u : L2Interval l) (v : L2Interval l)).trans (hufu.add hvfv)) hdf_sum,
      ← toL2Interval_add, toL2Interval_eq_iff]
    filter_upwards [deriv_add_ae_eq hl.le hgu hgv] with x hx
    simp [hx, add_comm]
  map_smul' c u := by
    obtain ⟨fu, gu, hfu, hgu, hufu, hdfu⟩ := mem_h2DirichletSubmodule_iff l u.1 |>.mp u.2
    simp only [RingHom.id_apply]
    have hdf_smul := (deriv_smul_ae_eq hl.le c hfu.isInH1Interval).trans (hdfu.const_smul c)
    rw [dirichletLaplacianRaw_eq_toL2Interval u hfu hgu hufu hdfu,
      dirichletLaplacianRaw_eq_toL2Interval (c • u) (hfu.const_smul c) (hgu.const_smul c)
        ((Lp.coeFn_smul c (u : L2Interval l)).trans (hufu.const_smul c)) hdf_smul,
      ← toL2Interval_smul, toL2Interval_eq_iff]
    filter_upwards [deriv_smul_ae_eq hl.le c hgu] with x hx
    simp [hx]

/-- Concrete unbounded one-dimensional Dirichlet Laplacian $A = -\partial_{xx}$ on `L2Interval l`
with domain `h2DirichletSubmodule l`. -/
@[expose] def dirichletLaplacian (l : ℝ) (hl : 0 < l) : L2Interval l →ₗ.[ℂ] L2Interval l where
  domain := h2DirichletSubmodule l
  toFun := dirichletLaplacianLinearMap l hl

@[simp]
theorem dirichletLaplacian_domain (l : ℝ) (hl : 0 < l) :
    (dirichletLaplacian l hl).domain = h2DirichletSubmodule l := rfl

theorem mem_dirichletLaplacian_domain_iff (l : ℝ) (hl : 0 < l) (u : L2Interval l) :
    u ∈ (dirichletLaplacian l hl).domain ↔ u ∈ h2DirichletSubmodule l := Iff.rfl

/-- Evaluation of `dirichletLaplacian` via any valid `(f, g)` witness of `MemH2Dirichlet`. -/
theorem dirichletLaplacian_eq_toL2Interval {l : ℝ} (hl : 0 < l) (u : h2DirichletSubmodule l)
    {f g : ℝ → ℂ} (hf : TauCeti.IsInH1ZeroInterval 0 l f) (hg : TauCeti.IsInH1Interval 0 l g)
    (huf : ((u : L2Interval l) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f)
    (hdf : deriv f =ᵐ[volume.restrict (Ioo 0 l)] g) :
    dirichletLaplacian l hl u =
      toL2Interval (-deriv g) (TauCeti.isInL2Interval_iff.mpr hg.memLp_deriv).neg :=
  dirichletLaplacianRaw_eq_toL2Interval u hf hg huf hdf

theorem coeFn_dirichletLaplacian_ae_eq {l : ℝ} (hl : 0 < l) (u : h2DirichletSubmodule l)
    {f g : ℝ → ℂ} (hf : TauCeti.IsInH1ZeroInterval 0 l f) (hg : TauCeti.IsInH1Interval 0 l g)
    (huf : ((u : L2Interval l) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] f)
    (hdf : deriv f =ᵐ[volume.restrict (Ioo 0 l)] g) :
    (dirichletLaplacian l hl u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] -deriv g := by
  rw [dirichletLaplacian_eq_toL2Interval hl u hf hg huf hdf]
  exact coeFn_toL2Interval (-deriv g) _

/-- Sesquilinear integration by parts for `dirichletLaplacian` (right test function in $H_0^1$):
`⟪A u, v⟫_ℂ = ⟪∂_x u, ∂_x v⟫_ℂ`. -/
theorem inner_dirichletLaplacian_left {l : ℝ} (hl : 0 < l)
    (u : h2DirichletSubmodule l) (v : h1ZeroSubmodule l) :
    ⟪dirichletLaplacian l hl u, (v : L2Interval l)⟫_ℂ =
      ⟪weakDeriv l hl ⟨(u : L2Interval l), h2DirichletSubmodule_le_h1ZeroSubmodule l u.2⟩,
        weakDeriv l hl v⟫_ℂ := by
  obtain ⟨fu, gu, hfu, hgu, hufu, hdfu⟩ := mem_h2DirichletSubmodule_iff l u.1 |>.mp u.2
  obtain ⟨fv, hfv, hvfv⟩ := mem_h1ZeroSubmodule_iff l v.1 |>.mp v.2
  have hAu := coeFn_dirichletLaplacian_ae_eq hl u hfu hgu hufu hdfu
  have hdu := (coeFn_weakDeriv_ae_eq hl
    ⟨(u : L2Interval l), h2DirichletSubmodule_le_h1ZeroSubmodule l u.2⟩ hfu hufu).trans hdfu
  have hdv := coeFn_weakDeriv_ae_eq hl v hfv hvfv
  rw [inner_eq_l2IntervalPairing_swap hl.le _ _ hAu hvfv,
    inner_eq_l2IntervalPairing_swap hl.le _ _ hdu hdv]
  have hibp := TauCeti.l2IntervalPairing_deriv_of_h1Zero hl.le hgu hfv
  have hconj := (TauCeti.star_l2IntervalPairing 0 l (deriv gu) fv).symm
  rw [hibp, star_neg, TauCeti.star_l2IntervalPairing] at hconj
  calc
    TauCeti.l2IntervalPairing 0 l fv (-deriv gu)
        = -TauCeti.l2IntervalPairing 0 l fv (deriv gu) := by
          have hsmul := TauCeti.l2IntervalPairing_smul_right 0 l (-1 : ℂ) fv (deriv gu)
          simp only [neg_one_smul, star_neg, star_one, neg_one_mul] at hsmul
          exact hsmul
    _ = TauCeti.l2IntervalPairing 0 l (deriv fv) gu := by linear_combination -hconj

/-- Sesquilinear integration by parts for `dirichletLaplacian` (left test function in $H_0^1$):
`⟪v, A u⟫_ℂ = ⟪∂_x v, ∂_x u⟫_ℂ`. -/
theorem inner_dirichletLaplacian_right {l : ℝ} (hl : 0 < l)
    (u : h2DirichletSubmodule l) (v : h1ZeroSubmodule l) :
    ⟪(v : L2Interval l), dirichletLaplacian l hl u⟫_ℂ =
      ⟪weakDeriv l hl v,
        weakDeriv l hl ⟨(u : L2Interval l), h2DirichletSubmodule_le_h1ZeroSubmodule l u.2⟩⟫_ℂ := by
  rw [← inner_conj_symm, inner_dirichletLaplacian_left hl u v, inner_conj_symm]

end SobolevAndLaplacian


end Papers.arxiv_2309_04906
