module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.HeatEquation

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backward 1D Adjoint Heat IBVPs and Space-Time Duality Pairings

Formalizes the backward 1D adjoint heat operator and boundary-value problems for both the
boundary-tracking objective and the time-averaged thermal energy constraint, time-reversal
equivalence and uniqueness, the space-time duality pairings, and the genuine-carrier
counterexample and sharp $T^{-1}$ repair for the printed `\label{eq:adj2}` PDE
(`arXiv:2312.01929v2`, Sections 3.1 and 3.2) under standard Lean axioms.

## Main declarations

* `heatAdjointOp`, `SolvesHeatAdjointIBVP`, `solvesHeatAdjointIBVP_iff_timeRev`,
  `SolvesHeatAdjointIBVP.unique`, `SolvesHeatObjAdjoint`, `SolvesHeatEnergyAdjoint`,
  `SolvesHeatEnergyAdjointPrinted`: backward 1D adjoint heat IBVPs and time-reversal uniqueness.
* `heat_duality_pairing`, `heatObjective_duality`, `heatAvgEnergy_duality`,
  `heatEnergyAdjoint_printed_factor_T`, `heatEnergyAdjoint_printed_counterexample`: space-time
  duality pairings and analysis of the printed `\label{eq:adj2}` missing $T^{-1}$ factor.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  Section 3.1 and
  Section 3.2.

## Formalization Notes

* Section 3.2: the printed energy-constraint adjoint PDE omits the $T^{-1}$
  factor on the source term $u(t, x; \phi)$, yielding a duality pairing scaled by $T$ relative to
  `\label{eq:dE0}` whenever $T \neq 1$ (`heatEnergyAdjoint_printed_factor_T`,
  `heatEnergyAdjoint_printed_counterexample`, repaired in `SolvesHeatEnergyAdjoint`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_01929
open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Matrix Pointwise Topology

/-! ### Section 1: Backward 1D Adjoint Heat Operator, Time Reversal, and Uniqueness -/

section AdjointHeatIBVP

/-- Backward 1D adjoint heat operator $\mathcal{K}^* v = -\partial_t v - \partial_{xx} v$. -/
def heatAdjointOp (a b T : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -derivWithin (fun s ↦ v s x) (Icc 0 T) t - iteratedDerivWithin 2 (v t) (Icc a b) x

/-- Definitional formula for `heatAdjointOp`. -/
theorem heatAdjointOp_def (a b T : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    heatAdjointOp a b T v t x =
      -derivWithin (fun s ↦ v s x) (Icc 0 T) t - iteratedDerivWithin 2 (v t) (Icc a b) x := by
  rfl

/-- Joint continuity of `heatAdjointOp` on $[0, T] \times [a, b]$ for $C^{1, 2}$ fields. -/
theorem ContDiffParabolicOn.continuousOn_heatAdjointOp {a b T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContDiffParabolicOn a b T v) :
    ContinuousOn (Function.uncurry (heatAdjointOp a b T v)) (Icc 0 T ×ˢ Icc a b) := by
  rw [contDiffParabolicOn_def] at hv
  exact (hv.2.2.1.neg.sub hv.2.2.2.2.2).congr fun p _ ↦ heatAdjointOp_def a b T v p.1 p.2

/-- Classical $C^{1, 2}([0, T] \times [a, b])$ backward 1D adjoint heat IBVP with source $f$,
zero left flux at $x = a$, right flux $g_R$ at $x = b$, and zero terminal data at $t = T$. -/
def SolvesHeatAdjointIBVP (a b T : ℝ) (f : ℝ → ℝ → ℝ) (gR : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ContDiffParabolicOn a b T v ∧
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo a b, heatAdjointOp a b T v t x = f t x) ∧
    (∀ t ∈ Ioc 0 T, derivWithin (v t) (Icc a b) a = 0) ∧
    (∀ t ∈ Ioc 0 T, derivWithin (v t) (Icc a b) b = gR t) ∧
    (∀ x ∈ Icc a b, v T x = 0)

/-- Unfolding characterization of `SolvesHeatAdjointIBVP`. -/
theorem solvesHeatAdjointIBVP_def (a b T : ℝ) (f : ℝ → ℝ → ℝ) (gR : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    SolvesHeatAdjointIBVP a b T f gR v ↔ ContDiffParabolicOn a b T v ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo a b, heatAdjointOp a b T v t x = f t x) ∧
      (∀ t ∈ Ioc 0 T, derivWithin (v t) (Icc a b) a = 0) ∧
      (∀ t ∈ Ioc 0 T, derivWithin (v t) (Icc a b) b = gR t) ∧
      (∀ x ∈ Icc a b, v T x = 0) := Iff.rfl

/-- Regularity projection from `SolvesHeatAdjointIBVP`. -/
theorem SolvesHeatAdjointIBVP.contDiffParabolicOn {a b T : ℝ} {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ}
    {v : ℝ → ℝ → ℝ} (hv : SolvesHeatAdjointIBVP a b T f gR v) : ContDiffParabolicOn a b T v := by
  rw [solvesHeatAdjointIBVP_def] at hv; exact hv.1

/-- Scalar multiplication of a classical solution of `SolvesHeatAdjointIBVP`. -/
theorem SolvesHeatAdjointIBVP.smul {a b T : ℝ} (c : ℝ) {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ}
    {v : ℝ → ℝ → ℝ} (hv : SolvesHeatAdjointIBVP a b T f gR v) :
    SolvesHeatAdjointIBVP a b T (c • f) (c • gR) (c • v) := by
  rw [solvesHeatAdjointIBVP_def] at hv ⊢
  refine ⟨hv.1.smul c, fun t ht x hx ↦ ?_,
    fun t ht ↦ (derivWithin_const_mul_field c).trans (by rw [hv.2.2.1 t ht, mul_zero]),
    fun t ht ↦ (derivWithin_const_mul_field c).trans (congrArg (c * ·) (hv.2.2.2.1 t ht)),
    fun x hx ↦ by simp [hv.2.2.2.2 x hx]⟩
  have hpde := hv.2.1 t ht x hx; rw [heatAdjointOp_def] at hpde ⊢
  change -derivWithin (fun s ↦ c * v s x) (Icc 0 T) t -
    iteratedDerivWithin 2 (fun y ↦ c * v t y) (Icc a b) x = c * f t x
  rw [derivWithin_const_mul_field, iteratedDerivWithin_const_mul_field]
  linear_combination c * hpde

/-- Difference of two classical solutions of `SolvesHeatAdjointIBVP` on $a < b$, $T > 0$. -/
theorem SolvesHeatAdjointIBVP.sub {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {f₁ f₂ : ℝ → ℝ → ℝ} {gR₁ gR₂ : ℝ → ℝ} {v₁ v₂ : ℝ → ℝ → ℝ}
    (hv₁ : SolvesHeatAdjointIBVP a b T f₁ gR₁ v₁)
    (hv₂ : SolvesHeatAdjointIBVP a b T f₂ gR₂ v₂) :
    SolvesHeatAdjointIBVP a b T (f₁ - f₂) (gR₁ - gR₂) (v₁ - v₂) := by
  rw [solvesHeatAdjointIBVP_def] at hv₁ hv₂ ⊢
  have hv₁' := hv₁.1; have hv₂' := hv₂.1; rw [contDiffParabolicOn_def] at hv₁' hv₂'
  have hsT := uniqueDiffOn_Icc hT; have hsX := uniqueDiffOn_Icc hab
  have hdx1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc a b, derivWithin ((v₁ - v₂) t) (Icc a b) x =
      derivWithin (v₁ t) (Icc a b) x - derivWithin (v₂ t) (Icc a b) x := fun t ht x hx ↦ by
    simpa [iteratedDerivWithin_one] using iteratedDerivWithin_sub (n := 1) hx hsX
      ((hv₁'.2.2.2.1 t (Ioc_subset_Icc_self ht)).of_le (by norm_num) x hx)
      ((hv₂'.2.2.2.1 t (Ioc_subset_Icc_self ht)).of_le (by norm_num) x hx)
  refine ⟨by rw [sub_eq_add_neg]; exact hv₁.1.add hab hT (by simpa using hv₂.1.smul (-1)),
    fun t ht x hx ↦ ?_,
    fun t ht ↦ by rw [hdx1 t ht a (left_mem_Icc.2 hab.le), hv₁.2.2.1 t ht,
      hv₂.2.2.1 t ht, sub_self],
    fun t ht ↦ by rw [hdx1 t ht b (right_mem_Icc.2 hab.le), hv₁.2.2.2.1 t ht,
      hv₂.2.2.2.1 t ht]; rfl,
    fun x hx ↦ by simp [hv₁.2.2.2.2 x hx, hv₂.2.2.2.2 x hx]⟩
  have htI := Ioc_subset_Icc_self ht; have hxI := Ioo_subset_Icc_self hx
  have hdT := iteratedDerivWithin_sub (n := 1) htI hsT (hv₁'.2.1 x hxI t htI)
    (hv₂'.2.1 x hxI t htI)
  have hdX := iteratedDerivWithin_sub hxI hsX (hv₁'.2.2.2.1 t htI x hxI)
    (hv₂'.2.2.2.1 t htI x hxI)
  have h1 := hv₁.2.1 t ht x hx; have h2 := hv₂.2.1 t ht x hx
  rw [heatAdjointOp_def] at h1 h2 ⊢; simp only [iteratedDerivWithin_one] at hdT
  change -derivWithin ((fun s ↦ v₁ s x) - fun s ↦ v₂ s x) (Icc 0 T) t -
    iteratedDerivWithin 2 (v₁ t - v₂ t) (Icc a b) x = f₁ t x - f₂ t x
  rw [hdT, hdX]; linear_combination h1 - h2

private lemma continuousOn_slice_x {a b T x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ Icc a b)) : ContinuousOn (fun t ↦ F (t, x₀)) (Icc 0 T) :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hx₀⟩

private lemma eqOn_derivWithin_Icc_of_Ioc {a b T : ℝ} (hT : 0 < T) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    {v : ℝ → ℝ → ℝ} (hv : ContDiffParabolicOn a b T v) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (heq : ∀ t ∈ Ioc 0 T, derivWithin (v t) (Icc a b) x₀ = g t) :
    ∀ t ∈ Icc 0 T, derivWithin (v t) (Icc a b) x₀ = g t := by
  rw [contDiffParabolicOn_def] at hv
  exact Set.EqOn.of_subset_closure heq (continuousOn_slice_x hx₀ hv.2.2.2.2.1) hg
    Ioc_subset_Icc_self ((closure_Ioc hT.ne) ▸ subset_rfl)

/-- By joint continuity, `heatAdjointOp a b T v = f` extends to $[0, T] \times [a, b]$. -/
theorem SolvesHeatAdjointIBVP.heatAdjointOp_eq_on_Icc {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : SolvesHeatAdjointIBVP a b T f gR v)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc a b)) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, heatAdjointOp a b T v t x = f t x := by
  rw [solvesHeatAdjointIBVP_def] at hv
  have hall := Set.EqOn.of_subset_closure (s := Ioc 0 T ×ˢ Ioo a b) (t := Icc 0 T ×ˢ Icc a b)
    (fun p hp ↦ hv.2.1 p.1 hp.1 p.2 hp.2) hv.1.continuousOn_heatAdjointOp hf
    (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    (by rw [closure_prod_eq, closure_Ioc hT.ne, closure_Ioo hab.ne])
  exact fun t ht x hx ↦ @hall (t, x) ⟨ht, hx⟩

/-- By continuity, the left Neumann condition of `SolvesHeatAdjointIBVP` extends to $[0, T]$. -/
theorem SolvesHeatAdjointIBVP.derivWithin_a_eq_zero_on_Icc {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : SolvesHeatAdjointIBVP a b T f gR v) :
    ∀ t ∈ Icc 0 T, derivWithin (v t) (Icc a b) a = 0 := by
  rw [solvesHeatAdjointIBVP_def] at hv
  exact eqOn_derivWithin_Icc_of_Ioc hT (left_mem_Icc.2 hab) hv.1 continuousOn_const hv.2.2.1

/-- By continuity, the right Neumann condition of `SolvesHeatAdjointIBVP` extends to $[0, T]$. -/
theorem SolvesHeatAdjointIBVP.derivWithin_b_eq_on_Icc {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hv : SolvesHeatAdjointIBVP a b T f gR v)
    (hgR : ContinuousOn gR (Icc 0 T)) : ∀ t ∈ Icc 0 T, derivWithin (v t) (Icc a b) b = gR t := by
  rw [solvesHeatAdjointIBVP_def] at hv
  exact eqOn_derivWithin_Icc_of_Ioc hT (right_mem_Icc.2 hab) hv.1 hgR hv.2.2.2.1

private lemma vadd_neg_Icc_zero (T : ℝ) : T +ᵥ -(Icc (0 : ℝ) T) = Icc 0 T := by
  ext y; simp only [Set.mem_vadd_set, Set.mem_neg, mem_Icc, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨_, _⟩, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨y - T, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma derivWithin_timeRev (T : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    derivWithin (fun s ↦ φ (T - s)) (Icc 0 T) t = -derivWithin φ (Icc 0 T) (T - t) := by
  rw [derivWithin_comp_const_sub (f := φ) (a := T) (s := Icc 0 T) (x := t), vadd_neg_Icc_zero]

private lemma mapsTo_timeRev (T : ℝ) : MapsTo (fun t : ℝ ↦ T - t) (Icc 0 T) (Icc 0 T) :=
  fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma contDiffParabolicOn_timeRev {a b T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContDiffParabolicOn a b T v) : ContDiffParabolicOn a b T (fun t x ↦ v (T - t) x) := by
  rw [contDiffParabolicOn_def] at hv ⊢
  have hrev_t := mapsTo_timeRev T
  have hrev_p : MapsTo (fun p : ℝ × ℝ ↦ (T - p.1, p.2)) (Icc 0 T ×ˢ Icc a b)
      (Icc 0 T ×ˢ Icc a b) := fun p hp ↦ ⟨hrev_t hp.1, hp.2⟩
  have hcr : ContinuousOn (fun p : ℝ × ℝ ↦ (T - p.1, p.2)) (Icc 0 T ×ˢ Icc a b) :=
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
  exact ⟨(hv.1.comp hcr hrev_p).congr fun _ _ ↦ rfl,
    fun x hx ↦ (hv.2.1 x hx).comp ((contDiff_const.sub contDiff_id).contDiffOn.of_le le_top) hrev_t,
    (hv.2.2.1.comp hcr hrev_p).neg.congr fun p _ ↦ derivWithin_timeRev T (fun s ↦ v s p.2) p.1,
    fun t ht ↦ hv.2.2.2.1 (T - t) (hrev_t ht), (hv.2.2.2.2.1.comp hcr hrev_p).congr fun _ _ ↦ rfl,
    (hv.2.2.2.2.2.comp hcr hrev_p).congr fun _ _ ↦ rfl⟩

/-- Time-reversal invariance of parabolic regularity on $[0, T] \times [a, b]$. -/
theorem contDiffParabolicOn_timeRev_iff (a b T : ℝ) (v : ℝ → ℝ → ℝ) :
    ContDiffParabolicOn a b T (fun t x ↦ v (T - t) x) ↔ ContDiffParabolicOn a b T v :=
  ⟨fun hv ↦ by simpa [sub_sub_cancel] using contDiffParabolicOn_timeRev hv,
    contDiffParabolicOn_timeRev⟩

/-- Pointwise operator identity under time reversal $w(t, x) = v(T - t, x)$. -/
theorem heatOp_timeRev (a b T : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    heatOp a b T (fun s y ↦ v (T - s) y) t x = heatAdjointOp a b T v (T - t) x := by
  rw [heatOp_def, heatAdjointOp_def, derivWithin_timeRev T (fun s ↦ v s x) t]

/-- Time-reversal equivalence for `SolvesHeatAdjointIBVP` with continuous data $f, g_R$. -/
theorem solvesHeatAdjointIBVP_iff_timeRev {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc a b))
    (hgR : ContinuousOn gR (Icc 0 T)) (v : ℝ → ℝ → ℝ) :
    SolvesHeatAdjointIBVP a b T f gR v ↔ let w : ℝ → ℝ → ℝ := fun t x ↦ v (T - t) x
      ContDiffParabolicOn a b T w ∧
        (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo a b, heatOp a b T w t x = f (T - t) x) ∧
        (∀ t ∈ Ioc 0 T, derivWithin (w t) (Icc a b) a = 0) ∧
        (∀ t ∈ Ioc 0 T, derivWithin (w t) (Icc a b) b = gR (T - t)) ∧
        (∀ x ∈ Icc a b, w 0 x = 0) := by
  dsimp only; set w : ℝ → ℝ → ℝ := fun t x ↦ v (T - t) x; have hrev_t := mapsTo_timeRev T
  have hcr : Continuous fun p : ℝ × ℝ ↦ (T - p.1, p.2) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  constructor
  · intro hv
    have hpde := hv.heatAdjointOp_eq_on_Icc hab hT hf
    have ha := hv.derivWithin_a_eq_zero_on_Icc hab.le hT
    have hb := hv.derivWithin_b_eq_on_Icc hab.le hT hgR; rw [solvesHeatAdjointIBVP_def] at hv
    refine ⟨(contDiffParabolicOn_timeRev_iff a b T v).2 hv.1, fun t ht x hx ↦ ?_,
      fun t ht ↦ ha _ (hrev_t (Ioc_subset_Icc_self ht)),
      fun t ht ↦ hb _ (hrev_t (Ioc_subset_Icc_self ht)),
      fun x hx ↦ by simpa [w] using hv.2.2.2.2 x hx⟩
    simpa [w, heatOp_timeRev] using hpde _ (hrev_t (Ioc_subset_Icc_self ht)) x
      (Ioo_subset_Icc_self hx)
  · rintro ⟨hw, hpde, ha, hb, h0⟩
    have hpde_Icc := Set.EqOn.of_subset_closure (s := Ioc 0 T ×ˢ Ioo a b)
      (t := Icc 0 T ×ˢ Icc a b) (fun p hp ↦ hpde p.1 hp.1 p.2 hp.2) hw.continuousOn_heatOp
      (hf.comp hcr.continuousOn fun p hp ↦ ⟨hrev_t hp.1, hp.2⟩)
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
      (by rw [closure_prod_eq, closure_Ioc hT.ne, closure_Ioo hab.ne])
    have ha_Icc := eqOn_derivWithin_Icc_of_Ioc hT (left_mem_Icc.2 hab.le) hw continuousOn_const ha
    have hb_Icc := eqOn_derivWithin_Icc_of_Ioc hT (right_mem_Icc.2 hab.le) hw
      (hgR.comp (continuous_const.sub continuous_id).continuousOn hrev_t) hb
    rw [solvesHeatAdjointIBVP_def]
    refine ⟨(contDiffParabolicOn_timeRev_iff a b T v).1 hw, fun t ht x hx ↦ ?_,
      fun t ht ↦ by simpa [w] using ha_Icc _ (hrev_t (Ioc_subset_Icc_self ht)),
      fun t ht ↦ by simpa [w] using hb_Icc _ (hrev_t (Ioc_subset_Icc_self ht)),
      fun x hx ↦ by simpa [w] using h0 x hx⟩
    have h1 := @hpde_Icc (T - t, x) ⟨hrev_t (Ioc_subset_Icc_self ht), Ioo_subset_Icc_self hx⟩
    dsimp only at h1; rwa [heatOp_timeRev, sub_sub_cancel] at h1

/-- Homogeneous time-reversal equivalence between `SolvesHeatAdjointIBVP` with zero source/flux
and `SolvesHeatIBVP` with zero initial/flux data. -/
theorem solvesHeatAdjointIBVP_zero_iff_timeRev {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (v : ℝ → ℝ → ℝ) :
    SolvesHeatAdjointIBVP a b T (fun _ _ ↦ 0) (fun _ ↦ 0) v ↔
      SolvesHeatIBVP a b T (fun _ ↦ 0) (fun _ ↦ 0) (fun t x ↦ v (T - t) x) := by
  rw [solvesHeatAdjointIBVP_iff_timeRev hab hT continuousOn_const continuousOn_const,
    solvesHeatIBVP_def]

/-- Classical uniqueness on $[0, T] \times [a, b]$ ($a < b$, $T > 0$) for
`SolvesHeatAdjointIBVP`. -/
theorem SolvesHeatAdjointIBVP.unique {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ} {v₁ v₂ : ℝ → ℝ → ℝ}
    (hv₁ : SolvesHeatAdjointIBVP a b T f gR v₁) (hv₂ : SolvesHeatAdjointIBVP a b T f gR v₂) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, v₁ t x = v₂ t x := by
  have hs := hv₁.sub hab hT hv₂; rw [sub_self f, sub_self gR] at hs
  have huniq := SolvesHeatIBVP.unique hab hT
    ((solvesHeatAdjointIBVP_zero_iff_timeRev hab hT _).1 hs) (SolvesHeatIBVP.zero a b T)
  exact fun t ht x hx ↦ sub_eq_zero.1 <| by
    simpa using huniq (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx

/-- Objective adjoint IBVP: $\mathcal{K}^* u^* = 0$ with homogeneous left
Neumann flux, right Neumann flux $u(\cdot, b) - \bar{u}_b$, and $u^*(T, \cdot) = 0$. -/
def SolvesHeatObjAdjoint (a b T : ℝ) (ub : ℝ → ℝ) (u uStar : ℝ → ℝ → ℝ) : Prop :=
  SolvesHeatAdjointIBVP a b T (fun _ _ ↦ 0) (fun t ↦ u t b - ub t) uStar

/-- Unfolding characterization of `SolvesHeatObjAdjoint`. -/
theorem solvesHeatObjAdjoint_def (a b T : ℝ) (ub : ℝ → ℝ) (u uStar : ℝ → ℝ → ℝ) :
    SolvesHeatObjAdjoint a b T ub u uStar ↔
      SolvesHeatAdjointIBVP a b T (fun _ _ ↦ 0) (fun t ↦ u t b - ub t) uStar := Iff.rfl

/-- Sharp energy-constraint adjoint IBVP (repaired `\label{eq:adj2}`): $\mathcal{K}^* v^* =
T^{-1} u$ with homogeneous Neumann boundary conditions and $v^*(T, \cdot) = 0$. -/
def SolvesHeatEnergyAdjoint (a b T : ℝ) (u vStar : ℝ → ℝ → ℝ) : Prop :=
  SolvesHeatAdjointIBVP a b T (fun t x ↦ T⁻¹ * u t x) (fun _ ↦ 0) vStar

/-- Unfolding characterization of `SolvesHeatEnergyAdjoint`. -/
theorem solvesHeatEnergyAdjoint_def (a b T : ℝ) (u vStar : ℝ → ℝ → ℝ) :
    SolvesHeatEnergyAdjoint a b T u vStar ↔
      SolvesHeatAdjointIBVP a b T (fun t x ↦ T⁻¹ * u t x) (fun _ ↦ 0) vStar := Iff.rfl

/-- Printed energy-constraint adjoint IBVP (`\label{eq:adj2}` omitting the $T^{-1}$ factor). -/
def SolvesHeatEnergyAdjointPrinted (a b T : ℝ) (u vStar : ℝ → ℝ → ℝ) : Prop :=
  SolvesHeatAdjointIBVP a b T u (fun _ ↦ 0) vStar

/-- Unfolding characterization of `SolvesHeatEnergyAdjointPrinted`. -/
theorem solvesHeatEnergyAdjointPrinted_def (a b T : ℝ) (u vStar : ℝ → ℝ → ℝ) :
    SolvesHeatEnergyAdjointPrinted a b T u vStar ↔
      SolvesHeatAdjointIBVP a b T u (fun _ ↦ 0) vStar := Iff.rfl

end AdjointHeatIBVP

/-! ### Section 2: Space-Time Duality Pairing and `\label{eq:adj2}` Erratum -/

section DualityPairing

private lemma intervalIntegrable_uncurry_x {a b T : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (F t) volume a b :=
  (hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦
    ⟨ht, hx⟩).intervalIntegrable_of_Icc hab

private lemma continuousOn_integral_x {a b T : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ x in a..b, F t x) (Icc 0 T) :=
  intervalIntegral.continuousOn_integral_of_continuousOn
    (hF.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩) continuousOn_const
    continuousOn_const (fun _ _ ↦ left_mem_Icc.2 hab) (fun _ _ ↦ right_mem_Icc.2 hab)

private theorem ibp_secondDerivWithin_mul {a b : ℝ} (hab : a < b) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc a b)) (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    ∫ x in a..b, iteratedDerivWithin 2 u (Icc a b) x * v x =
      derivWithin u (Icc a b) b * v b - derivWithin u (Icc a b) a * v a -
        ∫ x in a..b, derivWithin u (Icc a b) x * derivWithin v (Icc a b) x := by
  have hs := uniqueDiffOn_Icc hab
  have hd : ∀ {j : ℕ} {f : ℝ → ℝ}, ContDiffOn ℝ (j + 1 : ℕ) f (Icc a b) → ∀ x ∈ uIcc a b,
      HasDerivWithinAt (iteratedDerivWithin j f (Icc a b))
        (iteratedDerivWithin (j + 1) f (Icc a b) x) (uIcc a b) x := fun {j _} hf x hx ↦ by
    rw [uIcc_of_le hab.le] at hx ⊢; rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self j) hs x
      hx).hasDerivWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt (hd (j := 0) hv)
    (hd (j := 1) hu) ((hv.continuousOn_iteratedDerivWithin le_rfl hs).intervalIntegrable_of_Icc
      hab.le) ((hu.continuousOn_iteratedDerivWithin le_rfl hs).intervalIntegrable_of_Icc hab.le)
  simp only [Nat.reduceAdd, iteratedDerivWithin_zero, iteratedDerivWithin_one] at h
  rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, h,
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm (derivWithin v _ _) _]; ring

private lemma intervalIntegrable_of_eqOn_Ioc {T : ℝ} (hT : 0 ≤ T) {g gCont : ℝ → ℝ}
    (hgCont : ContinuousOn gCont (Icc 0 T)) (heq : ∀ t ∈ Ioc 0 T, g t = gCont t) :
    IntervalIntegrable g volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (hgCont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun t ht ↦ (heq t ht).symm) measurableSet_Ioc

/-- Fundamental space-time adjoint duality pairing for
any classical perturbation `u'` and adjoint `v` on $(0, T) \times (a, b)$ ($a < b$, $T > 0$). -/
theorem heat_duality_pairing {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {φ' gR : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u' v : ℝ → ℝ → ℝ}
    (hu' : SolvesHeatPerturbation a b T φ' u') (hv : SolvesHeatAdjointIBVP a b T f gR v) :
    (∫ t in (0 : ℝ)..T, ∫ x in a..b, u' t x * f t x) +
        (∫ t in (0 : ℝ)..T, gR t * u' t b) + (∫ t in (0 : ℝ)..T, v t a * φ' t) = 0 := by
  have hu'0 := hu'; rw [solvesHeatPerturbation_def] at hu'0
  have hpde_u' := hu'0.heatOp_eq_zero_on_Icc hab hT
  rw [solvesHeatIBVP_def] at hu'0; rw [solvesHeatAdjointIBVP_def] at hv
  have hpu' := hu'0.1; have hpv := hv.1; rw [contDiffParabolicOn_def] at hpu' hpv
  let Dt : ℝ → ℝ → ℝ := fun t x ↦ derivWithin (fun s ↦ u' s x) (Icc 0 T) t * v t x +
    u' t x * derivWithin (fun s ↦ v s x) (Icc 0 T) t
  let Sx : ℝ → ℝ → ℝ := fun t x ↦ iteratedDerivWithin 2 (u' t) (Icc a b) x * v t x -
    u' t x * iteratedDerivWithin 2 (v t) (Icc a b) x
  let Fu : ℝ → ℝ → ℝ := fun t x ↦ u' t x * heatAdjointOp a b T v t x
  have hDt_cont : ContinuousOn (Function.uncurry Dt) (Icc 0 T ×ˢ Icc a b) :=
    (hpu'.2.2.1.mul hpv.1).add (hpu'.1.mul hpv.2.2.1)
  have hFu_cont : ContinuousOn (Function.uncurry Fu) (Icc 0 T ×ˢ Icc a b) :=
    hpu'.1.mul hv.1.continuousOn_heatAdjointOp
  have hDt_t_zero : ∀ x ∈ Icc a b, ∫ t in (0 : ℝ)..T, Dt t x = 0 := fun x hx ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((hpu'.2.1 x hx).continuousOn.mul (hpv.2.1 x hx).continuousOn) (fun t ht ↦
        (((hpu'.2.1 x hx).differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).mul
          (((hpv.2.1 x hx).differentiableOn one_ne_zero t
            (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
      ((continuousOn_slice_x hx hDt_cont).intervalIntegrable_of_Icc hT.le)]
    dsimp only [Pi.mul_apply]; rw [hu'0.2.2.2.2 x hx, hv.2.2.2.2 x hx]; ring
  have hDt_double : ∫ t in (0 : ℝ)..T, ∫ x in a..b, Dt t x = 0 := by
    have hDt_int : Integrable (Function.uncurry Dt)
        ((volume.restrict (uIoc 0 T)).prod (volume.restrict (Ioc a b))) := by
      rw [uIoc_of_le hT.le, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hDt_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_of_le hab.le,
      MeasureTheory.intervalIntegral_integral_swap hDt_int,
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hDt_t_zero x (Ioc_subset_Icc_self hx)]
    simp
  have hSx_t : ∀ t ∈ Ioc 0 T,
      ∫ x in a..b, Sx t x = -(gR t * u' t b + v t a * φ' t) := fun t ht ↦ by
    have htI := Ioc_subset_Icc_self ht; dsimp only [Sx]
    have h1_c : ContinuousOn (Function.uncurry fun t x ↦
        iteratedDerivWithin 2 (u' t) (Icc a b) x * v t x) (Icc 0 T ×ˢ Icc a b) :=
      (hpu'.2.2.2.2.2.mul hpv.1).congr fun _ _ ↦ rfl
    have h2_c : ContinuousOn (Function.uncurry fun t x ↦
        u' t x * iteratedDerivWithin 2 (v t) (Icc a b) x) (Icc 0 T ×ˢ Icc a b) :=
      (hpu'.1.mul hpv.2.2.2.2.2).congr fun _ _ ↦ rfl
    rw [intervalIntegral.integral_sub (intervalIntegrable_uncurry_x hab.le h1_c htI)
        (intervalIntegrable_uncurry_x hab.le h2_c htI),
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm (u' t _) _,
      ibp_secondDerivWithin_mul hab (hpu'.2.2.2.1 t htI)
        ((hpv.2.2.2.1 t htI).of_le (by norm_num)),
      ibp_secondDerivWithin_mul hab (hpv.2.2.2.1 t htI)
        ((hpu'.2.2.2.1 t htI).of_le (by norm_num)),
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm (derivWithin (v t) _ _) _,
      hu'0.2.2.1 t ht, hu'0.2.2.2.1 t ht, hv.2.2.1 t ht, hv.2.2.2.1 t ht]; ring
  have hFu_eq : ∫ t in (0 : ℝ)..T, ∫ x in a..b, u' t x * f t x =
      ∫ t in (0 : ℝ)..T, ∫ x in a..b, Fu t x := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by dsimp [Fu]; rw [hv.2.1 t ht x hx]
  have hgR_int : IntervalIntegrable (fun t ↦ gR t * u' t b) volume 0 T :=
    intervalIntegrable_of_eqOn_Ioc hT.le
      ((continuousOn_slice_x (right_mem_Icc.2 hab.le) hpv.2.2.2.2.1).mul
        (continuousOn_slice_x (right_mem_Icc.2 hab.le) hpu'.1))
      fun t ht ↦ by simp [hv.2.2.2.1 t ht]
  have hφ'_int : IntervalIntegrable (fun t ↦ v t a * φ' t) volume 0 T :=
    intervalIntegrable_of_eqOn_Ioc hT.le
      ((continuousOn_slice_x (left_mem_Icc.2 hab.le) hpv.1).mul
        (continuousOn_slice_x (left_mem_Icc.2 hab.le) hpu'.2.2.2.2.1))
      fun t ht ↦ by simp [hu'0.2.2.1 t ht]
  have hLHS : (∫ t in (0 : ℝ)..T, ∫ x in a..b, Dt t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, Fu t x) =
      ∫ t in (0 : ℝ)..T, -(gR t * u' t b + v t a * φ' t) := by
    rw [← intervalIntegral.integral_add
        ((continuousOn_integral_x hab.le hDt_cont).intervalIntegrable_of_Icc hT.le)
        ((continuousOn_integral_x hab.le hFu_cont).intervalIntegrable_of_Icc hT.le),
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htI := Ioc_subset_Icc_self ht
    rw [← intervalIntegral.integral_add (intervalIntegrable_uncurry_x hab.le hDt_cont htI)
        (intervalIntegrable_uncurry_x hab.le hFu_cont htI), ← hSx_t t ht]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have h0 := hpde_u' t htI x (uIcc_of_le hab.le ▸ hx); rw [heatOp_def, sub_eq_zero] at h0
    dsimp only [Dt, Fu, Sx]; rw [heatAdjointOp_def, h0]; ring
  rw [hDt_double, zero_add, intervalIntegral.integral_neg,
    intervalIntegral.integral_add hgR_int hφ'_int] at hLHS
  rw [hFu_eq, hLHS]; ring

/-- Duality formula for the boundary-tracking objective:
$\int_0^T (u(t, b) - \bar{u}_b(t)) u'(t, b)\,dt = \int_0^T (-u^*(t, a)) \phi'(t)\,dt$. -/
theorem heatObjective_duality {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {ub φ' : ℝ → ℝ} {u u' uStar : ℝ → ℝ → ℝ}
    (hu' : SolvesHeatPerturbation a b T φ' u') (huStar : SolvesHeatObjAdjoint a b T ub u uStar) :
    ∫ t in (0 : ℝ)..T, (u t b - ub t) * u' t b = ∫ t in (0 : ℝ)..T, (-uStar t a) * φ' t := by
  rw [solvesHeatObjAdjoint_def] at huStar
  have hdual := heat_duality_pairing hab hT hu' huStar
  simp only [mul_zero, intervalIntegral.integral_zero, zero_add] at hdual
  simp_rw [neg_mul, intervalIntegral.integral_neg]; linarith

/-- Duality formula for time-averaged thermal energy:
$T^{-1} \int_0^T \int_a^b u(t, x) u'(t, x)\,dx\,dt = \int_0^T (-v^*(t, a)) \phi'(t)\,dt$. -/
theorem heatAvgEnergy_duality {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {φ' : ℝ → ℝ} {u u' vStar : ℝ → ℝ → ℝ}
    (hu' : SolvesHeatPerturbation a b T φ' u') (hvStar : SolvesHeatEnergyAdjoint a b T u vStar) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in a..b, u t x * u' t x =
      ∫ t in (0 : ℝ)..T, (-vStar t a) * φ' t := by
  rw [solvesHeatEnergyAdjoint_def] at hvStar
  have hdual := heat_duality_pairing hab hT hu' hvStar
  simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hdual
  simp_rw [show ∀ t : ℝ, ∫ x in a..b, u' t x * (T⁻¹ * u t x) =
      T⁻¹ * ∫ x in a..b, u t x * u' t x from fun t ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral.integral_const_mul] at hdual
  simp_rw [neg_mul, intervalIntegral.integral_neg]; linarith

/-- Relationship between the printed `\label{eq:adj2}` adjoint `vPrint` (omitting $T^{-1}$) and
the sharp `SolvesHeatEnergyAdjoint` solution: `T⁻¹ • vPrint` solves `SolvesHeatEnergyAdjoint`, and
the pairing differs from `\label{eq:dE0}` by an unwanted factor of $T$. -/
theorem heatEnergyAdjoint_printed_factor_T {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {φ' : ℝ → ℝ} {u u' vPrint : ℝ → ℝ → ℝ} (hu' : SolvesHeatPerturbation a b T φ' u')
    (hvPrint : SolvesHeatEnergyAdjointPrinted a b T u vPrint) :
    SolvesHeatEnergyAdjoint a b T u (T⁻¹ • vPrint) ∧
      ∫ t in (0 : ℝ)..T, (-vPrint t a) * φ' t =
        T * (T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x in a..b, u t x * u' t x) := by
  rw [solvesHeatEnergyAdjointPrinted_def] at hvPrint
  refine ⟨?_, ?_⟩
  · rw [solvesHeatEnergyAdjoint_def]
    have hs := hvPrint.smul T⁻¹
    rwa [show (T⁻¹ • fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ mul_zero _] at hs
  · have hdual := heat_duality_pairing hab hT hu' hvPrint
    simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hdual
    have hmul : ∫ t in (0 : ℝ)..T, ∫ x in a..b, u' t x * u t x =
        ∫ t in (0 : ℝ)..T, ∫ x in a..b, u t x * u' t x :=
      intervalIntegral.integral_congr fun _ _ ↦
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    simp_rw [neg_mul, intervalIntegral.integral_neg] at hdual ⊢
    rw [show -∫ t in (0 : ℝ)..T, vPrint t a * φ' t =
        ∫ t in (0 : ℝ)..T, ∫ x in a..b, u t x * u' t x by linarith,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

/-- Genuine-carrier counterexample showing the printed `\label{eq:adj2}` PDE (without $T^{-1}$)
violates the `\label{eq:dualE0}` duality identity on $[0, 2] \times [0, 1]$ ($T = 2 \neq 1$). -/
theorem heatEnergyAdjoint_printed_counterexample :
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let vPrint : ℝ → ℝ → ℝ := fun t _ ↦ 2 - t
    let φ' : ℝ → ℝ := reflectedHeatFlux 0 1
    let u' : ℝ → ℝ → ℝ := reflectedHeatPerturbation 0 1
    SolvesHeatIBVP 0 1 2 (fun _ ↦ 1) (fun _ ↦ 0) u ∧
      SolvesHeatPerturbation 0 1 2 φ' u' ∧ SolvesHeatEnergyAdjointPrinted 0 1 2 u vPrint ∧
      ∫ t in (0 : ℝ)..2, (-vPrint t 0) * φ' t ≠
        (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..2, ∫ x in (0 : ℝ)..1, u t x * u' t x := by
  dsimp only; set u : ℝ → ℝ → ℝ := fun _ _ ↦ 1; set vPrint : ℝ → ℝ → ℝ := fun t _ ↦ 2 - t
  set φ' : ℝ → ℝ := reflectedHeatFlux 0 1; set u' : ℝ → ℝ → ℝ := reflectedHeatPerturbation 0 1
  have hu'_sol : SolvesHeatPerturbation 0 1 2 φ' u' :=
    solvesHeatPerturbation_reflectedHeatPerturbation zero_lt_one (by norm_num)
  have hdt_v : ∀ p ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1,
      derivWithin (fun s ↦ vPrint s p.2) (Icc 0 2) p.1 = -1 := fun p hp ↦
    ((hasDerivAt_id p.1).const_sub (2 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) p.1 hp.1)
  have hdx1_v : ∀ t x : ℝ, derivWithin (vPrint t) (Icc 0 1) x = 0 := fun _ _ ↦ by simp [vPrint]
  have hdx2_v : ∀ t x : ℝ, iteratedDerivWithin 2 (vPrint t) (Icc 0 1) x = 0 := fun t x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    simp [vPrint]
  have hvPrint_sol : SolvesHeatEnergyAdjointPrinted 0 1 2 u vPrint := by
    rw [solvesHeatEnergyAdjointPrinted_def, solvesHeatAdjointIBVP_def]
    refine ⟨?_, fun t ht x hx ↦ ?_, fun t _ ↦ hdx1_v t 0, fun t _ ↦ hdx1_v t 1,
      fun _ _ ↦ by simp [vPrint]⟩
    · rw [contDiffParabolicOn_def]
      exact ⟨(continuous_const.sub continuous_fst).continuousOn,
        fun _ _ ↦ (contDiff_const.sub contDiff_id).contDiffOn,
        (continuousOn_const (c := (-1 : ℝ))).congr hdt_v, fun _ _ ↦ contDiffOn_const,
        (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ hdx1_v p.1 p.2,
        (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ hdx2_v p.1 p.2⟩
    · rw [heatAdjointOp_def, hdt_v (t, x) ⟨Ioc_subset_Icc_self ht, Ioo_subset_Icc_self hx⟩,
        hdx2_v t x]; norm_num [u]
  have hfac :=
    (heatEnergyAdjoint_printed_factor_T zero_lt_one (by norm_num) hu'_sol hvPrint_sol).2
  have hu'_par := hu'_sol; rw [solvesHeatPerturbation_def, solvesHeatIBVP_def] at hu'_par
  have hu'_cont := hu'_par.1; rw [contDiffParabolicOn_def] at hu'_cont
  have hF_pos1 : 0 < ∫ x in (0 : ℝ)..1, u' 1 x := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const
      (hu'_cont.1.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨by norm_num, hx⟩)
      (fun x _ ↦ reflectedHeatPerturbation_nonneg 0 1 1 x)
      ⟨0, left_mem_Icc.2 zero_le_one, reflectedHeatPerturbation_pos 0 1 zero_lt_one 0⟩
  have hpos_int : 0 < ∫ t in (0 : ℝ)..2, ∫ x in (0 : ℝ)..1, u t x * u' t x := by
    simpa [u] using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0 : ℝ) < 2) continuousOn_const
      (continuousOn_integral_x zero_le_one hu'_cont.1)
      (fun t _ ↦ intervalIntegral.integral_nonneg zero_le_one
        fun x _ ↦ reflectedHeatPerturbation_nonneg 0 1 t x) ⟨1, by norm_num, hF_pos1⟩
  exact ⟨solvesHeatIBVP_const 0 1 2 1, hu'_sol, hvPrint_sol,
    fun hcontra ↦ by rw [hfac] at hcontra; linarith⟩

end DualityPairing

end Papers.arxiv_2312_01929
