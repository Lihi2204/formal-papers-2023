module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Rajmane, Jayvant Patade, M. T.
   Gophane, "Existence and Uniqueness Theorems for Differential Equations with Proportional
   Delay", arXiv:2303.09543, https://arxiv.org/abs/2303.09543. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DelayDifferential.FractionalVolterra
public import Papers.arxiv_2303_09543.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Systems of Fractional Proportional-Delay Differential Equations

Formalizes Section 8 of Rajmane, Patade, and Gophane, *Existence and Uniqueness Theorems for
Differential Equations with Proportional Delay* (`arXiv:2303.09543v1`):
1. Componentwise Caputo fractional initial value problems with proportional delay
   $({}^C D_{0^+}^{\alpha_i} y_i)(t) = f_i(t, \bar{y}(t), \bar{y}(qt))$, $y_i(0) = y_{0,i}$
   ($0 < \alpha_i \le 1$, $0 < q < 1$) and equivalence with the corresponding system of fractional
   Volterra integral equations on $[0, T]$.
2. Uniform bounds, rectangle invariance, and continuity of the successive approximations
   $\bar{\phi}_k$ on $[0, \zeta]$ for
   $\zeta = \min\{a, \min_i (\Gamma(\alpha_i + 1) b_i / M)^{1 / \alpha_i}\}$.
3. Uniform convergence of $\bar{\phi}_k$ and Picard–Lindelöf existence and uniqueness on
   $[0, \zeta]$ under a two-variable Lipschitz condition (`Theorem 21`), regularized
   Riemann–Liouville differential equation satisfaction for $0 < \alpha_i < 1$, and a coupled
   two-component non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2303.09543».sysPropDelayRect`, `Papers.«arxiv-2303.09543».sysCaputoOrderLeOne`,
  `Papers.«arxiv-2303.09543».IsSysFracPropDelayIVPSolOn`,
  `Papers.«arxiv-2303.09543».IsSysFracPropDelayIntegralSolOn`,
  `Papers.«arxiv-2303.09543».isSysFracPropDelayIVPSolOn_iff_integral_Icc`: system rectangle, Caputo
  operator of order $\le 1$ (unified with `caputoDerivGeneral 1`), and fractional Volterra
  equivalence.
- `Papers.«arxiv-2303.09543».sysFracPropDelayApprox`,
  `Papers.«arxiv-2303.09543».sysFracPropDelayRadius`,
  `Papers.«arxiv-2303.09543».sysFracPropDelayApprox_continuousOn_and_bounds`,
  `Papers.«arxiv-2303.09543».existsUnique_sysFracPropDelayIntegralSolOn_of_lipschitz`,
  `Papers.«arxiv-2303.09543».isSysFracPropDelayIntegralSolOn_riemannLiouvilleDeriv`,
  `Papers.«arxiv-2303.09543».sysFracPropDelay_satisfies_thm21_hypotheses`: successive
  approximations, uniform convergence and existence/uniqueness on $[0, \zeta]$, regularized Caputo
  ODE satisfaction, and a 2-component coupled non-vacuity witness.

## Source correspondence

* `Manuscript.tex`:
  - Section 8 (System of fractional-order differential equations with proportional delay):
    `sysPropDelayRect`, `sysCaputoOrderLeOne`, `IsSysFracPropDelayIVPSolOn`,
    `IsSysFracPropDelayIntegralSolOn`, `isSysFracPropDelayIVPSolOn_iff_integral_Icc`,
    `sysFracPropDelayApprox`, `sysFracPropDelayRadius`,
    `sysFracPropDelayApprox_continuousOn_and_bounds`,
    `existsUnique_sysFracPropDelayIntegralSolOn_of_lipschitz`,
    `isSysFracPropDelayIntegralSolOn_riemannLiouvilleDeriv`,
    `sysFracPropDelay_satisfies_thm21_hypotheses`.
-/

public section

namespace Papers.arxiv_2303_09543

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 8: System of Fractional-Order Differential Equations with Proportional Delay -/

/-- The system rectangle $R = \{(t, \bar{u}, \bar{v}) \in \mathbb{R} \times \mathbb{R}^n \times
\mathbb{R}^n \mid |t| \le a,\ |u_i - y_{0,i}| \le b_i,\ |v_i - y_{0,i}| \le b_i\ \forall i\}$. -/
@[expose, nolint defsWithUnderscore]
def sysPropDelayRect {n : ℕ} (a : ℝ) (b y₀ : Fin n → ℝ) :
    Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | |p.1| ≤ a ∧ (∀ i, |p.2.1 i - y₀ i| ≤ b i) ∧ (∀ i, |p.2.2 i - y₀ i| ≤ b i)}

/-- Membership characterization for `sysPropDelayRect`. -/
@[simp, grind =] theorem mem_sysPropDelayRect_iff {n : ℕ} {a : ℝ} {b y₀ : Fin n → ℝ}
    {p : ℝ × (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ sysPropDelayRect a b y₀ ↔
      |p.1| ≤ a ∧ (∀ i, |p.2.1 i - y₀ i| ≤ b i) ∧ (∀ i, |p.2.2 i - y₀ i| ≤ b i) :=
  Iff.rfl

/-- The system rectangle `sysPropDelayRect a b y₀` is closed. -/
theorem isClosed_sysPropDelayRect {n : ℕ} (a : ℝ) (b y₀ : Fin n → ℝ) :
    IsClosed (sysPropDelayRect a b y₀) := by
  change IsClosed ({p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) | |p.1| ≤ a} ∩
    ({p | ∀ i, |p.2.1 i - y₀ i| ≤ b i} ∩ {p | ∀ i, |p.2.2 i - y₀ i| ≤ b i}))
  refine (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
    (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp
      (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).sub continuous_const))
      continuous_const
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp
      (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).sub continuous_const))
      continuous_const

/-- Left-sided Caputo fractional derivative of order $0 < \alpha \le 1$ anchored at $0$, unified
with the general $m$-th order Caputo derivative `caputoDerivGeneral 1`:
for $\alpha = 1$ this is the classical derivative $f'(t)$, and for $\alpha \ne 1$ it is
$({}^C D_{0^+}^\alpha f)(t) = (I_{0^+}^{1 - \alpha} f')(t)$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev sysCaputoOrderLeOne (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  caputoDerivGeneral 1 α f t

/-- Definitional unfolding of `sysCaputoOrderLeOne`. -/
lemma sysCaputoOrderLeOne_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    sysCaputoOrderLeOne α f t = caputoDerivGeneral 1 α f t :=
  rfl

/-- At order $\alpha = 1$, `sysCaputoOrderLeOne` reduces to `deriv`. -/
theorem sysCaputoOrderLeOne_one (f : ℝ → ℝ) (t : ℝ) :
    sysCaputoOrderLeOne 1 f t = deriv f t := by
  have h : caputoDerivGeneral 1 (1 : ℕ) f t = deriv f t :=
    (caputoDerivGeneral_self 1 f t).trans (congrFun iteratedDeriv_one t)
  rwa [Nat.cast_one] at h

/-- For $\alpha \ne 1$, `sysCaputoOrderLeOne` reduces to `MeasureTheory.caputoDeriv α 0`. -/
theorem sysCaputoOrderLeOne_of_ne_one {α : ℝ} (hα : α ≠ 1) (f : ℝ → ℝ) (t : ℝ) :
    sysCaputoOrderLeOne α f t = MeasureTheory.caputoDeriv α 0 f t :=
  caputoDerivGeneral_one_of_ne_one hα f t

/-- Predicate asserting that $\bar{\phi} : \mathbb{R} \to \mathbb{R}^n$ solves the system
regularized Caputo fractional initial value problem
$({}^C D_{0^+}^{\alpha_i} y_i)(t) = f_i(t, \bar{y}(t), \bar{y}(qt))$, $y_i(0) = y_{0,i}$ on
$I \subseteq \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsSysFracPropDelayIVPSolOn {n : ℕ} (α : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (q : ℝ) (y₀ : Fin n → ℝ)
    (I : Set ℝ) (φ : ℝ → Fin n → ℝ) : Prop :=
  0 ∈ I ∧ φ 0 = y₀ ∧ ContinuousOn φ I ∧
    ∀ t ∈ interior I, ∀ i,
      FractionalDelayDifferential.HasCaputoDerivAt (α i) 0 (fun s ↦ φ s i)
        (f t (φ t) (φ (q * t)) i) t

/-- Unfolding equivalence for `IsSysFracPropDelayIVPSolOn`. -/
lemma isSysFracPropDelayIVPSolOn_iff {n : ℕ} {α : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {q : ℝ} {y₀ : Fin n → ℝ}
    {I : Set ℝ} {φ : ℝ → Fin n → ℝ} :
    IsSysFracPropDelayIVPSolOn α f q y₀ I φ ↔
      0 ∈ I ∧ φ 0 = y₀ ∧ ContinuousOn φ I ∧
        ∀ t ∈ interior I, ∀ i,
          FractionalDelayDifferential.HasCaputoDerivAt (α i) 0 (fun s ↦ φ s i)
            (f t (φ t) (φ (q * t)) i) t :=
  Iff.rfl

/-- Bridge to the classical $C^1$ Caputo derivative: if each component $\phi_i \in C^1([0, T])$
solves the regularized Caputo fractional proportional-delay system for $0 < \alpha_i \le 1$, then
its classical Caputo derivative `sysCaputoOrderLeOne (α i) (fun s ↦ φ s i) t` equals
$f_i(t, \bar{\phi}(t), \bar{\phi}(qt))$ on $(0, T)$. -/
theorem IsSysFracPropDelayIVPSolOn.sysCaputoOrderLeOne_eq {n : ℕ} {α : Fin n → ℝ} {q T : ℝ}
    {y₀ : Fin n → ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {φ : ℝ → Fin n → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    (hφ_cd : ∀ i, ContDiffOn ℝ 1 (fun s ↦ φ s i) (Set.Icc 0 T))
    (hsol : IsSysFracPropDelayIVPSolOn α f q y₀ (Set.Icc 0 T) φ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (i : Fin n) :
    sysCaputoOrderLeOne (α i) (fun s ↦ φ s i) t = f t (φ t) (φ (q * t)) i := by
  have h1 := FractionalDelayDifferential.hasCaputoDerivAt_of_contDiffOn
    (hα i).1 (hα i).2 (hφ_cd i) ht
  have h2 := hsol.2.2.2 t ((interior_Icc (a := (0 : ℝ)) (b := T)).symm ▸ ht) i
  have heq := h1.caputoDerivRL_eq.symm.trans h2.caputoDerivRL_eq
  by_cases hαi : α i = 1
  · rw [hαi, sysCaputoOrderLeOne_one]
    simpa [hαi] using heq
  · simpa [sysCaputoOrderLeOne_of_ne_one hαi, hαi] using heq

/-- Predicate asserting that $\bar{\phi} : \mathbb{R} \to \mathbb{R}^n$ solves the system
fractional Volterra integral equation
$y_i(t) = y_{0,i} + (I_{0^+}^{\alpha_i} (x \mapsto f_i(x, \bar{y}(x), \bar{y}(qx))))(t)$
on $I \subseteq \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsSysFracPropDelayIntegralSolOn {n : ℕ} (α : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (q : ℝ) (y₀ : Fin n → ℝ)
    (I : Set ℝ) (φ : ℝ → Fin n → ℝ) : Prop :=
  0 ∈ I ∧ ContinuousOn φ I ∧
    ∀ t ∈ I, ∀ i, φ t i = y₀ i +
      MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun x ↦ f x (φ x) (φ (q * x)) i) t

/-- Unfolding equivalence for `IsSysFracPropDelayIntegralSolOn`. -/
lemma isSysFracPropDelayIntegralSolOn_iff {n : ℕ} {α : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {q : ℝ} {y₀ : Fin n → ℝ}
    {I : Set ℝ} {φ : ℝ → Fin n → ℝ} :
    IsSysFracPropDelayIntegralSolOn α f q y₀ I φ ↔
      0 ∈ I ∧ ContinuousOn φ I ∧
        ∀ t ∈ I, ∀ i, φ t i = y₀ i +
          MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun x ↦ f x (φ x) (φ (q * x)) i) t :=
  Iff.rfl

private lemma mul_mem_Icc_zero {T q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : t ∈ Set.Icc 0 T) : q * t ∈ Set.Icc 0 T :=
  ⟨mul_nonneg hq0 ht.1, (mul_le_of_le_one_left ht.1 hq1).trans ht.2⟩

private lemma continuousOn_sysPropDelay_rhs {n : ℕ} {a T q : ℝ} {b y₀ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {φ : ℝ → Fin n → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ sysPropDelayRect a b y₀)
    (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc 0 T) :=
  hf.comp (continuousOn_id.prodMk (hφ.prodMk
    (hφ.comp (continuous_const.mul continuous_id).continuousOn
      fun _ hx ↦ mul_mem_Icc_zero hq0 hq1 hx))) hφR

/-- Componentwise equivalence between the system Caputo fractional initial value problem and the
system fractional Volterra integral equation on $[0, T]$ for continuous $\bar{\phi}$ whose graph
remains in `sysPropDelayRect a b y₀`. -/
theorem isSysFracPropDelayIVPSolOn_iff_integral_Icc {n : ℕ} {α : Fin n → ℝ} {a T q : ℝ}
    {b y₀ : Fin n → ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {φ : ℝ → Fin n → ℝ}
    (hT : 0 < T) (hq0 : 0 < q) (hq1 : q < 1)
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ sysPropDelayRect a b y₀) :
    IsSysFracPropDelayIVPSolOn α f q y₀ (Set.Icc 0 T) φ ↔
      IsSysFracPropDelayIntegralSolOn α f q y₀ (Set.Icc 0 T) φ := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  by_cases hφ : ContinuousOn φ (Set.Icc 0 T)
  · have hg_cont : ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc 0 T) :=
      continuousOn_sysPropDelay_rhs hq0.le hq1.le hf hφR hφ
    have hcomp_eq : ∀ i : Fin n,
        (∀ t ∈ Set.Ioo 0 T,
          FractionalDelayDifferential.HasCaputoDerivAt (α i) 0 (fun s ↦ φ s i)
            (f t (φ t) (φ (q * t)) i) t) ↔
        (∀ t ∈ Set.Icc 0 T,
          φ t i = φ 0 i +
            MeasureTheory.riemannLiouvilleIntegral (α i) 0
              (fun x ↦ f x (φ x) (φ (q * x)) i) t) := fun i ↦
      FractionalDelayDifferential.hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral
        (hα i).1 (hα i).2 hT.le
        ((continuous_apply i).continuousOn.comp hφ (fun _ _ ↦ Set.mem_univ _))
        ((continuous_apply i).continuousOn.comp hg_cont (fun _ _ ↦ Set.mem_univ _))
    constructor
    · rintro ⟨_, hφ0, _, hode⟩
      refine ⟨h0, hφ, fun t ht i ↦ ?_⟩
      have hi := (hcomp_eq i).mp
        (fun s hs ↦ hode s ((interior_Icc (a := (0 : ℝ)) (b := T)).symm ▸ hs) i) t ht
      simpa [congrFun hφ0 i] using hi
    · rintro ⟨_, _, hint⟩
      have hφ0 : φ 0 = y₀ := by ext i; simpa using hint 0 h0 i
      refine ⟨h0, hφ0, hφ, fun t ht i ↦ ?_⟩
      rw [interior_Icc] at ht
      exact (hcomp_eq i).mpr (fun s hs ↦ by simpa [congrFun hφ0 i] using hint s hs i) t ht
  · exact ⟨fun h ↦ (hφ h.2.2.1).elim, fun h ↦ (hφ h.2.1).elim⟩

/-- Successive approximation sequence $\bar{\phi}_k$ for the system of fractional-order
proportional-delay differential equations, defined by $\phi_{0,i}(t) = y_{0,i}$ and
$\phi_{k+1,i}(t) = y_{0,i} + (I_{0^+}^{\alpha_i}(x \mapsto f_i(x, \bar{\phi}_k(x),
\bar{\phi}_k(qx))))(t)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysFracPropDelayApprox {n : ℕ} (α : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (q : ℝ) (y₀ : Fin n → ℝ) :
    ℕ → ℝ → (Fin n → ℝ)
  | 0, _ => y₀
  | k + 1, t => fun i ↦
      y₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0
        (fun x ↦ f x (sysFracPropDelayApprox α f q y₀ k x)
          (sysFracPropDelayApprox α f q y₀ k (q * x)) i) t

/-- Base step $\bar{\phi}_0(t) = \bar{y}_0$ of `sysFracPropDelayApprox`. -/
@[simp, grind =] theorem sysFracPropDelayApprox_zero {n : ℕ} (α : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (q : ℝ) (y₀ : Fin n → ℝ) (t : ℝ) :
    sysFracPropDelayApprox α f q y₀ 0 t = y₀ :=
  rfl

/-- Recursive step of `sysFracPropDelayApprox`. -/
theorem sysFracPropDelayApprox_succ {n : ℕ} (α : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (q : ℝ) (y₀ : Fin n → ℝ)
    (k : ℕ) (t : ℝ) (i : Fin n) :
    sysFracPropDelayApprox α f q y₀ (k + 1) t i =
      y₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0
        (fun x ↦ f x (sysFracPropDelayApprox α f q y₀ k x)
          (sysFracPropDelayApprox α f q y₀ k (q * x)) i) t :=
  rfl

/-- Every successive approximation satisfies $\bar{\phi}_k(0) = \bar{y}_0$. -/
@[simp, grind =] theorem sysFracPropDelayApprox_at_zero {n : ℕ} (α : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (q : ℝ) (y₀ : Fin n → ℝ) (k : ℕ) :
    sysFracPropDelayApprox α f q y₀ k 0 = y₀ := by
  cases k with
  | zero => rfl
  | succ k => ext i; simp [sysFracPropDelayApprox_succ]

/-- Existence radius $\zeta = \min\{a, \min_i (\Gamma(\alpha_i + 1) b_i / M)^{1 / \alpha_i}\}$
for the system of fractional proportional-delay equations. -/
@[nolint defsWithUnderscore]
noncomputable def sysFracPropDelayRadius {n : ℕ} (α : Fin n → ℝ) (a : ℝ) (b : Fin n → ℝ)
    (M : ℝ) : ℝ := by
  classical
  exact if h : Nonempty (Fin n) then
    min a (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h)
      fun i ↦ (Real.Gamma (α i + 1) * b i / M) ^ (1 / α i))
  else a

private lemma sysFracPropDelayRadius_pos {n : ℕ} {α : Fin n → ℝ} {a : ℝ} {b : Fin n → ℝ}
    {M : ℝ} (ha : 0 < a) (hb : ∀ i, 0 < b i) (hM : 0 < M) (hα : ∀ i, 0 < α i) :
    0 < sysFracPropDelayRadius α a b M := by
  classical
  by_cases h : Nonempty (Fin n) <;> simp only [sysFracPropDelayRadius, h, ↓reduceDIte]
  · refine lt_min ha ((Finset.lt_inf'_iff _).mpr fun i _ ↦ Real.rpow_pos_of_pos
      (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [hα i])) (hb i)) hM) _)
  · exact ha

private lemma sysFracPropDelayRadius_le_left {n : ℕ} (α : Fin n → ℝ) (a : ℝ) (b : Fin n → ℝ)
    (M : ℝ) : sysFracPropDelayRadius α a b M ≤ a := by
  classical
  by_cases h : Nonempty (Fin n) <;> simp [sysFracPropDelayRadius, h]

private lemma sysFracPropDelayRadius_bound_comp {n : ℕ} {α : Fin n → ℝ} {a : ℝ} {b : Fin n → ℝ}
    {M : ℝ} (ha : 0 < a) (hb : ∀ i, 0 < b i) (hM : 0 < M) (hα : ∀ i, 0 < α i) (i : Fin n) :
    M * (sysFracPropDelayRadius α a b M) ^ (α i) / Real.Gamma (α i + 1) ≤ b i := by
  classical
  have hζ_nn : 0 ≤ sysFracPropDelayRadius α a b M := (sysFracPropDelayRadius_pos ha hb hM hα).le
  have hζ_le : sysFracPropDelayRadius α a b M ≤ (Real.Gamma (α i + 1) * b i / M) ^ (1 / α i) := by
    simp only [sysFracPropDelayRadius, show Nonempty (Fin n) from ⟨i⟩, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hG : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα i])
  have hpow : (sysFracPropDelayRadius α a b M) ^ (α i) ≤ Real.Gamma (α i + 1) * b i / M := by
    calc (sysFracPropDelayRadius α a b M) ^ (α i)
        ≤ ((Real.Gamma (α i + 1) * b i / M) ^ (1 / α i)) ^ (α i) :=
          Real.rpow_le_rpow hζ_nn hζ_le (hα i).le
      _ = Real.Gamma (α i + 1) * b i / M := by
          rw [one_div]
          exact Real.rpow_inv_rpow (div_nonneg (mul_nonneg hG.le (hb i).le) hM.le) (hα i).ne'
  rw [div_le_iff₀ hG]
  calc M * (sysFracPropDelayRadius α a b M) ^ (α i)
      ≤ M * (Real.Gamma (α i + 1) * b i / M) := mul_le_mul_of_nonneg_left hpow hM.le
    _ = b i * Real.Gamma (α i + 1) := by field_simp [hM.ne']

/-- Continuity, rectangle invariance, componentwise fractional power bounds, and the system
sum norm bound for the successive approximations $\bar{\phi}_k$ on $[0, \zeta]$. -/
theorem sysFracPropDelayApprox_continuousOn_and_bounds {n : ℕ} {α : Fin n → ℝ} {a : ℝ}
    {b y₀ : Fin n → ℝ} {M q : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : 0 < a) (hb : ∀ i, 0 < b i) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hα : ∀ i, 0 < α i)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hM_bound : ∀ p ∈ sysPropDelayRect a b y₀, ‖f p.1 p.2.1 p.2.2‖ ≤ M) (k : ℕ) :
    let ζ := sysFracPropDelayRadius α a b M
    ContinuousOn (sysFracPropDelayApprox α f q y₀ k) (Set.Icc 0 ζ) ∧
      (∀ t ∈ Set.Icc 0 ζ,
        (t, sysFracPropDelayApprox α f q y₀ k t, sysFracPropDelayApprox α f q y₀ k (q * t)) ∈
          sysPropDelayRect a b y₀) ∧
      (∀ t ∈ Set.Icc 0 ζ, ∀ i,
        |sysFracPropDelayApprox α f q y₀ k t i - y₀ i| ≤
          M * t ^ (α i) / Real.Gamma (α i + 1)) ∧
      (∀ t ∈ Set.Icc 0 ζ,
        ‖sysFracPropDelayApprox α f q y₀ k t - y₀‖ ≤
          M * ∑ i : Fin n, t ^ (α i) / Real.Gamma (α i + 1)) ∧
      (∀ t ∈ Set.Icc 0 ζ,
        ‖sysFracPropDelayApprox α f q y₀ k (q * t) - y₀‖ ≤
          M * ∑ i : Fin n, t ^ (α i) / Real.Gamma (α i + 1)) := by
  dsimp only
  set ζ := sysFracPropDelayRadius α a b M
  have hζ : 0 < ζ := sysFracPropDelayRadius_pos ha hb hM hα
  have hζ_a : ζ ≤ a := sysFracPropDelayRadius_le_left α a b M
  have hterm_nn : ∀ (t : ℝ), 0 ≤ t → ∀ j : Fin n, 0 ≤ t ^ (α j) / Real.Gamma (α j + 1) :=
    fun t ht j ↦ div_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos (by linarith [hα j])).le
  have hsum_bound_of_comp : ∀ (w : ℝ → Fin n → ℝ),
      (∀ t ∈ Set.Icc 0 ζ, ∀ i, |w t i - y₀ i| ≤ M * t ^ (α i) / Real.Gamma (α i + 1)) →
      (∀ t ∈ Set.Icc 0 ζ, ‖w t - y₀‖ ≤ M * ∑ i : Fin n, t ^ (α i) / Real.Gamma (α i + 1)) ∧
      (∀ t ∈ Set.Icc 0 ζ,
        ‖w (q * t) - y₀‖ ≤ M * ∑ i : Fin n, t ^ (α i) / Real.Gamma (α i + 1)) := by
    intro w hw
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [pi_norm_le_iff_of_nonneg
        (mul_nonneg hM.le (Finset.sum_nonneg fun i _ ↦ hterm_nn t ht.1 i))]
      intro i; dsimp only [Pi.sub_apply]
      refine (hw t ht i).trans ?_; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hterm_nn t ht.1 j) (Finset.mem_univ i)) hM.le
    · rw [pi_norm_le_iff_of_nonneg
        (mul_nonneg hM.le (Finset.sum_nonneg fun i _ ↦ hterm_nn t ht.1 i))]
      intro i; dsimp only [Pi.sub_apply]
      refine (hw (q * t) (mul_mem_Icc_zero hq0.le hq1.le ht) i).trans ?_; rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg hq0.le ht.1) (mul_le_of_le_one_left ht.1 hq1.le) (hα i).le)
        (Real.Gamma_pos_of_pos (by linarith [hα i])).le).trans
        (Finset.single_le_sum (fun j _ ↦ hterm_nn t ht.1 j) (Finset.mem_univ i))) hM.le
  induction k with
  | zero =>
    have hcomp0 : ∀ t ∈ Set.Icc 0 ζ, ∀ i,
        |sysFracPropDelayApprox α f q y₀ 0 t i - y₀ i| ≤ M * t ^ (α i) / Real.Gamma (α i + 1) := by
      intro t ht i; simp only [sysFracPropDelayApprox_zero, sub_self, abs_zero]
      exact div_nonneg (mul_nonneg hM.le (Real.rpow_nonneg ht.1 _))
        (Real.Gamma_pos_of_pos (by linarith [hα i])).le
    obtain ⟨hs1, hs2⟩ := hsum_bound_of_comp _ hcomp0
    exact ⟨continuousOn_const, fun t ht ↦ ⟨(abs_of_nonneg ht.1).trans_le (ht.2.trans hζ_a),
      fun i ↦ by simp [(hb i).le], fun i ↦ by simp [(hb i).le]⟩, hcomp0, hs1, hs2⟩
  | succ k ih =>
    obtain ⟨hk_cont, hk_rect, _, _, _⟩ := ih
    have hg_cont := continuousOn_sysPropDelay_rhs hq0.le hq1.le hf hk_rect hk_cont
    have hcomp_succ : ∀ t ∈ Set.Icc 0 ζ, ∀ i,
        |sysFracPropDelayApprox α f q y₀ (k + 1) t i - y₀ i| ≤
          M * t ^ (α i) / Real.Gamma (α i + 1) := by
      intro t ht i
      rw [sysFracPropDelayApprox_succ, add_sub_cancel_left]
      have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le
        (f := fun x ↦ f x (sysFracPropDelayApprox α f q y₀ k x)
          (sysFracPropDelayApprox α f q y₀ k (q * x)) i)
        (a := 0) (x := t) (M := M) (hα i) ht.1 fun x hx ↦ ?_
      · simpa [Real.norm_eq_abs, sub_zero] using hnorm
      · rw [Real.norm_eq_abs]
        exact (norm_le_pi_norm _ i).trans (hM_bound _ (hk_rect x ⟨hx.1.le, hx.2.le.trans ht.2⟩))
    obtain ⟨hs1, hs2⟩ := hsum_bound_of_comp _ hcomp_succ
    have hcont_succ : ContinuousOn (sysFracPropDelayApprox α f q y₀ (k + 1)) (Set.Icc 0 ζ) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_const.add
        (MeasureTheory.continuousOn_riemannLiouvilleIntegral (hα i) hζ.le
          ((continuous_apply i).continuousOn.comp hg_cont (fun _ _ ↦ Set.mem_univ _)))
    have hstep_b : ∀ s ∈ Set.Icc 0 ζ, ∀ i,
        |sysFracPropDelayApprox α f q y₀ (k + 1) s i - y₀ i| ≤ b i := fun s hs i ↦
      (hcomp_succ s hs i).trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 (hα i).le) hM.le)
        (Real.Gamma_pos_of_pos (by linarith [hα i])).le).trans
        (sysFracPropDelayRadius_bound_comp ha hb hM hα i))
    refine ⟨hcont_succ, fun t ht ↦ ⟨(abs_of_nonneg ht.1).trans_le (ht.2.trans hζ_a),
      hstep_b t ht, hstep_b (q * t) (mul_mem_Icc_zero hq0.le hq1.le ht)⟩, hcomp_succ, hs1, hs2⟩

private lemma gamma_le_two_mul_gamma_of_le {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ 2 * Real.Gamma y := by
  have hconv := Real.convexOn_Gamma
  have h1_mem : (1 : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr zero_lt_one
  have h2_mem : (2 : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr zero_lt_two
  have h_le_one : ∀ z ∈ Set.Icc (1 : ℝ) 2, Real.Gamma z ≤ 1 := by
    intro z hz
    have hle := hconv.2 h1_mem h2_mem
      (show (0 : ℝ) ≤ 2 - z by linarith [hz.2])
      (show (0 : ℝ) ≤ z - 1 by linarith [hz.1]) (by ring)
    rw [show (2 - z) • (1 : ℝ) + (z - 1) • (2 : ℝ) = z by simp only [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hle; linarith
  have h_ge_one : ∀ z : ℝ, 2 ≤ z → 1 ≤ Real.Gamma z := by
    intro z hz
    rcases eq_or_lt_of_le hz with rfl | hgt
    · rw [Real.Gamma_two]
    · have hsl := hconv.slope_mono_adjacent h1_mem (Set.mem_Ioi.mpr (by linarith : 0 < z))
        (by norm_num : (1 : ℝ) < 2) hgt
      rw [Real.Gamma_one, Real.Gamma_two, sub_self, zero_div] at hsl
      have hmul := mul_nonneg hsl (sub_nonneg.mpr hz)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul; linarith
  rcases le_or_gt 2 x with hx2 | hx2
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · linarith [Real.Gamma_pos_of_pos (by linarith : 0 < x)]
    · have hsl := hconv.slope_mono_adjacent h1_mem (Set.mem_Ioi.mpr (by linarith : 0 < y))
        (by linarith : (1 : ℝ) < x) hlt
      rw [Real.Gamma_one] at hsl
      have h0 : 0 ≤ (Real.Gamma x - 1) / (x - 1) :=
        div_nonneg (by linarith [h_ge_one x hx2]) (by linarith)
      have hmul := mul_nonneg (h0.trans hsl) (sub_nonneg.mpr hxy)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
      linarith [Real.Gamma_pos_of_pos (by linarith : 0 < y)]
  · have hy_half : 1 / 2 ≤ Real.Gamma y := by
      rcases le_or_gt 2 y with hy2 | hy2
      · linarith [h_ge_one y hy2]
      · have h1 := h_ge_one (y + 1) (by linarith)
        rw [Real.Gamma_add_one (by linarith)] at h1
        have hGy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
        nlinarith
    linarith [h_le_one x ⟨hx1, hx2.le⟩]

private lemma riemannLiouvilleIntegral_rpow_step_le {αi α_min ζ C t : ℝ} {d : ℝ → ℝ}
    (hαi0 : 0 < αi) (hαi1 : αi ≤ 1) (hαm0 : 0 < α_min) (hαm_le : α_min ≤ αi)
    (ht0 : 0 ≤ t) (htζ : t ≤ ζ) (hC : 0 ≤ C) {k : ℕ}
    (hd_cont : ContinuousOn d (Set.Icc 0 t))
    (hd_le : ∀ x ∈ Set.Ioo 0 t, |d x| ≤ C * x ^ ((k : ℝ) * α_min)) :
    |MeasureTheory.riemannLiouvilleIntegral αi 0 d t| ≤
      C * Real.Gamma ((k : ℝ) * α_min + 1) * (2 * max 1 ζ) *
        t ^ (((k + 1 : ℕ) : ℝ) * α_min) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * α_min + 1) := by
  have hk_nn : 0 ≤ (k : ℝ) * α_min := mul_nonneg (Nat.cast_nonneg k) hαm0.le
  have hmono := MeasureTheory.riemannLiouvilleIntegral_mono_on hαi0
    (hd_cont.abs.riemannLiouvilleIntegrable hαi0)
    ((ContinuousOn.riemannLiouvilleIntegrable hαi0
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hk_nn).mono
        (Set.Icc_subset_Icc_right le_rfl))).smul C) hd_le
  have habs_eq : (∫ x in Set.Ioo 0 t, |((t - x) ^ (αi - 1) / Real.Gamma αi) • d x|) =
      MeasureTheory.riemannLiouvilleIntegral αi 0 (fun x ↦ |d x|) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [smul_eq_mul, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _),
      abs_of_pos (Real.Gamma_pos_of_pos hαi0), smul_eq_mul]
  have hrl : |MeasureTheory.riemannLiouvilleIntegral αi 0 d t| ≤
      C * (Real.Gamma ((k : ℝ) * α_min + 1) / Real.Gamma ((k : ℝ) * α_min + αi + 1)) *
        t ^ ((k : ℝ) * α_min + αi) := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    calc |∫ x in Set.Ioo 0 t, ((t - x) ^ (αi - 1) / Real.Gamma αi) • d x|
        ≤ ∫ x in Set.Ioo 0 t, |((t - x) ^ (αi - 1) / Real.Gamma αi) • d x| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ = MeasureTheory.riemannLiouvilleIntegral αi 0 (fun x ↦ |d x|) t := habs_eq
      _ ≤ MeasureTheory.riemannLiouvilleIntegral αi 0
            (C • fun x : ℝ ↦ x ^ ((k : ℝ) * α_min)) t := hmono
      _ = C * MeasureTheory.riemannLiouvilleIntegral αi 0
            (fun x : ℝ ↦ x ^ ((k : ℝ) * α_min)) t := by
          rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      _ = _ := by rw [riemannLiouvilleIntegral_rpow_zero_of_nonneg hαi0 hk_nn ht0]; ring
  have hG_le := gamma_le_two_mul_gamma_of_le
    (by push_cast; nlinarith : 1 ≤ ((k + 1 : ℕ) : ℝ) * α_min + 1)
    (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) * α_min + 1 ≤ (k : ℝ) * α_min + αi + 1)
  have hG1 : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * α_min + 1) :=
    Real.Gamma_pos_of_pos (by push_cast; nlinarith)
  have hG2 : 0 < Real.Gamma ((k : ℝ) * α_min + αi + 1) := Real.Gamma_pos_of_pos (by linarith)
  have ht_pow : t ^ ((k : ℝ) * α_min + αi) ≤ max 1 ζ * t ^ (((k + 1 : ℕ) : ℝ) * α_min) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by push_cast; nlinarith), mul_zero]
    · rw [show (k : ℝ) * α_min + αi = ((k + 1 : ℕ) : ℝ) * α_min + (αi - α_min) by push_cast; ring,
        Real.rpow_add ht_pos, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0 _)
      exact (Real.rpow_le_rpow ht0 (htζ.trans (le_max_right 1 ζ)) (sub_nonneg.mpr hαm_le)).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 ζ) (by linarith)).trans_eq
          (Real.rpow_one _))
  have hbridge : t ^ ((k : ℝ) * α_min + αi) / Real.Gamma ((k : ℝ) * α_min + αi + 1) ≤
      (2 * max 1 ζ) * t ^ (((k + 1 : ℕ) : ℝ) * α_min) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * α_min + 1) := by
    rw [div_le_div_iff₀ hG2 hG1]
    calc t ^ ((k : ℝ) * α_min + αi) * Real.Gamma (((k + 1 : ℕ) : ℝ) * α_min + 1)
        ≤ (max 1 ζ * t ^ (((k + 1 : ℕ) : ℝ) * α_min)) *
            (2 * Real.Gamma ((k : ℝ) * α_min + αi + 1)) :=
          mul_le_mul ht_pow hG_le hG1.le (mul_nonneg (by positivity) (Real.rpow_nonneg ht0 _))
      _ = (2 * max 1 ζ) * t ^ (((k + 1 : ℕ) : ℝ) * α_min) *
            Real.Gamma ((k : ℝ) * α_min + αi + 1) := by ring
  refine hrl.trans ?_
  calc C * (Real.Gamma ((k : ℝ) * α_min + 1) / Real.Gamma ((k : ℝ) * α_min + αi + 1)) *
        t ^ ((k : ℝ) * α_min + αi)
      = C * Real.Gamma ((k : ℝ) * α_min + 1) *
          (t ^ ((k : ℝ) * α_min + αi) / Real.Gamma ((k : ℝ) * α_min + αi + 1)) := by ring
    _ ≤ C * Real.Gamma ((k : ℝ) * α_min + 1) *
          ((2 * max 1 ζ) * t ^ (((k + 1 : ℕ) : ℝ) * α_min) /
            Real.Gamma (((k + 1 : ℕ) : ℝ) * α_min + 1)) :=
        mul_le_mul_of_nonneg_left hbridge (mul_nonneg hC (Real.Gamma_pos_of_pos (by linarith)).le)
    _ = _ := by ring

private lemma sysFracPropDelay_op_lip_step {n : ℕ} {α : Fin n → ℝ} {a : ℝ}
    {b y₀ : Fin n → ℝ} {q L₁ L₂ α_min ζ C : ℝ} {k : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u v : ℝ → Fin n → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hC : 0 ≤ C)
    (hαm0 : 0 < α_min) (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (hαm_le : ∀ i, α_min ≤ α i)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ sysPropDelayRect a b y₀ → (t, u₂, v₂) ∈ sysPropDelayRect a b y₀ →
        ‖f t u₁ v₁ - f t u₂ v₂‖ ≤ L₁ * ‖u₁ - u₂‖ + L₂ * ‖v₁ - v₂‖)
    (hu_cont : ContinuousOn u (Set.Icc 0 ζ))
    (huR : ∀ t ∈ Set.Icc 0 ζ, (t, u t, u (q * t)) ∈ sysPropDelayRect a b y₀)
    (hv_cont : ContinuousOn v (Set.Icc 0 ζ))
    (hvR : ∀ t ∈ Set.Icc 0 ζ, (t, v t, v (q * t)) ∈ sysPropDelayRect a b y₀)
    (huv : ∀ t ∈ Set.Icc 0 ζ, ‖u t - v t‖ ≤ C * t ^ ((k : ℝ) * α_min))
    {t : ℝ} (ht : t ∈ Set.Icc 0 ζ) (i : Fin n) :
    |MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun x ↦ f x (u x) (u (q * x)) i) t -
      MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun x ↦ f x (v x) (v (q * x)) i) t| ≤
      (C * Real.Gamma ((k : ℝ) * α_min + 1)) * (L₁ + L₂) * (2 * max 1 ζ) *
        t ^ (((k + 1 : ℕ) : ℝ) * α_min) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * α_min + 1) := by
  let gu : ℝ → ℝ := fun x ↦ f x (u x) (u (q * x)) i
  let gv : ℝ → ℝ := fun x ↦ f x (v x) (v (q * x)) i
  have hgu_cont : ContinuousOn gu (Set.Icc 0 ζ) :=
    (continuous_apply i).continuousOn.comp
      (continuousOn_sysPropDelay_rhs hq0.le hq1.le hf huR hu_cont) (fun _ _ ↦ Set.mem_univ _)
  have hgv_cont : ContinuousOn gv (Set.Icc 0 ζ) :=
    (continuous_apply i).continuousOn.comp
      (continuousOn_sysPropDelay_rhs hq0.le hq1.le hf hvR hv_cont) (fun _ _ ↦ Set.mem_univ _)
  rw [← MeasureTheory.riemannLiouvilleIntegral_sub
    ((hgu_cont.mono (Set.Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable (hα i).1)
    ((hgv_cont.mono (Set.Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable (hα i).1)]
  have hrl := riemannLiouvilleIntegral_rpow_step_le (C := C * (L₁ + L₂)) (hα i).1 (hα i).2 hαm0
    (hαm_le i) ht.1 ht.2 (mul_nonneg hC (by positivity)) (k := k)
    ((hgu_cont.sub hgv_cont).mono (Set.Icc_subset_Icc_right ht.2)) fun x hx ↦ ?_
  · refine hrl.trans_eq ?_; ring
  · have hxI : x ∈ Set.Icc 0 ζ := ⟨hx.1.le, hx.2.le.trans ht.2⟩
    have hqxI : q * x ∈ Set.Icc 0 ζ := mul_mem_Icc_zero hq0.le hq1.le hxI
    have ih_qx : ‖u (q * x) - v (q * x)‖ ≤ C * x ^ ((k : ℝ) * α_min) :=
      (huv (q * x) hqxI).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg hq0.le hx.1.le)
          (mul_le_of_le_one_left hx.1.le hq1.le) (mul_nonneg (Nat.cast_nonneg k) hαm0.le)) hC)
    calc |gu x - gv x|
        ≤ ‖f x (u x) (u (q * x)) - f x (v x) (v (q * x))‖ :=
          norm_le_pi_norm (f x (u x) (u (q * x)) - f x (v x) (v (q * x))) i
      _ ≤ L₁ * ‖u x - v x‖ + L₂ * ‖u (q * x) - v (q * x)‖ :=
          hLip x _ _ _ _ (huR x hxI) (hvR x hxI)
      _ ≤ L₁ * (C * x ^ ((k : ℝ) * α_min)) + L₂ * (C * x ^ ((k : ℝ) * α_min)) := by
          have := huv x hxI; gcongr
      _ = C * (L₁ + L₂) * x ^ ((k : ℝ) * α_min) := by ring

private lemma tendstoUniformlyOn_tsum_of_norm_le {α : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set α} {u : ℕ → α → E} {bound : ℕ → ℝ}
    (y₀ : α → E) (hsum : Summable bound) (hb : ∀ m : ℕ, ∀ x ∈ s, ‖u m x‖ ≤ bound m) :
    TendstoUniformlyOn (fun k x ↦ y₀ x + ∑ m ∈ Finset.range k, u m x)
      (fun x ↦ y₀ x + ∑' m : ℕ, u m x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ ∑' m : ℕ, bound (m + k)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (∑' m : ℕ, bound m) - ∑ m ∈ Finset.range k, bound m)
        atTop (𝓝 ((∑' m : ℕ, bound m) - ∑' m : ℕ, bound m)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim.congr fun k ↦ by linarith [hsum.sum_add_tsum_nat_add k]
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk x hx
  have hux : Summable (fun m ↦ u m x) := Summable.of_norm_bounded hsum fun m ↦ hb m x hx
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← hux.sum_add_tsum_nat_add k, add_sub_cancel_left]
  have hsub : Summable (fun m ↦ u (m + k) x) :=
    (hsum.comp_injective (add_left_injective k)).of_norm_bounded fun m ↦ hb (m + k) x hx
  exact (norm_tsum_le_tsum_norm hsub.norm).trans_lt
    ((hsub.norm.tsum_le_tsum (fun m ↦ hb (m + k) x hx)
      (hsum.comp_injective (add_left_injective k))).trans_lt hk)

private lemma tendsto_riemannLiouvilleIntegral_of_uniform_lip {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t L : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hL : 0 ≤ L)
    {g : ℝ → E} {gk : ℕ → ℝ → E}
    (hg : ContinuousOn g (Set.Icc 0 t)) (hgk : ∀ k, ContinuousOn (gk k) (Set.Icc 0 t))
    (hlip : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ Set.Ioo 0 t, ‖gk k x - g x‖ ≤ L * ε) :
    Tendsto (fun k ↦ MeasureTheory.riemannLiouvilleIntegral α 0 (gk k) t)
      atTop (𝓝 (MeasureTheory.riemannLiouvilleIntegral α 0 g t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := L * (t ^ α / Real.Gamma (α + 1)) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hL
    (div_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos (by linarith)).le)) zero_lt_one
  filter_upwards [hlip (ε / K) (div_pos hε hK)] with k hk
  rw [dist_eq_norm, ← MeasureTheory.riemannLiouvilleIntegral_sub
    ((hgk k).riemannLiouvilleIntegrable hα) (hg.riemannLiouvilleIntegrable hα)]
  have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le
    (f := fun x ↦ gk k x - g x) (a := 0) (x := t) (M := L * (ε / K)) hα ht hk
  rw [sub_zero] at hnorm
  calc ‖MeasureTheory.riemannLiouvilleIntegral α 0 (gk k - g) t‖
      ≤ L * (ε / K) * t ^ α / Real.Gamma (α + 1) := hnorm
    _ = (L * (t ^ α / Real.Gamma (α + 1))) / K * ε := by ring
    _ < 1 * ε := by gcongr; rw [div_lt_one hK]; dsimp only [K]; linarith
    _ = ε := one_mul ε

private lemma sysFracPropDelay_seq_diff_bound {n : ℕ} {α : Fin n → ℝ} {a : ℝ}
    {b y₀ : Fin n → ℝ} {q L₁ L₂ α_min ζ C₀ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u v : ℕ → ℝ → Fin n → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hC₀ : 0 ≤ C₀)
    (hαm0 : 0 < α_min) (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (hαm_le : ∀ i, α_min ≤ α i)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ sysPropDelayRect a b y₀ → (t, u₂, v₂) ∈ sysPropDelayRect a b y₀ →
        ‖f t u₁ v₁ - f t u₂ v₂‖ ≤ L₁ * ‖u₁ - u₂‖ + L₂ * ‖v₁ - v₂‖)
    (hu_cont : ∀ k, ContinuousOn (u k) (Set.Icc 0 ζ))
    (huR : ∀ k, ∀ t ∈ Set.Icc 0 ζ, (t, u k t, u k (q * t)) ∈ sysPropDelayRect a b y₀)
    (hu_rec : ∀ k, ∀ t ∈ Set.Icc 0 ζ, ∀ i, u (k + 1) t i = y₀ i +
      MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun x ↦ f x (u k x) (u k (q * x)) i) t)
    (hv_cont : ∀ k, ContinuousOn (v k) (Set.Icc 0 ζ))
    (hvR : ∀ k, ∀ t ∈ Set.Icc 0 ζ, (t, v k t, v k (q * t)) ∈ sysPropDelayRect a b y₀)
    (hv_rec : ∀ k, ∀ t ∈ Set.Icc 0 ζ, ∀ i, v (k + 1) t i = y₀ i +
      MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun x ↦ f x (v k x) (v k (q * x)) i) t)
    (h0_le : ∀ t ∈ Set.Icc 0 ζ, ‖u 0 t - v 0 t‖ ≤ C₀)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 ζ) :
    ‖u k t - v k t‖ ≤
      C₀ * (2 * (L₁ + L₂) * max 1 ζ) ^ k * t ^ ((k : ℝ) * α_min) /
        Real.Gamma ((k : ℝ) * α_min + 1) := by
  induction k generalizing t with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, Real.rpow_zero, zero_add,
      Real.Gamma_one, div_one]
    exact h0_le t ht
  | succ k ih =>
    let Ck : ℝ := C₀ * (2 * (L₁ + L₂) * max 1 ζ) ^ k / Real.Gamma ((k : ℝ) * α_min + 1)
    have hGk : 0 < Real.Gamma ((k : ℝ) * α_min + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * α_min + 1) := by
      push_cast; exact Real.Gamma_pos_of_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    rw [pi_norm_le_iff_of_nonneg
      (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.1 _)) hG.le)]
    intro i; dsimp only [Pi.sub_apply]
    rw [hu_rec k t ht i, hv_rec k t ht i, add_sub_add_left_eq_sub]
    refine (sysFracPropDelay_op_lip_step (C := Ck) hq0 hq1 hL₁ hL₂
      (div_nonneg (by positivity) hGk.le) hαm0 hα hαm_le hf hLip
      (hu_cont k) (huR k) (hv_cont k) (hvR k)
      (fun x hxI ↦ by have := ih hxI; rwa [div_mul_eq_mul_div]) ht i).trans_eq ?_
    rw [div_mul_cancel₀ _ hGk.ne', pow_succ]; ring

private lemma rpow_alpha_mul_div_gamma_le {C L α_min ζ t : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hα : 0 < α_min) (ht0 : 0 ≤ t) (htζ : t ≤ ζ) (k : ℕ) :
    C * L ^ k * t ^ ((k : ℝ) * α_min) / Real.Gamma ((k : ℝ) * α_min + 1) ≤
      C * ((L * (max 1 ζ) ^ α_min) ^ k / Real.Gamma (α_min * (k : ℝ) + 1)) := by
  have hG : 0 < Real.Gamma (α_min * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : t ^ (α_min * (k : ℝ)) ≤ ((max 1 ζ) ^ α_min) ^ k := by
    have ht_le : t ^ (α_min * (k : ℝ)) ≤ (max 1 ζ) ^ (α_min * (k : ℝ)) :=
      Real.rpow_le_rpow ht0 (htζ.trans (le_max_right 1 ζ)) (by positivity)
    rwa [Real.rpow_mul (by positivity : (0 : ℝ) ≤ max 1 ζ), Real.rpow_natCast] at ht_le
  rw [mul_comm (k : ℝ) α_min, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hG.le
  calc C * L ^ k * t ^ (α_min * (k : ℝ))
      ≤ C * L ^ k * ((max 1 ζ) ^ α_min) ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C * (L * (max 1 ζ) ^ α_min) ^ k := by rw [mul_assoc, ← mul_pow]

/-- **Picard–Lindelöf Existence and Uniqueness Theorem for Systems of Fractional Proportional-Delay
Equations**: under continuity, boundedness by $M$, and two-variable Lipschitz continuity on
$R = \{|t| \le a,\ |u_i - y_{0,i}| \le b_i,\ |v_i - y_{0,i}| \le b_i\}$, the fractional
successive approximations converge uniformly on $[0, \zeta]$
($\zeta = \min\{a, \min_i (\Gamma(\alpha_i + 1) b_i / M)^{1 / \alpha_i}\}$) to a unique continuous
solution $\bar{\phi}$ of the system fractional Volterra integral equation on $[0, \zeta]$ whose
graph remains in $R$. -/
theorem existsUnique_sysFracPropDelayIntegralSolOn_of_lipschitz {n : ℕ} {α : Fin n → ℝ}
    {a : ℝ} {b y₀ : Fin n → ℝ} {M q L₁ L₂ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : 0 < a) (hb : ∀ i, 0 < b i) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hM_bound : ∀ p ∈ sysPropDelayRect a b y₀, ‖f p.1 p.2.1 p.2.2‖ ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ sysPropDelayRect a b y₀ → (t, u₂, v₂) ∈ sysPropDelayRect a b y₀ →
        ‖f t u₁ v₁ - f t u₂ v₂‖ ≤ L₁ * ‖u₁ - u₂‖ + L₂ * ‖v₁ - v₂‖) :
    let ζ := sysFracPropDelayRadius α a b M
    ∃ φ : ℝ → Fin n → ℝ,
      TendstoUniformlyOn (sysFracPropDelayApprox α f q y₀) φ atTop (Set.Icc 0 ζ) ∧
      IsSysFracPropDelayIntegralSolOn α f q y₀ (Set.Icc 0 ζ) φ ∧
      (∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ (q * t)) ∈ sysPropDelayRect a b y₀) ∧
      ∀ ψ : ℝ → Fin n → ℝ,
        IsSysFracPropDelayIntegralSolOn α f q y₀ (Set.Icc 0 ζ) ψ →
        (∀ t ∈ Set.Icc 0 ζ, (t, ψ t, ψ (q * t)) ∈ sysPropDelayRect a b y₀) →
        Set.EqOn ψ φ (Set.Icc 0 ζ) := by
  dsimp only
  set ζ := sysFracPropDelayRadius α a b M
  have hζ : 0 < ζ := sysFracPropDelayRadius_pos ha hb hM (fun i ↦ (hα i).1)
  have hζ_a : ζ ≤ a := sysFracPropDelayRadius_le_left α a b M
  have h0 : (0 : ℝ) ∈ Set.Icc 0 ζ := ⟨le_rfl, hζ.le⟩
  by_cases hne : Nonempty (Fin n)
  · set α_min := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) α
    have hα_min_pos : 0 < α_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ (hα i).1
    have hα_min_le : ∀ i, α_min ≤ α i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    have h2 := fun k ↦ sysFracPropDelayApprox_continuousOn_and_bounds (α := α) (f := f) (q := q)
      (y₀ := y₀) ha hb hM hq0 hq1 (fun i ↦ (hα i).1) hf hM_bound k
    let u : ℕ → ℝ → Fin n → ℝ := fun m t ↦
      sysFracPropDelayApprox α f q y₀ (m + 1) t - sysFracPropDelayApprox α f q y₀ m t
    have hu0 : ∀ t ∈ Set.Icc 0 ζ, ‖u 0 t‖ ≤ M * (2 * max 1 ζ) := by
      intro t ht; rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; dsimp only [u, Pi.sub_apply]
      have hG : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [(hα i).1])
      have hG_le : 1 ≤ 2 * Real.Gamma (α i + 1) := by
        simpa [Real.Gamma_one] using gamma_le_two_mul_gamma_of_le le_rfl (by linarith [(hα i).1])
      have ht_le : t ^ (α i) ≤ max 1 ζ :=
        (Real.rpow_le_rpow ht.1 (ht.2.trans (le_max_right 1 ζ)) (hα i).1.le).trans
          ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 ζ) (hα i).2).trans_eq (Real.rpow_one _))
      refine ((h2 1).2.2.1 t ht i).trans ((div_le_iff₀ hG).mpr ?_)
      nlinarith [mul_nonneg hM.le (le_trans zero_le_one (le_max_left 1 ζ))]
    have hstep := sysFracPropDelay_seq_diff_bound hq0 hq1 hL₁ hL₂ (by positivity) hα_min_pos
      hα hα_min_le hf hLip (fun k ↦ (h2 (k + 1)).1) (fun k ↦ (h2 (k + 1)).2.1)
      (fun _ _ _ _ ↦ rfl) (fun k ↦ (h2 k).1) (fun k ↦ (h2 k).2.1) (fun _ _ _ _ ↦ rfl) hu0
    let C₀ : ℝ := M * (2 * max 1 ζ)
    let L : ℝ := 2 * (L₁ + L₂) * max 1 ζ
    let bound : ℕ → ℝ := fun m ↦
      C₀ * ((L * (max 1 ζ) ^ α_min) ^ m / Real.Gamma (α_min * (m : ℝ) + 1))
    have hbound_le : ∀ m : ℕ, ∀ t ∈ Set.Icc 0 ζ, ‖u m t‖ ≤ bound m := fun m t ht ↦
      (hstep m ht).trans
        (rpow_alpha_mul_div_gamma_le (by positivity) (by positivity) hα_min_pos ht.1 ht.2 m)
    have hsum_bound : Summable bound :=
      (Real.hasSum_mittagLeffler hα_min_pos 1 (L * (max 1 ζ) ^ α_min)).summable.mul_left C₀
    let φ : ℝ → Fin n → ℝ := fun t ↦ y₀ + ∑' m : ℕ, u m t
    have h_unif : TendstoUniformlyOn (sysFracPropDelayApprox α f q y₀) φ atTop (Set.Icc 0 ζ) := by
      have htel : ∀ k t,
          y₀ + ∑ m ∈ Finset.range k, u m t = sysFracPropDelayApprox α f q y₀ k t := fun k t ↦ by
        rw [Finset.sum_range_sub (fun m ↦ sysFracPropDelayApprox α f q y₀ m t) k,
          sysFracPropDelayApprox_zero]; abel
      exact (tendstoUniformlyOn_tsum_of_norm_le (fun _ ↦ y₀) hsum_bound hbound_le).congr
        (Eventually.of_forall fun k t _ ↦ htel k t)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 ζ) :=
      h_unif.continuousOn (Eventually.of_forall fun k ↦ (h2 k).1).frequently
    have hφR : ∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ (q * t)) ∈ sysPropDelayRect a b y₀ := by
      intro t ht
      have htend_triple : Tendsto
          (fun k ↦ (t, sysFracPropDelayApprox α f q y₀ k t,
            sysFracPropDelayApprox α f q y₀ k (q * t))) atTop (𝓝 (t, φ t, φ (q * t))) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact tendsto_const_nhds.prodMk ((h_unif.tendsto_at ht).prodMk
          (h_unif.tendsto_at (mul_mem_Icc_zero hq0.le hq1.le ht)))
      exact (isClosed_sysPropDelayRect a b y₀).mem_of_tendsto htend_triple
        (Eventually.of_forall fun k ↦ (h2 k).2.1 t ht)
    have hφ_int : IsSysFracPropDelayIntegralSolOn α f q y₀ (Set.Icc 0 ζ) φ := by
      refine ⟨h0, hφ_cont, fun t ht i ↦ ?_⟩
      let gi : ℝ → ℝ := fun x ↦ f x (φ x) (φ (q * x)) i
      let gki : ℕ → ℝ → ℝ := fun k x ↦
        f x (sysFracPropDelayApprox α f q y₀ k x) (sysFracPropDelayApprox α f q y₀ k (q * x)) i
      have htend_lhs : Tendsto (fun k ↦ sysFracPropDelayApprox α f q y₀ (k + 1) t i)
          atTop (𝓝 (φ t i)) :=
        ((continuous_apply i).continuousAt.tendsto.comp (h_unif.tendsto_at ht)).comp
          (tendsto_add_atTop_nat 1)
      have htend_rhs : Tendsto (fun k ↦ y₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0
          (gki k) t) atTop (𝓝 (y₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0 gi t)) := by
        refine tendsto_const_nhds.add (tendsto_riemannLiouvilleIntegral_of_uniform_lip (hα i).1
          ht.1 (by positivity : 0 ≤ L₁ + L₂)
          (((continuous_apply i).continuousOn.comp
            (continuousOn_sysPropDelay_rhs hq0.le hq1.le hf hφR hφ_cont)
            (fun _ _ ↦ Set.mem_univ _)).mono (Set.Icc_subset_Icc_right ht.2))
          (fun k ↦ ((continuous_apply i).continuousOn.comp
            (continuousOn_sysPropDelay_rhs hq0.le hq1.le hf (h2 k).2.1 (h2 k).1)
            (fun _ _ ↦ Set.mem_univ _)).mono (Set.Icc_subset_Icc_right ht.2)) fun ε hε ↦ ?_)
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp h_unif ε hε] with k hk x hx
        have hxI : x ∈ Set.Icc 0 ζ := ⟨hx.1.le, hx.2.le.trans ht.2⟩
        have hd1 : ‖sysFracPropDelayApprox α f q y₀ k x - φ x‖ ≤ ε := by
          rw [← dist_eq_norm, dist_comm]; exact (hk x hxI).le
        have hd2 : ‖sysFracPropDelayApprox α f q y₀ k (q * x) - φ (q * x)‖ ≤ ε := by
          rw [← dist_eq_norm, dist_comm]; exact (hk (q * x) (mul_mem_Icc_zero hq0.le hq1.le hxI)).le
        rw [Real.norm_eq_abs]
        exact (norm_le_pi_norm (f x _ _ - f x _ _) i).trans
          ((hLip x _ _ _ _ ((h2 k).2.1 x hxI) (hφR x hxI)).trans
            (by nlinarith [norm_nonneg (sysFracPropDelayApprox α f q y₀ k x - φ x),
              norm_nonneg (sysFracPropDelayApprox α f q y₀ k (q * x) - φ (q * x))]))
      exact tendsto_nhds_unique htend_lhs htend_rhs
    refine ⟨φ, h_unif, hφ_int, hφR, fun ψ hψ hψR ↦ ?_⟩
    let b_max : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) b
    have hb_max_pos : 0 < b_max := by
      obtain ⟨i₀⟩ := hne
      exact lt_of_lt_of_le (hb i₀) (Finset.le_sup' b (Finset.mem_univ i₀))
    have hψ_bound := sysFracPropDelay_seq_diff_bound hq0 hq1 hL₁ hL₂ hb_max_pos.le
      hα_min_pos hα hα_min_le hf hLip (fun _ ↦ hψ.2.1) (fun _ ↦ hψR) (fun _ ↦ hψ.2.2)
      (fun m ↦ (h2 m).1) (fun m ↦ (h2 m).2.1) (fun _ _ _ _ ↦ rfl)
      (fun s hs ↦ by
        rw [pi_norm_le_iff_of_nonneg hb_max_pos.le]
        exact fun i ↦ ((hψR s hs).2.1 i).trans (Finset.le_sup' b (Finset.mem_univ i)))
    intro t ht
    have htend_ml : Tendsto (fun k : ℕ ↦
        b_max * ((L * (max 1 ζ) ^ α_min) ^ k / Real.Gamma (α_min * (k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (Real.hasSum_mittagLeffler hα_min_pos 1 (L * (max 1 ζ) ^ α_min)).summable.tendsto_atTop_zero
    have htend_ψ : Tendsto (fun k ↦ sysFracPropDelayApprox α f q y₀ k t) atTop (𝓝 (ψ t)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by
        rw [dist_comm, dist_eq_norm]
        exact (hψ_bound k ht).trans
          (rpow_alpha_mul_div_gamma_le hb_max_pos.le (by positivity) hα_min_pos ht.1 ht.2 k))
        htend_ml
    exact tendsto_nhds_unique htend_ψ (h_unif.tendsto_at ht)
  · have h_unif0 : TendstoUniformlyOn (sysFracPropDelayApprox α f q y₀)
        (fun _ _ ↦ (0 : ℝ)) atTop (Set.Icc 0 ζ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine Eventually.of_forall fun k t _ ↦ ?_
      have heq : sysFracPropDelayApprox α f q y₀ k t = fun _ ↦ (0 : ℝ) :=
        funext fun i ↦ False.elim (hne ⟨i⟩)
      rw [heq, dist_self]
      exact hε
    refine ⟨fun _ _ ↦ 0, h_unif0,
      ⟨h0, continuousOn_const, fun t ht i ↦ False.elim (hne ⟨i⟩)⟩,
      fun t ht ↦ ⟨(abs_of_nonneg ht.1).trans_le (ht.2.trans hζ_a),
        fun i ↦ False.elim (hne ⟨i⟩), fun i ↦ False.elim (hne ⟨i⟩)⟩,
      fun ψ _ _ t _ ↦ funext fun i ↦ False.elim (hne ⟨i⟩)⟩

/-- **Picard–Lindelöf Existence and Uniqueness for Systems of Fractional Proportional-Delay
IVPs**: under continuity, boundedness by $M$, and two-variable Lipschitz continuity on
$R = \{|t| \le a,\ |u_i - y_{0,i}| \le b_i,\ |v_i - y_{0,i}| \le b_i\}$, for all orders
$0 < \alpha_i \le 1$, the fractional successive approximations converge uniformly on $[0, \zeta]$
($\zeta = \min\{a, \min_i (\Gamma(\alpha_i + 1) b_i / M)^{1 / \alpha_i}\}$) to a unique continuous
solution $\bar{\phi}$ of the system Caputo fractional initial value problem (and of the equivalent
fractional Volterra integral equation) on $[0, \zeta]$ whose graph remains in $R$. -/
theorem existsUnique_sysFracPropDelayIVPSolOn_of_lipschitz {n : ℕ} {α : Fin n → ℝ}
    {a : ℝ} {b y₀ : Fin n → ℝ} {M q L₁ L₂ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : 0 < a) (hb : ∀ i, 0 < b i) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hM_bound : ∀ p ∈ sysPropDelayRect a b y₀, ‖f p.1 p.2.1 p.2.2‖ ≤ M)
    (hLip : ∀ t u₁ v₁ u₂ v₂,
      (t, u₁, v₁) ∈ sysPropDelayRect a b y₀ → (t, u₂, v₂) ∈ sysPropDelayRect a b y₀ →
        ‖f t u₁ v₁ - f t u₂ v₂‖ ≤ L₁ * ‖u₁ - u₂‖ + L₂ * ‖v₁ - v₂‖) :
    let ζ := sysFracPropDelayRadius α a b M
    ∃ φ : ℝ → Fin n → ℝ,
      TendstoUniformlyOn (sysFracPropDelayApprox α f q y₀) φ atTop (Set.Icc 0 ζ) ∧
      IsSysFracPropDelayIVPSolOn α f q y₀ (Set.Icc 0 ζ) φ ∧
      IsSysFracPropDelayIntegralSolOn α f q y₀ (Set.Icc 0 ζ) φ ∧
      (∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ (q * t)) ∈ sysPropDelayRect a b y₀) ∧
      ∀ ψ : ℝ → Fin n → ℝ,
        IsSysFracPropDelayIVPSolOn α f q y₀ (Set.Icc 0 ζ) ψ →
        (∀ t ∈ Set.Icc 0 ζ, (t, ψ t, ψ (q * t)) ∈ sysPropDelayRect a b y₀) →
        Set.EqOn ψ φ (Set.Icc 0 ζ) := by
  dsimp only
  have hζ : 0 < sysFracPropDelayRadius α a b M :=
    sysFracPropDelayRadius_pos ha hb hM fun i ↦ (hα i).1
  obtain ⟨φ, h_unif, hφ_int, hφR, huniq⟩ :=
    existsUnique_sysFracPropDelayIntegralSolOn_of_lipschitz ha hb hM hq0 hq1 hL₁ hL₂ hα hf
      hM_bound hLip
  refine ⟨φ, h_unif, (isSysFracPropDelayIVPSolOn_iff_integral_Icc hζ hq0 hq1 hα hf hφR).mpr
    hφ_int, hφ_int, hφR, fun ψ hψ hψR ↦ ?_⟩
  exact huniq ψ ((isSysFracPropDelayIVPSolOn_iff_integral_Icc hζ hq0 hq1 hα hf hψR).mp hψ) hψR

/-- **Regularized Caputo Differential Equation Satisfaction for Systems**: for
$0 < \alpha_i < 1$, $0 < q < 1$, and $\bar{f}$ continuous on `sysPropDelayRect a b y₀`,
every continuous solution $\bar{\phi}$ of the system fractional Volterra integral equation on
$[0, T]$ whose graph remains in `sysPropDelayRect a b y₀` satisfies the componentwise regularized
Caputo fractional differential equation
$({}^R D_{0^+}^{\alpha_i}(\phi_i - y_{0,i}))(t) = f_i(t, \bar{\phi}(t), \bar{\phi}(qt))$
for all $t \in (0, T)$ and every $i$. -/
theorem isSysFracPropDelayIntegralSolOn_riemannLiouvilleDeriv {n : ℕ} {α : Fin n → ℝ}
    {a T q : ℝ} {b y₀ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {φ : ℝ → Fin n → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ sysPropDelayRect a b y₀)
    (hφ : IsSysFracPropDelayIntegralSolOn α f q y₀ (Set.Icc 0 T) φ) :
    ∀ t ∈ Set.Ioo 0 T, ∀ i,
      MeasureTheory.riemannLiouvilleDeriv (α i) 0 (fun s ↦ φ s i - y₀ i) t =
        f t (φ t) (φ (q * t)) i := by
  have hg_cont : ContinuousOn (fun x ↦ f x (φ x) (φ (q * x))) (Set.Icc 0 T) :=
    continuousOn_sysPropDelay_rhs hq0.le hq1.le hf hφR hφ.2.1
  intro t ht i
  let gi : ℝ → ℝ := fun x ↦ f x (φ x) (φ (q * x)) i
  have hgi_cont : ContinuousOn gi (Set.Icc 0 T) :=
    (continuous_apply i).continuousOn.comp hg_cont (fun _ _ ↦ Set.mem_univ _)
  have hrl_eq : MeasureTheory.riemannLiouvilleDeriv (α i) 0 (fun s ↦ φ s i - y₀ i) t =
      MeasureTheory.riemannLiouvilleDeriv (α i) 0
        (MeasureTheory.riemannLiouvilleIntegral (α i) 0 gi) t := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def]
    have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α i) 0 (fun s ↦ φ s i - y₀ i) =ᶠ[𝓝 t]
        MeasureTheory.riemannLiouvilleIntegral (1 - α i) 0
          (MeasureTheory.riemannLiouvilleIntegral (α i) 0 gi) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans hy.2.le⟩
      rw [hφ.2.2 s hsT i]
      ring
    exact hev.deriv_eq
  rw [hrl_eq, MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral
    (hα i).1 (hα i).2 hgi_cont ht]

/-- **Caputo Differential Equation Satisfaction for Systems**: for $0 < \alpha_i \le 1$,
$0 < q < 1$, and $\bar{f}$ continuous on `sysPropDelayRect a b y₀`, every continuous solution
$\bar{\phi}$ of the system fractional Volterra integral equation on $[0, T]$ whose graph remains
in `sysPropDelayRect a b y₀` satisfies the componentwise Caputo fractional differential equation
`HasCaputoDerivAt (α i) 0 (fun s ↦ φ s i) (f t (φ t) (φ (q * t)) i) t` for all $t \in (0, T)$
and every $i$. -/
theorem isSysFracPropDelayIntegralSolOn_hasCaputoDerivAt {n : ℕ} {α : Fin n → ℝ}
    {a T q : ℝ} {b y₀ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {φ : ℝ → Fin n → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect a b y₀))
    (hφR : ∀ t ∈ Set.Icc 0 T, (t, φ t, φ (q * t)) ∈ sysPropDelayRect a b y₀)
    (hφ : IsSysFracPropDelayIntegralSolOn α f q y₀ (Set.Icc 0 T) φ) :
    ∀ t ∈ Set.Ioo 0 T, ∀ i,
      FractionalDelayDifferential.HasCaputoDerivAt (α i) 0 (fun s ↦ φ s i)
        (f t (φ t) (φ (q * t)) i) t := by
  intro t ht i
  have hT : 0 < T := ht.1.trans ht.2
  have hivp := (isSysFracPropDelayIVPSolOn_iff_integral_Icc hT hq0 hq1 hα hf hφR).mpr hφ
  exact hivp.2.2.2 t ((interior_Icc (a := (0 : ℝ)) (b := T)).symm ▸ ht) i

/-- Non-vacuity witness for `existsUnique_sysFracPropDelayIVPSolOn_of_lipschitz`: the coupled
nonlinear 2-component mixed-order fractional proportional-delay system
$D^{1/2} y_0(t) = 1 - y_1(t)^2$, $y_1'(t) = 1 - 2 y_0(t/2)^2$, $\bar{y}(0) = 0$ satisfies all
rectangle continuity, boundedness, and Lipschitz hypotheses on
$R = \{|t| \le 1,\ |u_i| \le 1,\ |v_i| \le 1\}$ with $q = 1/2$, $M = 3$, $L_1 = 2$, $L_2 = 4$,
and hence admits a unique solution $\bar{\phi}$ of the Caputo fractional initial value problem
and fractional Volterra integral equation on $[0, \zeta]$ to which the successive approximations
converge uniformly. -/
theorem sysFracPropDelay_satisfies_thm21_hypotheses :
    let α : Fin 2 → ℝ := ![1 / 2, 1]
    let f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun _ u v ↦ ![1 - u 1 ^ 2, 1 - 2 * v 0 ^ 2]
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let y₀ : Fin 2 → ℝ := fun _ ↦ 0
    let ζ := sysFracPropDelayRadius α 1 b 3
    ∃ φ : ℝ → Fin 2 → ℝ,
      TendstoUniformlyOn (sysFracPropDelayApprox α f (1 / 2) y₀) φ atTop (Set.Icc 0 ζ) ∧
      IsSysFracPropDelayIVPSolOn α f (1 / 2) y₀ (Set.Icc 0 ζ) φ ∧
      IsSysFracPropDelayIntegralSolOn α f (1 / 2) y₀ (Set.Icc 0 ζ) φ ∧
      (∀ t ∈ Set.Icc 0 ζ, (t, φ t, φ ((1 / 2) * t)) ∈ sysPropDelayRect 1 b y₀) ∧
      ∀ ψ : ℝ → Fin 2 → ℝ,
        IsSysFracPropDelayIVPSolOn α f (1 / 2) y₀ (Set.Icc 0 ζ) ψ →
        (∀ t ∈ Set.Icc 0 ζ, (t, ψ t, ψ ((1 / 2) * t)) ∈ sysPropDelayRect 1 b y₀) →
        Set.EqOn ψ φ (Set.Icc 0 ζ) := by
  refine existsUnique_sysFracPropDelayIVPSolOn_of_lipschitz
    (α := ![1 / 2, 1]) (a := 1) (b := fun _ ↦ 1) (y₀ := fun _ ↦ 0)
    (M := 3) (q := 1 / 2) (L₁ := 2) (L₂ := 4)
    (f := fun _ u v ↦ ![1 - u 1 ^ 2, 1 - 2 * v 0 ^ 2])
    (by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i <;> constructor <;> norm_num)
    ?_ (fun p hp ↦ ?_) (fun t u₁ v₁ u₂ v₂ hp₁ hp₂ ↦ ?_)
  · refine (continuousOn_pi.mpr fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact (continuous_const.sub (((continuous_apply 1).comp
        (continuous_fst.comp continuous_snd)).pow 2)).continuousOn
    · exact (continuous_const.sub (continuous_const.mul (((continuous_apply 0).comp
        (continuous_snd.comp continuous_snd)).pow 2))).continuousOn
  · rw [mem_sysPropDelayRect_iff] at hp
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have hu1 : |p.2.1 1| ≤ 1 := by simpa using hp.2.1 1
      have hsq : p.2.1 1 ^ 2 ≤ 1 := by
        have h1 : |p.2.1 1| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
        simpa [sq_abs] using h1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (p.2.1 1)]
    · have hv0 : |p.2.2 0| ≤ 1 := by simpa using hp.2.2 0
      have hsq : p.2.2 0 ^ 2 ≤ 1 := by
        have h1 : |p.2.2 0| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv0 2
        simpa [sq_abs] using h1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (p.2.2 0)]
  · rw [mem_sysPropDelayRect_iff] at hp₁ hp₂
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    dsimp only [Pi.sub_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have hu1_1 : |u₁ 1| ≤ 1 := by simpa using hp₁.2.1 1
      have hu2_1 : |u₂ 1| ≤ 1 := by simpa using hp₂.2.1 1
      have hsum : |u₁ 1 + u₂ 1| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      have hdiff : |u₁ 1 - u₂ 1| ≤ ‖u₁ - u₂‖ := norm_le_pi_norm (u₁ - u₂) 1
      rw [Real.norm_eq_abs,
        show (1 - u₁ 1 ^ 2) - (1 - u₂ 1 ^ 2) = -(u₁ 1 + u₂ 1) * (u₁ 1 - u₂ 1) by ring,
        abs_mul, abs_neg]
      calc |u₁ 1 + u₂ 1| * |u₁ 1 - u₂ 1|
          ≤ 2 * ‖u₁ - u₂‖ := mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
        _ ≤ 2 * ‖u₁ - u₂‖ + 4 * ‖v₁ - v₂‖ := by linarith [norm_nonneg (v₁ - v₂)]
    · have hv1_0 : |v₁ 0| ≤ 1 := by simpa using hp₁.2.2 0
      have hv2_0 : |v₂ 0| ≤ 1 := by simpa using hp₂.2.2 0
      have hsum : |v₁ 0 + v₂ 0| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      have hdiff : |v₁ 0 - v₂ 0| ≤ ‖v₁ - v₂‖ := norm_le_pi_norm (v₁ - v₂) 0
      rw [Real.norm_eq_abs,
        show (1 - 2 * v₁ 0 ^ 2) - (1 - 2 * v₂ 0 ^ 2) = -2 * (v₁ 0 + v₂ 0) * (v₁ 0 - v₂ 0) by ring,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |v₁ 0 + v₂ 0| * |v₁ 0 - v₂ 0|
          ≤ 2 * 2 * ‖v₁ - v₂‖ := by gcongr
        _ = 4 * ‖v₁ - v₂‖ := by ring
        _ ≤ 2 * ‖u₁ - u₂‖ + 4 * ‖v₁ - v₂‖ := by linarith [norm_nonneg (u₁ - u₂)]

end Papers.arxiv_2303_09543
