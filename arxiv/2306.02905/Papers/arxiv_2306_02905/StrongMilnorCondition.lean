module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2306_02905.MilnorLemmas
public import Papers.arxiv_2306_02905.PartialNonDegeneracy

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Strong Milnor Condition for Strongly Inner Non-Degenerate Mixed Polynomials

Formalizes the curve-order analysis and main Milnor fibration theorems of Section 5 of Bode and
Sánchez Quiceno (`arXiv:2306.02905v1`), proved under standard Lean axioms.

## Main declarations
- `curveOrder`, `curveOrderNat`, `curveCoeff`, `curveLeadCoeff`: vanishing order $d_z(f)$, Taylor
  coefficients, and leading coefficient $a_z(f)$ along $z : \mathbb{R} \to \mathbb{C}^2$.
- `curveOrder_mul`, `curveLeadCoeff_mul`, `min_le_curveOrder_add`, `min_lt_curveOrder_add_iff`,
  `minRadialDeg_le_curveOrder`: Lemmas 5.7–5.8 (`lem:lowestorder2`, `lem:lowestorder`).
- `theorem_1_4_satisfiesSMC_of_isSIND`, `eventually_disjoint_milnorSetArg_of_isSIND`: Theorem 1.4
  (`SMCteo`), strong inner non-degeneracy implies the strong Milnor condition.
- `prop_5_9_radiallyHomogeneous_milnorSetArg`, `prop_1_5_radiallyHomogeneous_tfae` (and punctured
  forms): Proposition 5.9 (`SMCprop`) and Proposition 1.5 (`teo:rad`).

## Source correspondence & errata
Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`), lines 485–498 and 1618–1950. Source discrepancies: None.
-/

public section

open Filter Set
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Papers.arxiv_2306_02905

/-! ### 1. Real-analytic curve order $d_z(f)$, leading coefficient $a_z(f)$, Lemmas 5.7–5.8 -/

section AnalyticOrder

/-- The $k$-th Taylor coefficient $\frac{1}{k!}(f \circ z)^{(k)}(0)$ of a mixed polynomial $f$
along a curve $z : \mathbb{R} \to \mathbb{C}^2$. -/
@[expose] noncomputable def curveCoeff (z : ℝ → C2) (f : MixedPolynomial) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun τ : ℝ ↦ evalMixed f (z τ)) 0 / (k.factorial : ℂ)
private noncomputable def taylorCoeffAtZero (φ : ℝ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k φ 0 / (k.factorial : ℂ)
private theorem curveCoeff_eq_taylorCoeff (z : ℝ → C2) (f : MixedPolynomial) (k : ℕ) :
    curveCoeff z f k = taylorCoeffAtZero (fun τ ↦ evalMixed f (z τ)) k := rfl
private theorem conj_mul_self (a : ℂ) : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private theorem nat_real_conj_mul_self (p : ℕ) (lam : ℝ) (u : ℂ) :
    (p : ℂ) * conj u * ((lam : ℂ) * u) = ((lam * ((p : ℝ) * ‖u‖ ^ 2) : ℝ) : ℂ) := by
  calc (p : ℂ) * conj u * ((lam : ℂ) * u) = (lam : ℂ) * ((p : ℂ) * (conj u * u)) := by ring
    _ = (lam : ℂ) * ((p : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)) := by rw [conj_mul_self]
    _ = ((lam * ((p : ℝ) * ‖u‖ ^ 2) : ℝ) : ℂ) := by push_cast; rfl
private theorem nat_mul_conj_re (p : ℕ) (w : ℂ) :
    ((p : ℂ) * w * conj w).re = (p : ℝ) * ‖w‖ ^ 2 := by
  have h : (p : ℂ) * w * conj w = (((p : ℝ) * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [h, Complex.ofReal_re]
private theorem hasDerivAt_ofReal_pow (p : ℕ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ p) ((p : ℂ) * (τ : ℂ) ^ (p - 1)) τ := by
  have h : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (s ^ p))
      (Complex.ofRealCLM ((p : ℝ) * τ ^ (p - 1))) τ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_pow p τ)
  simpa [Complex.ofRealCLM_apply, Complex.ofReal_pow] using h
private theorem analyticAt_conj_real {u : ℝ → ℂ} {τ₀ : ℝ} (hu : AnalyticAt ℝ u τ₀) :
    AnalyticAt ℝ (fun τ ↦ conj (u τ)) τ₀ :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hu
private theorem taylorCoeffAtZero_add {φ ψ : ℝ → ℂ}
    (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0) (k : ℕ) :
    taylorCoeffAtZero (fun τ ↦ φ τ + ψ τ) k = taylorCoeffAtZero φ k + taylorCoeffAtZero ψ k := by
  simp only [taylorCoeffAtZero, ← add_div]
  congr 1; exact iteratedDeriv_fun_add (hφ.contDiffAt.of_le le_top) (hψ.contDiffAt.of_le le_top)
private theorem taylorCoeffAtZero_const_mul {c : ℂ} {φ : ℝ → ℂ} (k : ℕ) :
    taylorCoeffAtZero (fun τ ↦ c * φ τ) k = c * taylorCoeffAtZero φ k := by
  simp only [taylorCoeffAtZero, iteratedDeriv_const_mul_field, mul_div_assoc]
private theorem taylorCoeffAtZero_sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ → ℂ}
    (hφ : ∀ i ∈ s, AnalyticAt ℝ (φ i) 0) (k : ℕ) :
    taylorCoeffAtZero (fun τ ↦ ∑ i ∈ s, φ i τ) k = ∑ i ∈ s, taylorCoeffAtZero (φ i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorCoeffAtZero]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]; rw [taylorCoeffAtZero_add (hφ a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_sum s fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]
private theorem analyticAt_ofReal_pow_mul {g : ℝ → ℂ} {τ₀ : ℝ} (n : ℕ)
    (hg : AnalyticAt ℝ g τ₀) : AnalyticAt ℝ (fun τ : ℝ ↦ (τ : ℂ) ^ n * g τ) τ₀ :=
  ((Complex.ofRealCLM.analyticAt τ₀).pow n).mul hg
private theorem analyticAt_of_coord_pow_mul {z : ℝ → C2} {P : WeightVec} {u₁ v₁ : ℝ → ℂ}
    (hu : AnalyticAt ℝ u₁ 0) (hv : AnalyticAt ℝ v₁ 0)
    (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ) : AnalyticAt ℝ z 0 := by
  rw [show z = fun τ ↦ mkC2 (z τ 0) (z τ 1) from funext fun τ ↦ (mkC2_eta (z τ)).symm]
  exact analyticAt_mkC2 ((analyticAt_ofReal_pow_mul P.p1 hu).congr hzu.symm)
    ((analyticAt_ofReal_pow_mul P.p2 hv).congr hzv.symm)
private theorem iteratedDeriv_ofReal_pow_mul (n : ℕ) :
    ∀ (k : ℕ) (g : ℝ → ℂ), AnalyticAt ℝ g 0 →
      (k < n → iteratedDeriv k (fun τ : ℝ ↦ (τ : ℂ) ^ n * g τ) 0 = 0) ∧
      iteratedDeriv n (fun τ : ℝ ↦ (τ : ℂ) ^ n * g τ) 0 = (n.factorial : ℂ) * g 0 := by
  induction n with
  | zero => intro k g _; exact ⟨fun hk ↦ absurd hk (Nat.not_lt_zero k), by simp⟩
  | succ n ih =>
    intro k g hg; let g' : ℝ → ℂ := fun τ ↦ (n + 1 : ℂ) * g τ + (τ : ℂ) * deriv g τ
    have hg' : AnalyticAt ℝ g' 0 :=
      (analyticAt_const.mul hg).add ((Complex.ofRealCLM.analyticAt 0).mul hg.deriv)
    have hdev : deriv (fun τ : ℝ ↦ (τ : ℂ) ^ (n + 1) * g τ) =ᶠ[𝓝 0]
        fun τ : ℝ ↦ (τ : ℂ) ^ n * g' τ := by
      filter_upwards [hg.eventually_analyticAt] with τ hτ
      have hp := hasDerivAt_ofReal_pow (n + 1) τ
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] at hp
      rw [show (fun τ : ℝ ↦ (τ : ℂ) ^ (n + 1) * g τ) =
          (fun s : ℝ ↦ (s : ℂ) ^ (n + 1)) * g from rfl,
        (hp.mul hτ.differentiableAt.hasDerivAt).deriv]; dsimp [g']; rw [pow_succ]; ring
    have hstep (m : ℕ) : iteratedDeriv (m + 1) (fun τ : ℝ ↦ (τ : ℂ) ^ (n + 1) * g τ) 0 =
        iteratedDeriv m (fun τ : ℝ ↦ (τ : ℂ) ^ n * g' τ) 0 := by
      have hsucc : iteratedDeriv (m + 1) (fun τ : ℝ ↦ (τ : ℂ) ^ (n + 1) * g τ) =
          iteratedDeriv m (deriv (fun τ : ℝ ↦ (τ : ℂ) ^ (n + 1) * g τ)) := iteratedDeriv_succ'
      rw [congrFun hsucc 0, (hdev.iteratedDeriv m).eq_of_nhds]
    exact ⟨fun hk ↦ by cases k with
      | zero => simp
      | succ m => rw [hstep]; exact (ih m g' hg').1 (Nat.succ_lt_succ_iff.mp hk),
      by rw [hstep, (ih n g' hg').2, Nat.factorial_succ, Nat.cast_mul]; simp [g']; ring⟩
private theorem taylorCoeffAtZero_of_eventuallyEq_pow_mul {φ g : ℝ → ℂ} {n : ℕ}
    (hg : AnalyticAt ℝ g 0) (h : φ =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ n * g τ) :
    (∀ k < n, taylorCoeffAtZero φ k = 0) ∧ taylorCoeffAtZero φ n = g 0 := by
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact ⟨fun k hk ↦ by rw [taylorCoeffAtZero, (h.iteratedDeriv k).eq_of_nhds,
      (iteratedDeriv_ofReal_pow_mul n k g hg).1 hk, zero_div],
    by rw [taylorCoeffAtZero, (h.iteratedDeriv n).eq_of_nhds,
      (iteratedDeriv_ofReal_pow_mul n n g hg).2, mul_div_cancel_left₀ _ hfac]⟩

/-- Real-analyticity of `τ ↦ evalMixed f (z τ)` from real-analyticity of `z : ℝ → C2`. -/
theorem analyticAt_evalMixed_comp {z : ℝ → C2} {τ₀ : ℝ} (hz : AnalyticAt ℝ z τ₀)
    (f : MixedPolynomial) : AnalyticAt ℝ (fun τ ↦ evalMixed f (z τ)) τ₀ := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun τ ↦ evalMixed (p + q) (z τ)) = fun τ ↦ evalMixed p (z τ) + evalMixed q (z τ) from
      funext fun τ ↦ evalMixed_add p q (z τ)]; exact hp.add hq
  | monomial m a =>
    rw [show (fun τ ↦ evalMixed (MvPolynomial.monomial m a) (z τ)) =
      fun τ ↦ a * (z τ 0) ^ (m 0) * (conj (z τ 0)) ^ (m 1) *
        (z τ 1) ^ (m 2) * (conj (z τ 1)) ^ (m 3) from funext fun τ ↦ evalMixed_monomial m a (z τ)]
    have h0 := analyticAt_coord_C2 0 hz; have h1 := analyticAt_coord_C2 1 hz
    exact ((((analyticAt_const.mul (h0.pow _)).mul ((analyticAt_conj_real h0).pow _)).mul
      (h1.pow _)).mul ((analyticAt_conj_real h1).pow _))

/-- Vanishing order $d_z(f) \in \mathbb{N} \cup \{\infty\}$ of $f$ along $z$ at $\tau = 0$. -/
@[expose] noncomputable def curveOrder (z : ℝ → C2) (f : MixedPolynomial) : ℕ∞ :=
  analyticOrderAt (fun τ : ℝ ↦ evalMixed f (z τ)) 0

/-- Natural-number value of `curveOrder z f` (defaulting to $0$ when `curveOrder z f = ⊤`). -/
@[expose] noncomputable def curveOrderNat (z : ℝ → C2) (f : MixedPolynomial) : ℕ :=
  (curveOrder z f).toNat

/-- Leading Taylor coefficient $a_z(f)$ of $\tau^{d_z(f)}$ in $f(z(\tau))$ (or $0$ at $\infty$). -/
@[expose] noncomputable def curveLeadCoeff (z : ℝ → C2) (f : MixedPolynomial) : ℂ :=
  if curveOrder z f = ⊤ then 0 else curveCoeff z f (curveOrderNat z f)
private theorem curveLeadCoeff_of_ne_top {z : ℝ → C2} {f : MixedPolynomial}
    (h : curveOrder z f ≠ ⊤) : curveLeadCoeff z f = curveCoeff z f (curveOrderNat z f) :=
  ite_eq_right h

theorem coe_curveOrderNat {z : ℝ → C2} {f : MixedPolynomial} (h : curveOrder z f ≠ ⊤) :
    (curveOrderNat z f : ℕ∞) = curveOrder z f := ENat.natCast_toNat h
theorem curveOrder_eq_top_iff {z : ℝ → C2} {f : MixedPolynomial} :
    curveOrder z f = ⊤ ↔ (fun τ : ℝ ↦ evalMixed f (z τ)) =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top

theorem curveOrder_eq_nat_iff {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f : MixedPolynomial} {n : ℕ} :
    curveOrder z f = n ↔ (∀ k < n, curveCoeff z f k = 0) ∧ curveCoeff z f n ≠ 0 := by
  have hf := analyticAt_evalMixed_comp hz f; rw [curveOrder]; constructor
  · intro h
    have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp (le_of_eq h.symm)
    have hnot : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun τ : ℝ ↦ evalMixed f (z τ)) 0 := by
      rw [h]; exact_mod_cast Nat.not_succ_le_self n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf] at hnot
    push Not at hnot; obtain ⟨j, hj, hjne⟩ := hnot
    obtain rfl : j = n := by
      by_contra hne; exact hjne (hzero j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne))
    exact ⟨fun k hk ↦ by simp [curveCoeff, hzero k hk],
      by simpa [curveCoeff, div_eq_zero_iff, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
        using hjne⟩
  · rintro ⟨hk, hn⟩
    have hle : (n : ℕ∞) ≤ analyticOrderAt (fun τ : ℝ ↦ evalMixed f (z τ)) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
      exact fun i hi ↦ (div_eq_zero_iff.mp (by simpa [curveCoeff] using hk i hi)).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
    have hlt : analyticOrderAt (fun τ : ℝ ↦ evalMixed f (z τ)) 0 < ((n + 1 : ℕ) : ℕ∞) := by
      by_contra hge; rw [not_lt, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf] at hge
      exact hn (by simp [curveCoeff, hge n (Nat.lt_succ_self n)])
    exact le_antisymm (Order.le_of_lt_add_one hlt) hle

theorem curveOrder_ne_top_iff {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f : MixedPolynomial} :
    curveOrder z f ≠ ⊤ ↔ ∃ g : ℝ → ℂ, AnalyticAt ℝ g 0 ∧ g 0 ≠ 0 ∧
      (fun τ : ℝ ↦ evalMixed f (z τ)) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ (curveOrderNat z f) * g τ := by
  rw [curveOrder, curveOrderNat, curveOrder,
    (analyticAt_evalMixed_comp hz f).analyticOrderAt_ne_top]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [Filter.EventuallyEq, sub_zero, Complex.real_smul, Complex.ofReal_pow]; rfl

theorem exists_analyticAt_factor_curveOrder {z : ℝ → C2} (hz : AnalyticAt ℝ z 0)
    {f : MixedPolynomial} (h : curveOrder z f ≠ ⊤) :
    ∃ g : ℝ → ℂ, AnalyticAt ℝ g 0 ∧ g 0 = curveLeadCoeff z f ∧ g 0 ≠ 0 ∧
      (fun τ : ℝ ↦ evalMixed f (z τ)) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ (curveOrderNat z f) * g τ := by
  obtain ⟨g, hg, hg0, hfg⟩ := (curveOrder_ne_top_iff hz).mp h
  exact ⟨g, hg, by rw [curveLeadCoeff_of_ne_top h, curveCoeff_eq_taylorCoeff,
    (taylorCoeffAtZero_of_eventuallyEq_pow_mul hg hfg).2], hg0, hfg⟩

theorem curveLeadCoeff_ne_zero_iff {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f : MixedPolynomial} :
    curveLeadCoeff z f ≠ 0 ↔ curveOrder z f ≠ ⊤ := by
  by_cases h : curveOrder z f = ⊤
  · simp [curveLeadCoeff, h]
  · obtain ⟨g, _, hgeq, hg0, _⟩ := exists_analyticAt_factor_curveOrder hz h; simp [h, ← hgeq, hg0]
theorem curveLeadCoeff_eq_zero_iff {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f : MixedPolynomial} :
    curveLeadCoeff z f = 0 ↔ curveOrder z f = ⊤ :=
  not_iff_not.mp (by simpa using curveLeadCoeff_ne_zero_iff hz)
@[simp] theorem curveOrder_zero (z : ℝ → C2) : curveOrder z 0 = ⊤ := by
  simp [curveOrder]
@[simp] theorem curveLeadCoeff_zero (z : ℝ → C2) : curveLeadCoeff z 0 = 0 := by
  simp [curveLeadCoeff]

@[simp] theorem curveOrder_conjMixed (z : ℝ → C2) (f : MixedPolynomial) :
    curveOrder z (conjMixed f) = curveOrder z f := by
  have h1 : (fun τ ↦ evalMixed (conjMixed f) (z τ)) =
      (Complex.conjCLE : ℂ → ℂ) ∘ (fun τ ↦ evalMixed f (z τ)) := funext fun _ ↦ by simp
  have hinv : (fun τ ↦ evalMixed f (z τ)) =
      (Complex.conjCLE : ℂ → ℂ) ∘ (fun τ ↦ evalMixed (conjMixed f) (z τ)) := funext fun _ ↦ by simp
  have hL (g : ℝ → ℂ) (hg : AnalyticAt ℝ g 0) :
      analyticOrderAt g 0 ≤ analyticOrderAt ((Complex.conjCLE : ℂ → ℂ) ∘ g) 0 := by
    by_cases htop : analyticOrderAt g 0 = ⊤
    · rw [htop, top_le_iff, analyticOrderAt_eq_top]
      exact (analyticOrderAt_eq_top.mp htop).mono fun τ hτ ↦ by simp [hτ]
    · rw [← ENat.natCast_toNat htop]
      refine (natCast_le_analyticOrderAt
        ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hg)).mpr ?_
      obtain ⟨G, hG, _, hGeq⟩ := hg.analyticOrderAt_ne_top.mp htop
      refine ⟨(Complex.conjCLE : ℂ → ℂ) ∘ G, analyticAt_conj_real hG, ?_⟩
      filter_upwards [hGeq] with τ hτ; have hconj := congrArg Complex.conjCLE hτ
      simp only [Function.comp_apply, sub_zero, Complex.real_smul, Complex.ofReal_pow,
        Complex.conjCLE_apply, map_mul, map_pow, Complex.conj_ofReal, analyticOrderNatAt]
        at hconj ⊢; exact hconj
  rw [curveOrder, curveOrder]
  by_cases hf : AnalyticAt ℝ (fun τ ↦ evalMixed f (z τ)) 0
  · exact le_antisymm
      (by rw [hinv]; exact hL _ (h1 ▸ (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hf))
      (by rw [h1]; exact hL _ hf)
  · have hnf : ¬ AnalyticAt ℝ (fun τ ↦ evalMixed (conjMixed f) (z τ)) 0 := fun hfc ↦
      hf (hinv ▸ (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hfc)
    rw [analyticOrderAt_of_not_analyticAt hnf, analyticOrderAt_of_not_analyticAt hf]
theorem curveOrderNat_conjMixed (z : ℝ → C2) (f : MixedPolynomial) :
    curveOrderNat z (conjMixed f) = curveOrderNat z f := by
  rw [curveOrderNat, curveOrderNat, curveOrder_conjMixed]
theorem curveCoeff_conjMixed {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) (f : MixedPolynomial) (k : ℕ) :
    curveCoeff z (conjMixed f) k = conj (curveCoeff z f k) := by
  have hf : ContDiffAt ℝ (k : ℕ∞) (fun τ ↦ evalMixed f (z τ)) 0 :=
    (analyticAt_evalMixed_comp hz f).contDiffAt.of_le le_top
  rw [curveCoeff, show (fun τ ↦ evalMixed (conjMixed f) (z τ)) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (fun τ ↦ evalMixed f (z τ)) from funext fun _ ↦ by simp,
    Complex.conjCLE.toContinuousLinearMap.iteratedDeriv_comp_left hf le_rfl, curveCoeff]; simp
theorem curveLeadCoeff_conjMixed {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) (f : MixedPolynomial) :
    curveLeadCoeff z (conjMixed f) = conj (curveLeadCoeff z f) := by
  rw [curveLeadCoeff, curveLeadCoeff, curveOrder_conjMixed, curveOrderNat_conjMixed]
  split_ifs with h <;> [simp; exact curveCoeff_conjMixed hz f _]

/-- Product formula for `curveOrder` (`lem:lowestorder2`, part 1). -/
theorem curveOrder_mul {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) (f g : MixedPolynomial) :
    curveOrder z (f * g) = curveOrder z f + curveOrder z g := by
  rw [curveOrder, curveOrder, curveOrder, show (fun τ ↦ evalMixed (f * g) (z τ)) =
      fun τ ↦ evalMixed f (z τ) * evalMixed g (z τ) from funext fun τ ↦ evalMixed_mul f g (z τ)]
  have hf := analyticAt_evalMixed_comp hz f; have hg := analyticAt_evalMixed_comp hz g
  by_cases hft : analyticOrderAt (fun τ ↦ evalMixed f (z τ)) 0 = ⊤
  · rw [hft, top_add]; exact analyticOrderAt_eq_top.mpr
      ((analyticOrderAt_eq_top.mp hft).mono fun τ hτ ↦ by simp [hτ])
  by_cases hgt : analyticOrderAt (fun τ ↦ evalMixed g (z τ)) 0 = ⊤
  · rw [hgt, add_top]; exact analyticOrderAt_eq_top.mpr
      ((analyticOrderAt_eq_top.mp hgt).mono fun τ hτ ↦ by simp [hτ])
  obtain ⟨F, hF, hF0, hFeq⟩ := hf.analyticOrderAt_ne_top.mp hft
  obtain ⟨G, hG, hG0, hGeq⟩ := hg.analyticOrderAt_ne_top.mp hgt
  rw [← ENat.natCast_toNat hft, ← ENat.natCast_toNat hgt, ← ENat.natCast_add]
  refine (hf.mul hg).analyticOrderAt_eq_natCast.mpr
    ⟨fun τ ↦ F τ * G τ, hF.mul hG, mul_ne_zero hF0 hG0, ?_⟩
  filter_upwards [hFeq, hGeq] with τ h1 h2
  simp only [Pi.mul_apply, sub_zero, Complex.real_smul, Complex.ofReal_pow, analyticOrderNatAt]
    at h1 h2 ⊢; change evalMixed f (z τ) * evalMixed g (z τ) = _; rw [h1, h2, pow_add]; ring

/-- Leading coefficient of a product (`lem:lowestorder2`, part 1). -/
theorem curveLeadCoeff_mul {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) (f g : MixedPolynomial) :
    curveLeadCoeff z (f * g) = curveLeadCoeff z f * curveLeadCoeff z g := by
  by_cases hf : curveOrder z f = ⊤
  · simp [curveLeadCoeff, hf, show curveOrder z (f * g) = ⊤ by rw [curveOrder_mul hz, hf, top_add]]
  by_cases hg : curveOrder z g = ⊤
  · simp [curveLeadCoeff, hg, show curveOrder z (f * g) = ⊤ by rw [curveOrder_mul hz, hg, add_top]]
  obtain ⟨F, hF, hFeq, _, hF_ev⟩ := exists_analyticAt_factor_curveOrder hz hf
  obtain ⟨G, hG, hGeq, _, hG_ev⟩ := exists_analyticAt_factor_curveOrder hz hg
  have hord : curveOrder z (f * g) = ((curveOrderNat z f + curveOrderNat z g : ℕ) : ℕ∞) := by
    rw [curveOrder_mul hz, ← coe_curveOrderNat hf, ← coe_curveOrderNat hg, ENat.natCast_add]
  have hmul_ev : (fun τ ↦ evalMixed (f * g) (z τ)) =ᶠ[𝓝 0]
      fun τ ↦ (τ : ℂ) ^ (curveOrderNat z f + curveOrderNat z g) * (F τ * G τ) := by
    filter_upwards [hF_ev, hG_ev] with τ h1 h2; rw [evalMixed_mul, h1, h2, pow_add]; ring
  rw [curveLeadCoeff_of_ne_top (hord ▸ ENat.natCast_ne_top _),
    show curveOrderNat z (f * g) = curveOrderNat z f + curveOrderNat z g by
      rw [curveOrderNat, hord, ENat.toNat_natCast],
    curveCoeff_eq_taylorCoeff, (taylorCoeffAtZero_of_eventuallyEq_pow_mul (hF.mul hG) hmul_ev).2]
  simp [hFeq, hGeq]
private theorem evalMixed_add_fun (z : ℝ → C2) (f g : MixedPolynomial) :
    (fun τ ↦ evalMixed (f + g) (z τ)) = fun τ ↦ evalMixed f (z τ) + evalMixed g (z τ) :=
  funext fun _ ↦ evalMixed_add _ _ _
private theorem curveCoeff_add {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) (f g : MixedPolynomial)
    (k : ℕ) : curveCoeff z (f + g) k = curveCoeff z f k + curveCoeff z g k := by
  simp only [curveCoeff_eq_taylorCoeff, evalMixed_add_fun]
  exact taylorCoeffAtZero_add (analyticAt_evalMixed_comp hz f) (analyticAt_evalMixed_comp hz g) k
private theorem curveCoeff_eq_zero_of_lt {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f : MixedPolynomial}
    {k : ℕ} (hk : (k : ℕ∞) < curveOrder z f) : curveCoeff z f k = 0 := by
  have hi := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticAt_evalMixed_comp hz f)).mp (Order.add_one_le_of_lt hk) k (Nat.lt_succ_self _)
  simp [curveCoeff, hi]

/-- Order of a sum (`lem:lowestorder2`, part 2): $\min(d_z(f), d_z(g)) \le d_z(f + g)$. -/
theorem min_le_curveOrder_add (z : ℝ → C2) (f g : MixedPolynomial) :
    min (curveOrder z f) (curveOrder z g) ≤ curveOrder z (f + g) := by
  rw [curveOrder, curveOrder, curveOrder, evalMixed_add_fun]; exact le_analyticOrderAt_add
/-- Strict order inequality characterization for sums (`lem:lowestorder2`, part 2). -/
theorem min_lt_curveOrder_add_iff {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f g : MixedPolynomial}
    (hne : curveOrder z f ≠ ⊤ ∨ curveOrder z g ≠ ⊤) :
    min (curveOrder z f) (curveOrder z g) < curveOrder z (f + g) ↔
      curveOrder z f = curveOrder z g ∧ curveLeadCoeff z f = -curveLeadCoeff z g := by
  refine ⟨fun hlt ↦ ?_, ?_⟩
  · have heq : curveOrder z f = curveOrder z g := by
      by_contra hne_ord; refine hlt.ne' ?_
      rw [curveOrder, curveOrder, curveOrder, evalMixed_add_fun]
      exact analyticOrderAt_add_of_ne hne_ord
    have hf_ntop : curveOrder z f ≠ ⊤ := hne.elim id (heq ▸ ·)
    have hlt' : (curveOrderNat z f : ℕ∞) < curveOrder z (f + g) := by
      rwa [← heq, min_self, ← coe_curveOrderNat hf_ntop] at hlt
    have hsum := curveCoeff_add hz f g (curveOrderNat z f)
    rw [curveCoeff_eq_zero_of_lt hz hlt'] at hsum; refine ⟨heq, ?_⟩
    rw [curveLeadCoeff_of_ne_top hf_ntop, curveLeadCoeff_of_ne_top (heq ▸ hf_ntop),
      show curveOrderNat z g = curveOrderNat z f by rw [curveOrderNat, curveOrderNat, heq]]
    exact eq_neg_of_add_eq_zero_left hsum.symm
  · rintro ⟨heq, heq_lead⟩
    have hf_ntop := hne.elim id (heq ▸ ·); have hg_ntop : curveOrder z g ≠ ⊤ := heq ▸ hf_ntop
    have hnat : curveOrderNat z f = curveOrderNat z g := by rw [curveOrderNat, curveOrderNat, heq]
    have hf_b := ((curveOrder_eq_nat_iff hz).mp (coe_curveOrderNat hf_ntop).symm).1
    have hg_b := ((curveOrder_eq_nat_iff hz).mp (coe_curveOrderNat hg_ntop).symm).1
    have hge : ((curveOrderNat z f + 1 : ℕ) : ℕ∞) ≤ curveOrder z (f + g) := by
      rw [curveOrder, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        (analyticAt_evalMixed_comp hz (f + g))]; intro i hi
      have hci : curveCoeff z (f + g) i = 0 := by
        rw [curveCoeff_add hz]; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · rw [hf_b i hlt, hg_b i (hnat ▸ hlt), add_zero]
        · rw [curveLeadCoeff_of_ne_top hf_ntop, curveLeadCoeff_of_ne_top hg_ntop, ← hnat]
            at heq_lead; rw [heq_lead, neg_add_cancel]
      exact (div_eq_zero_iff.mp (by simpa [curveCoeff] using hci)).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
    rw [heq, min_self, ← coe_curveOrderNat hg_ntop, ← hnat]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hge
/-- Leading coefficient of a sum when $d_z(f) < d_z(g)$ (`lem:lowestorder2`, part 2). -/
theorem curveLeadCoeff_add_of_lt {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f g : MixedPolynomial}
    (hlt : curveOrder z f < curveOrder z g) : curveLeadCoeff z (f + g) = curveLeadCoeff z f := by
  have hntop := hlt.ne_top; have hord : curveOrder z (f + g) = curveOrder z f := by
    rw [curveOrder, curveOrder, evalMixed_add_fun]; exact analyticOrderAt_add_eq_left_of_lt hlt
  rw [curveLeadCoeff_of_ne_top (hord ▸ hntop), curveLeadCoeff_of_ne_top hntop,
    show curveOrderNat z (f + g) = curveOrderNat z f by rw [curveOrderNat, curveOrderNat, hord],
    curveCoeff_add hz, curveCoeff_eq_zero_of_lt hz
      (by rwa [coe_curveOrderNat hntop] : (curveOrderNat z f : ℕ∞) < curveOrder z g), add_zero]
/-- Leading coefficient of a sum when $d_z(f) = d_z(g) < \infty$ and $a_z(f) \neq -a_z(g)$. -/
theorem curveLeadCoeff_add_of_eq {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {f g : MixedPolynomial}
    (heq : curveOrder z f = curveOrder z g) (hne : curveLeadCoeff z f ≠ -curveLeadCoeff z g) :
    curveLeadCoeff z (f + g) = curveLeadCoeff z f + curveLeadCoeff z g := by
  have hf_ntop : curveOrder z f ≠ ⊤ := fun h ↦ hne (by simp [curveLeadCoeff, h, ← heq])
  have hnot : ¬ min (curveOrder z f) (curveOrder z g) < curveOrder z (f + g) := by
    rw [min_lt_curveOrder_add_iff hz (Or.inl hf_ntop)]; exact fun ⟨_, ha⟩ ↦ hne ha
  have hord : curveOrder z (f + g) = curveOrder z f :=
    le_antisymm (le_of_not_gt (by simpa [heq] using hnot))
      (by simpa [heq] using min_le_curveOrder_add z f g)
  rw [curveLeadCoeff_of_ne_top (hord ▸ hf_ntop), curveLeadCoeff_of_ne_top hf_ntop,
    curveLeadCoeff_of_ne_top (heq ▸ hf_ntop),
    show curveOrderNat z (f + g) = curveOrderNat z f by rw [curveOrderNat, curveOrderNat, hord],
    show curveOrderNat z g = curveOrderNat z f by rw [curveOrderNat, curveOrderNat, heq],
    curveCoeff_add hz]

/-- **Lemma 5.8** (`\label{lem:lowestorder}`): Taylor coefficients and $d(P; f) \le d_z(f)$. -/
theorem curveCoeff_eq_of_eventuallyEq_pow_mul {z : ℝ → C2} {P : WeightVec} {u₁ v₁ : ℝ → ℂ}
    (hu : AnalyticAt ℝ u₁ 0) (hv : AnalyticAt ℝ v₁ 0)
    (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ) (f : MixedPolynomial) :
    (∀ k < minRadialDegNat P f, curveCoeff z f k = 0) ∧ (f ≠ 0 → curveCoeff z f
      (minRadialDegNat P f) = evalMixed (faceFunction P f) (mkC2 (u₁ 0) (v₁ 0))) ∧
      ((minRadialDegNat P f : ℕ) : ℕ∞) ≤ curveOrder z f := by
  have hz := analyticAt_of_coord_pow_mul hu hv hzu hzv
  have hmono (m : Fin 4 →₀ ℕ) : ∃ G : ℝ → ℂ, AnalyticAt ℝ G 0 ∧
      G 0 = evalMixed (MvPolynomial.monomial m (1 : ℂ)) (mkC2 (u₁ 0) (v₁ 0)) ∧
      (fun τ ↦ evalMixed (MvPolynomial.monomial m (1 : ℂ)) (z τ)) =ᶠ[𝓝 0]
        fun τ ↦ (τ : ℂ) ^ (monomialRadialDeg P m) * G τ := by
    let G : ℝ → ℂ := fun τ ↦ u₁ τ ^ m 0 * conj (u₁ τ) ^ m 1 * v₁ τ ^ m 2 * conj (v₁ τ) ^ m 3
    refine ⟨G, (((hu.pow _).mul ((analyticAt_conj_real hu).pow _)).mul (hv.pow _)).mul
      ((analyticAt_conj_real hv).pow _),
      by rw [evalMixed_monomial, one_mul]; simp [G, mul_assoc], ?_⟩
    filter_upwards [hzu, hzv] with τ hτ0 hτ1
    rw [evalMixed_monomial, one_mul, hτ0, hτ1, map_mul, map_pow, Complex.conj_ofReal,
      map_mul, map_pow, Complex.conj_ofReal]
    simp only [G, mul_pow, ← pow_mul, monomialRadialDeg_def, radialWeight_def, radialExp_fst,
      radialExp_snd]
    rw [show P.p1 * (m 0 + m 1) + P.p2 * (m 2 + m 3) =
      m 0 * P.p1 + m 1 * P.p1 + m 2 * P.p2 + m 3 * P.p2 by ring]; simp only [pow_add]; ring
  have hsum_coeff (g : MixedPolynomial) (k : ℕ) :
      curveCoeff z g k = ∑ m ∈ g.support, g.coeff m *
        taylorCoeffAtZero (fun τ ↦ evalMixed (MvPolynomial.monomial m (1 : ℂ)) (z τ)) k := by
    have hev : (fun τ ↦ evalMixed g (z τ)) = fun τ ↦ ∑ m ∈ g.support, g.coeff m *
        evalMixed (MvPolynomial.monomial m (1 : ℂ)) (z τ) := funext fun τ ↦ by
      rw [evalMixed_def, MvPolynomial.eval_eq']; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [evalMixed_monomial, one_mul, Fin.prod_univ_four]; simp [evalAssign_zero, evalAssign_one,
        evalAssign_two, evalAssign_three]
    rw [curveCoeff_eq_taylorCoeff, hev, taylorCoeffAtZero_sum g.support
      (φ := fun m τ ↦ g.coeff m * evalMixed (MvPolynomial.monomial m (1 : ℂ)) (z τ))
      (fun m _ ↦ analyticAt_const.mul (analyticAt_evalMixed_comp hz _)) k]
    exact Finset.sum_congr rfl fun m _ ↦ taylorCoeffAtZero_const_mul k
  have hlt : ∀ k < minRadialDegNat P f, curveCoeff z f k = 0 := fun k hk ↦ by
    rw [hsum_coeff]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hle := minRadialDegNat_le_of_mem_radialSupport (P := P)
      (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
    rw [← monomialRadialDeg_def] at hle; obtain ⟨G, hG, _, hev⟩ := hmono m
    rw [(taylorCoeffAtZero_of_eventuallyEq_pow_mul hG hev).1 k (lt_of_lt_of_le hk hle), mul_zero]
  refine ⟨hlt, fun _ ↦ ?_, ?_⟩
  · have hff_sum : faceFunction P f = ∑ m ∈ f.support with
        monomialRadialDeg P m = minRadialDegNat P f, MvPolynomial.monomial m (f.coeff m) := by
      ext m; rw [coeff_faceFunction, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
      by_cases hm : m ∈ f.support
      · by_cases hd : monomialRadialDeg P m = minRadialDegNat P f <;> simp [hm, hd]
      · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]
    rw [hsum_coeff, hff_sum, evalMixed_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle := minRadialDegNat_le_of_mem_radialSupport (P := P)
      (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)
    rw [← monomialRadialDeg_def] at hle; obtain ⟨G, hG, hG0, hev⟩ := hmono m
    obtain ⟨hlt_m, heq_m⟩ := taylorCoeffAtZero_of_eventuallyEq_pow_mul hG hev
    by_cases hd : monomialRadialDeg P m = minRadialDegNat P f
    · rw [ite_eq_left hd,
        show taylorCoeffAtZero (fun τ ↦ evalMixed (MvPolynomial.monomial m 1) (z τ))
          (minRadialDegNat P f) = evalMixed (MvPolynomial.monomial m 1) (mkC2 (u₁ 0) (v₁ 0)) from
          hd ▸ heq_m.trans hG0, evalMixed_monomial, evalMixed_monomial, one_mul]; ring
    · rw [ite_eq_right hd,
        hlt_m (minRadialDegNat P f) (lt_of_le_of_ne hle (Ne.symm hd)), mul_zero]
  · rw [curveOrder,
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_evalMixed_comp hz f)]
    exact fun k hk ↦ (div_eq_zero_iff.mp (by simpa [curveCoeff] using hlt k hk)).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
/-- **Lemma 5.8** (`\label{lem:lowestorder}`): explicit inequality $d(P; f) \le d_z(f)$. -/
theorem minRadialDeg_le_curveOrder {z : ℝ → C2} {P : WeightVec} {u₁ v₁ : ℝ → ℂ}
    (hu : AnalyticAt ℝ u₁ 0) (hv : AnalyticAt ℝ v₁ 0)
    (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ) (f : MixedPolynomial) :
    (minRadialDegNat P f : ℕ∞) ≤ curveOrder z f :=
  (curveCoeff_eq_of_eventuallyEq_pow_mul hu hv hzu hzv f).2.2
end AnalyticOrder

/-! ### 2. Theorem 1.4 (`SMCteo`): Strong inner non-degeneracy implies Strong Milnor Condition -/
section Theorem14
private theorem absurd_nhdsGT (hbad : ∀ᶠ _ : ℝ in 𝓝[>] 0, False) : False :=
  (Filter.NeBot.ne (inferInstance : (𝓝[>] (0 : ℝ)).NeBot))
    (Filter.eventually_false_iff_eq_bot.mp hbad)
private theorem curveOrder_eq_top_of_eventually_zero {c : ℝ → C2} {g : MixedPolynomial}
    (hc_an : AnalyticAt ℝ c 0) (h0 : ∀ᶠ τ : ℝ in 𝓝[>] 0, evalMixed g (c τ) = 0) :
    curveOrder c g = ⊤ := by
  rw [curveOrder_eq_top_iff]; by_contra hne; obtain ⟨n, φ, hφ_an, hφ0, hφ_ev⟩ :=
    (analyticAt_evalMixed_comp hc_an g).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  refine absurd_nhdsGT ?_; filter_upwards [h0, hφ_ev.filter_mono nhdsWithin_le_nhds,
    hφ_an.continuousAt.continuousWithinAt.eventually_ne hφ0, self_mem_nhdsWithin]
    with τ h0τ hφ hne0 (hpos : 0 < τ)
  exact hne0 ((mul_eq_zero.mp (by simpa [Complex.real_smul, h0τ] using hφ.symm :
    (τ : ℂ) ^ n * φ τ = 0)).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')))
private theorem curveCoeff_eq_zero_of_curveOrder_eq_top {c : ℝ → C2} {g : MixedPolynomial}
    (htop : curveOrder c g = ⊤) (k : ℕ) : curveCoeff c g k = 0 := by
  change iteratedDeriv k _ 0 / _ = 0
  rw [((curveOrder_eq_top_iff.mp htop).iteratedDeriv k).eq_of_nhds]; simp
private theorem minRadialDegNat_pos_of_evalMixed_zero {P : WeightVec} {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hf : f ≠ 0) : 0 < minRadialDegNat P f := by
  obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hf (P := P)
  rw [← heq, radialWeight_def]; by_contra h0
  exact zero_zero_notMem_radialSupport_of_evalMixed_zero hf0
    ((Prod.ext (by nlinarith [P.hp1, P.hp2]) (by nlinarith [P.hp1, P.hp2]) : w = (0, 0)) ▸ hw)
private theorem deriv_analytic_factor_pow {u₁ : ℝ → ℂ} {p : ℕ} (hp : 0 < p)
    (hu₁ : AnalyticAt ℝ u₁ 0) {u : ℝ → ℂ} (hu : u =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ p * u₁ τ) :
    ∃ w : ℝ → ℂ, AnalyticAt ℝ w 0 ∧ w 0 = (p : ℂ) * u₁ 0 ∧
      (fun τ : ℝ ↦ deriv u τ) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ (p - 1) * w τ := by
  let w : ℝ → ℂ := fun τ ↦ (p : ℂ) * u₁ τ + (τ : ℂ) * deriv u₁ τ
  refine ⟨w, (analyticAt_const.mul hu₁).add ((Complex.ofRealCLM.analyticAt 0).mul hu₁.deriv),
    by simp [w], ?_⟩
  filter_upwards [hu.deriv, hu₁.eventually_analyticAt] with τ hτ huτ
  rw [hτ, show (fun τ : ℝ ↦ (τ : ℂ) ^ p * u₁ τ) = (fun s : ℝ ↦ (s : ℂ) ^ p) * u₁ from rfl,
    ((hasDerivAt_ofReal_pow p τ).mul huτ.differentiableAt.hasDerivAt).deriv]
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨p', rfl⟩
  simp only [w, Nat.succ_sub_one, pow_succ]; ring
private theorem curveCoeff_homogPart_of_le {z : ℝ → C2} {P : WeightVec} {u₁ v₁ : ℝ → ℂ}
    (hu₁ : AnalyticAt ℝ u₁ 0) (hv₁ : AnalyticAt ℝ v₁ 0)
    (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    {k : ℕ} (g : MixedPolynomial) (hle : (k : WithTop ℕ) ≤ minRadialDeg P g) :
    (k : ℕ∞) ≤ curveOrder z g ∧
      curveCoeff z g k = evalMixed (homogPart P k g) (mkC2 (u₁ 0) (v₁ 0)) := by
  by_cases hg0 : g = 0
  · simp [hg0, curveCoeff]
  · rw [minRadialDeg_of_ne_zero hg0] at hle
    have hknat : k ≤ minRadialDegNat P g := by exact_mod_cast hle
    refine ⟨le_trans (by exact_mod_cast hknat) (minRadialDeg_le_curveOrder hu₁ hv₁ hzu hzv g), ?_⟩
    rcases eq_or_lt_of_le hknat with heq | hlt
    · rw [heq, (curveCoeff_eq_of_eventuallyEq_pow_mul hu₁ hv₁ hzu hzv g).2.1 hg0,
        faceFunction_eq_homogPart]
    · rw [(curveCoeff_eq_of_eventuallyEq_pow_mul hu₁ hv₁ hzu hzv g).1 k hlt,
        homogPart_eq_zero_of_lt (by rw [minRadialDeg_of_ne_zero hg0]; exact_mod_cast hlt),
        evalMixed_zero]
private theorem factor_of_le_curveOrder {z : ℝ → C2} (hz : AnalyticAt ℝ z 0) {g : MixedPolynomial}
    {k : ℕ} (hle : (k : ℕ∞) ≤ curveOrder z g) :
    ∃ G : ℝ → ℂ, AnalyticAt ℝ G 0 ∧ G 0 = curveCoeff z g k ∧
      (fun τ ↦ evalMixed g (z τ)) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ k * G τ := by
  obtain ⟨G, hG, hGev⟩ := (natCast_le_analyticOrderAt (analyticAt_evalMixed_comp hz g)).mp hle
  have hGev' : (fun τ ↦ evalMixed g (z τ)) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ k * G τ :=
    hGev.mono fun _ hτ ↦ by simpa [Complex.real_smul, Complex.ofReal_pow] using hτ
  exact ⟨G, hG, (taylorCoeffAtZero_of_eventuallyEq_pow_mul hG hGev').2.symm, hGev'⟩
private theorem curveCoeff_deriv_at_minRadialDeg {z : ℝ → C2} {P : WeightVec} {u₁ v₁ : ℝ → ℂ}
    (hu₁ : AnalyticAt ℝ u₁ 0) (hv₁ : AnalyticAt ℝ v₁ 0)
    (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    {f : MixedPolynomial} (hf0 : evalMixed f 0 = 0) (hf : f ≠ 0) :
    (minRadialDegNat P f : ℂ) * curveCoeff z f (minRadialDegNat P f) =
      (P.p1 : ℂ) * u₁ 0 * evalMixed (pderivU (faceFunction P f)) (mkC2 (u₁ 0) (v₁ 0)) +
        (P.p1 : ℂ) * conj (u₁ 0) * evalMixed (pderivUbar (faceFunction P f)) (mkC2 (u₁ 0) (v₁ 0)) +
        (P.p2 : ℂ) * v₁ 0 * evalMixed (pderivV (faceFunction P f)) (mkC2 (u₁ 0) (v₁ 0)) +
        (P.p2 : ℂ) * conj (v₁ 0) *
          evalMixed (pderivVbar (faceFunction P f)) (mkC2 (u₁ 0) (v₁ 0)) := by
  have hz := analyticAt_of_coord_pow_mul hu₁ hv₁ hzu hzv; set d := minRadialDegNat P f
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero
    (minRadialDegNat_pos_of_evalMixed_zero (P := P) hf0 hf).ne'
  obtain ⟨wu, hwu_an, hwu0, hwu_ev⟩ := deriv_analytic_factor_pow P.hp1 hu₁ hzu
  obtain ⟨wv, hwv_an, hwv0, hwv_ev⟩ := deriv_analytic_factor_pow P.hp2 hv₁ hzv
  have hconj_d (j : Fin 2) : (fun τ ↦ deriv (fun s ↦ conj (z s j)) τ) =ᶠ[𝓝 0]
      fun τ ↦ conj (deriv (fun s ↦ z s j) τ) := by
    filter_upwards [hz.eventually_analyticAt] with τ hτ
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ
      (analyticAt_coord_C2 j hτ).differentiableAt.hasDerivAt).deriv
  have hwub_ev : (fun τ ↦ deriv (fun s ↦ conj (z s 0)) τ) =ᶠ[𝓝 0]
      fun τ ↦ (τ : ℂ) ^ (P.p1 - 1) * conj (wu τ) := by
    filter_upwards [hconj_d 0, hwu_ev] with τ h1 h2; simp [h1, h2]
  have hwvb_ev : (fun τ ↦ deriv (fun s ↦ conj (z s 1)) τ) =ᶠ[𝓝 0]
      fun τ ↦ (τ : ℂ) ^ (P.p2 - 1) * conj (wv τ) := by
    filter_upwards [hconj_d 1, hwv_ev] with τ h1 h2; simp [h1, h2]
  let v0 : Fin 4 → ℂ := ![u₁ 0, conj (u₁ 0), v₁ 0, conj (v₁ 0)]
  let t : Fin 4 → ℝ → ℂ := fun i τ ↦
    evalMixed (MvPolynomial.pderiv i f) (z τ) * deriv (fun s ↦ evalAssign (z s) i) τ
  have hterm (i : Fin 4) (w : ℝ → ℂ) (hw_an : AnalyticAt ℝ w 0)
      (hw0 : w 0 = (varWeight P i : ℂ) * v0 i)
      (hderiv_ev : (fun τ ↦ deriv (fun s ↦ evalAssign (z s) i) τ) =ᶠ[𝓝 0]
        fun τ ↦ (τ : ℂ) ^ (varWeight P i - 1) * w τ) :
      taylorCoeffAtZero (t i) (d - 1) = (varWeight P i : ℂ) * v0 i *
          evalMixed (MvPolynomial.pderiv i (faceFunction P f)) (mkC2 (u₁ 0) (v₁ 0)) ∧
        AnalyticAt ℝ (t i) 0 := by
    set g := MvPolynomial.pderiv i f; set wi := varWeight P i
    have hg_an := analyticAt_evalMixed_comp hz g; have hwi_pos := varWeight_pos P i
    refine ⟨?_, hg_an.mul ((analyticAt_ofReal_pow_mul (wi - 1) hw_an).congr hderiv_ev.symm)⟩
    by_cases hwi_le : wi ≤ d
    · have hdeg_le : ((d - wi : ℕ) : WithTop ℕ) ≤ minRadialDeg P g := by
        have hle_d : (d : WithTop ℕ) ≤ minRadialDeg P g + (wi : WithTop ℕ) := by
          simpa [d, minRadialDeg_of_ne_zero hf] using minRadialDeg_le_pderiv_add P i f
        by_cases hg0 : g = 0
        · simp [hg0]
        · rw [minRadialDeg_of_ne_zero hg0, ← Nat.cast_add] at hle_d
          rw [minRadialDeg_of_ne_zero hg0]
          have hle_nat : d ≤ minRadialDegNat P g + wi := by exact_mod_cast hle_d
          exact_mod_cast (by omega : d - wi ≤ minRadialDegNat P g)
      obtain ⟨hord_le, hg_dwi⟩ := curveCoeff_homogPart_of_le hu₁ hv₁ hzu hzv g hdeg_le
      obtain ⟨G, hG_an, hGc, hG_ev'⟩ := factor_of_le_curveOrder hz hord_le
      have hprod_ev : t i =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ (d - 1) * (G τ * w τ) := by
        filter_upwards [hG_ev', hderiv_ev] with τ h1 h2; dsimp only [t]
        rw [h1, h2, show ((τ : ℂ) ^ (d - wi) * G τ) * ((τ : ℂ) ^ (wi - 1) * w τ) =
          ((τ : ℂ) ^ (d - wi) * (τ : ℂ) ^ (wi - 1)) * (G τ * w τ) by ring,
          ← pow_add, show (d - wi) + (wi - 1) = d - 1 by omega]
      rw [(taylorCoeffAtZero_of_eventuallyEq_pow_mul (hG_an.mul hw_an) hprod_ev).2, Pi.mul_apply,
        hGc, hg_dwi, hw0, faceFunction_eq_homogPart, pderiv_homogPart, ite_eq_left hwi_le]; ring
    · have hprod_ev : t i =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ (wi - 1) * (evalMixed g (z τ) * w τ) := by
        filter_upwards [hderiv_ev] with τ h2; dsimp only [t]; rw [h2]; ring
      rw [(taylorCoeffAtZero_of_eventuallyEq_pow_mul (hg_an.mul hw_an) hprod_ev).1 (d - 1)
        (by omega), faceFunction_eq_homogPart, pderiv_homogPart, ite_eq_right hwi_le,
        evalMixed_zero, mul_zero]
  have hterm_all (i : Fin 4) : taylorCoeffAtZero (t i) (d - 1) = (varWeight P i : ℂ) * v0 i *
      evalMixed (MvPolynomial.pderiv i (faceFunction P f)) (mkC2 (u₁ 0) (v₁ 0)) ∧
      AnalyticAt ℝ (t i) 0 := by
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · exact hterm 0 wu hwu_an (by simpa [v0] using hwu0)
        (by simpa [evalAssign_zero, varWeight_zero] using hwu_ev)
    · exact hterm 1 (fun τ ↦ conj (wu τ)) (analyticAt_conj_real hwu_an)
        (by simp [v0, hwu0]) (by simpa [evalAssign_one, varWeight_one] using hwub_ev)
    · exact hterm 2 wv hwv_an (by simpa [v0] using hwv0)
        (by simpa [evalAssign_two, varWeight_two] using hwv_ev)
    · exact hterm 3 (fun τ ↦ conj (wv τ)) (analyticAt_conj_real hwv_an)
        (by simp [v0, hwv0]) (by simpa [evalAssign_three, varWeight_three] using hwvb_ev)
    · omega
  have hev_deriv : (fun τ : ℝ ↦ deriv (fun s ↦ evalMixed f (z s)) τ) =ᶠ[𝓝 0]
      fun τ : ℝ ↦ ∑ i : Fin 4, t i τ := by
    filter_upwards [hz.eventually_analyticAt, hconj_d 0, hconj_d 1] with τ hτ hc0d hc1d
    have hzd : HasDerivAt z (deriv z τ) τ := hτ.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s ↦ evalMixed f (z s)) _ τ :=
      (hasFDerivAt_evalMixed f (z τ)).comp_hasDerivAt τ hzd
    have hproj (j : Fin 2) : HasDerivAt (fun s ↦ z s j) ((deriv z τ) j) τ :=
      ((EuclideanSpace.proj j : C2 →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hzd
    rw [hcomp.deriv, ← fderiv_evalMixed f (z τ), fderiv_evalMixed_apply, Fin.sum_univ_four]
    simp only [t, ← pderivU_def, ← pderivUbar_def, ← pderivV_def, ← pderivVbar_def,
      evalAssign_zero, evalAssign_one, evalAssign_two, evalAssign_three]
    rw [hc0d, hc1d, (hproj 0).deriv, (hproj 1).deriv]
  have hderiv_coeff : (d : ℂ) * curveCoeff z f d =
      taylorCoeffAtZero (fun τ ↦ ∑ i : Fin 4, t i τ) (d - 1) := by
    have hsucc : iteratedDeriv (d' + 1) (fun τ ↦ evalMixed f (z τ)) =
        iteratedDeriv d' (deriv (fun τ ↦ evalMixed f (z τ))) := iteratedDeriv_succ'
    have hfac : ((d'.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d')
    have hk1 : ((d' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d')
    rw [show d = d' + 1 from hd', show d' + 1 - 1 = d' by omega, curveCoeff, congrFun hsucc 0,
      (hev_deriv.iteratedDeriv d').eq_of_nhds, taylorCoeffAtZero, Nat.factorial_succ, Nat.cast_mul]
    push_cast; field_simp [hfac, hk1]
  rw [hderiv_coeff, taylorCoeffAtZero_sum Finset.univ (fun i _ ↦ (hterm_all i).2) (d - 1),
    Fin.sum_univ_four, (hterm_all 0).1, (hterm_all 1).1, (hterm_all 2).1, (hterm_all 3).1]
  simp only [v0, varWeight_zero, varWeight_one, varWeight_two, varWeight_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← pderivU_def, ← pderivUbar_def,
    ← pderivV_def, ← pderivVbar_def]
private theorem hermitian_euler_identity {P : WeightVec} {a b : ℂ} {z : ℝ → C2}
    (hz : AnalyticAt ℝ z 0) {f : MixedPolynomial} (hd_le : minRadialDegNat P f ≤ curveOrderNat z f)
    (heuler : (minRadialDegNat P f : ℂ) * curveCoeff z f (minRadialDegNat P f) =
      (P.p1 : ℂ) * a * evalMixed (pderivU (faceFunction P f)) (mkC2 a b) +
        (P.p1 : ℂ) * conj a * evalMixed (pderivUbar (faceFunction P f)) (mkC2 a b) +
        (P.p2 : ℂ) * b * evalMixed (pderivV (faceFunction P f)) (mkC2 a b) +
        (P.p2 : ℂ) * conj b * evalMixed (pderivVbar (faceFunction P f)) (mkC2 a b)) :
    ((P.p1 : ℂ) * conj a * evalMixed (milnorW1 f P (curveLeadCoeff z f)) (mkC2 a b) +
      (P.p2 : ℂ) * conj b * evalMixed (milnorW2 f P (curveLeadCoeff z f)) (mkC2 a b)).re = 0 := by
  set α := curveLeadCoeff z f; set z₀ := mkC2 a b
  let A : ℂ := (P.p1 : ℂ) * a * evalMixed (pderivU (faceFunction P f)) z₀ +
    (P.p2 : ℂ) * b * evalMixed (pderivV (faceFunction P f)) z₀
  let B : ℂ := (P.p1 : ℂ) * conj a * evalMixed (pderivUbar (faceFunction P f)) z₀ +
    (P.p2 : ℂ) * conj b * evalMixed (pderivVbar (faceFunction P f)) z₀
  have heq_AB : (minRadialDegNat P f : ℂ) * curveCoeff z f (minRadialDegNat P f) = A + B := by
    simpa [A, B, z₀] using heuler.trans (by ring)
  have hmain : (P.p1 : ℂ) * conj a * evalMixed (milnorW1 f P α) z₀ +
      (P.p2 : ℂ) * conj b * evalMixed (milnorW2 f P α) z₀ =
      Complex.I * α * conj A - Complex.I * conj α * B := by
    rw [milnorW1_eq_pderiv_faceFunction, milnorW2_eq_pderiv_faceFunction]
    simp only [evalMixed_mul, evalMixed_C, evalMixed_sub, evalMixed_conjMixed, map_mul, map_add,
      Complex.conj_natCast, A, B, z₀]; ring
  have h1 : (Complex.I * α * conj A).re =
      (Complex.I * α * conj (A + B) - Complex.I * α * conj B).re := by
    congr 1; simp [map_add]; ring
  have h2 : (Complex.I * α * conj B).re = -(Complex.I * conj α * B).re := by
    rw [← Complex.conj_re (Complex.I * α * conj B)]; simp [map_mul, Complex.conj_I]
  have h3 : (Complex.I * α * conj (A + B)).re = 0 := by
    rw [← heq_AB]
    by_cases htop : curveOrder z f = ⊤
    · simp [α, curveLeadCoeff, htop]
    · rcases eq_or_lt_of_le hd_le with heq | hlt
      · have hcd : curveCoeff z f (minRadialDegNat P f) = α := by
          dsimp only [α]; rw [curveLeadCoeff_of_ne_top htop, heq]
        have heq_r : Complex.I * α * ((minRadialDegNat P f : ℂ) * conj α) =
            Complex.I * Complex.ofReal ((minRadialDegNat P f : ℝ) * ‖α‖ ^ 2) := by
          rw [show Complex.I * α * ((minRadialDegNat P f : ℂ) * conj α) =
            Complex.I * ((minRadialDegNat P f : ℂ) * conj α * (((1 : ℝ) : ℂ) * α)) by
            push_cast; ring, nat_real_conj_mul_self]; simp
        rw [hcd, map_mul, Complex.conj_natCast, heq_r, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
      · simp [((curveOrder_eq_nat_iff hz).mp (coe_curveOrderNat htop).symm).1 _ hlt]
  rw [hmain, Complex.sub_re, h1, Complex.sub_re, h3, zero_sub, h2]; ring
private theorem real_ratio_of_factor {W₁ u₁ : ℝ → ℂ} {n p : ℕ}
    (hW : AnalyticAt ℝ W₁ 0) (hu : AnalyticAt ℝ u₁ 0) (hW0 : W₁ 0 ≠ 0) (hu0 : u₁ 0 ≠ 0)
    (hratio : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ lam : ℝ,
      (lam : ℂ) * ((τ : ℂ) ^ p * u₁ τ) = (τ : ℂ) ^ n * W₁ τ) :
    ∃ lam₀ : ℝ, lam₀ ≠ 0 ∧ W₁ 0 = (lam₀ : ℂ) * u₁ 0 := by
  have him : (W₁ 0 / u₁ 0).im = 0 := by
    have hpow : ∀ᶠ τ : ℝ in 𝓝[>] 0, (W₁ τ / u₁ τ).im = 0 := by
      filter_upwards [hratio, hu.continuousAt.continuousWithinAt.eventually_ne hu0,
        self_mem_nhdsWithin] with τ ⟨lam, h1⟩ huτ (hτ : 0 < τ)
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      have h1' : W₁ τ / u₁ τ = (lam : ℂ) * ((τ : ℂ) ^ p / (τ : ℂ) ^ n) := by
        field_simp [huτ, pow_ne_zero p hτc, pow_ne_zero n hτc]; linear_combination -h1
      rw [h1', show (lam : ℂ) * ((τ : ℂ) ^ p / (τ : ℂ) ^ n) =
        ((lam * (τ ^ p / τ ^ n) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
    exact tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.continuousAt.comp
      (hW.continuousAt.div hu.continuousAt hu0)).continuousWithinAt tendsto_const_nhds hpow
  have hreal : W₁ 0 / u₁ 0 = ((W₁ 0 / u₁ 0).re : ℂ) := Complex.ext rfl (by simp [him])
  exact ⟨(W₁ 0 / u₁ 0).re, fun h0 ↦
    hW0 ((div_eq_zero_iff.mp (by rw [hreal, h0, Complex.ofReal_zero])).resolve_right hu0),
    by rw [← hreal, div_mul_cancel₀ _ hu0]⟩
private theorem milnorW_lead_real_mul_sign {f : MixedPolynomial} {z : ℝ → C2}
    (hz : AnalyticAt ℝ z 0) (h1_ntop : curveOrder z (milnorArgPolyU f) ≠ ⊤)
    (h2_ntop : curveOrder z (milnorArgPolyV f) ≠ ⊤)
    {n₁ n₂ : ℕ} (hn₁ : curveOrderNat z (milnorArgPolyU f) = n₁)
    (hn₂ : curveOrderNat z (milnorArgPolyV f) = n₂) {P : WeightVec} {u₁ v₁ : ℝ → ℂ}
    (hu₁ : AnalyticAt ℝ u₁ 0) (hv₁ : AnalyticAt ℝ v₁ 0) (hu₁0 : u₁ 0 ≠ 0) (hv₁0 : v₁ 0 ≠ 0)
    (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    (hzm : ∀ᶠ τ : ℝ in 𝓝[>] 0, z τ ∈ milnorSetArg f) :
    ((n₁ : ℤ) - P.p1 = (n₂ : ℤ) - P.p2) ∧ ∃ lam₀ : ℝ, lam₀ ≠ 0 ∧
      curveLeadCoeff z (milnorArgPolyU f) = (lam₀ : ℂ) * u₁ 0 ∧
      curveLeadCoeff z (milnorArgPolyV f) = (lam₀ : ℂ) * v₁ 0 := by
  obtain ⟨W₁, hW₁_an, hW₁_0, hW₁_ne, hW₁_ev⟩ := exists_analyticAt_factor_curveOrder hz h1_ntop
  obtain ⟨W₂, hW₂_an, hW₂_0, hW₂_ne, hW₂_ev⟩ := exists_analyticAt_factor_curveOrder hz h2_ntop
  rw [hn₁] at hW₁_ev; rw [hn₂] at hW₂_ev
  have hratio_ev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∃ lam : ℝ, (lam : ℂ) * ((τ : ℂ) ^ P.p1 * u₁ τ) = (τ : ℂ) ^ n₁ * W₁ τ ∧
        (lam : ℂ) * ((τ : ℂ) ^ P.p2 * v₁ τ) = (τ : ℂ) ^ n₂ * W₂ τ := by
    filter_upwards [hzm, hzu.filter_mono nhdsWithin_le_nhds, hzv.filter_mono nhdsWithin_le_nhds,
      hW₁_ev.filter_mono nhdsWithin_le_nhds, hW₂_ev.filter_mono nhdsWithin_le_nhds]
      with τ hm h0 h1 h1w h2w
    obtain ⟨_, lam, hlam⟩ := mem_milnorSetArg_iff.mp hm
    have hc0 := congrArg (· 0) hlam; have hc1 := congrArg (· 1) hlam
    simp only [PiLp.smul_apply, Complex.real_smul, mkC2_zero, ← evalMixed_milnorArgPolyU] at hc0
    simp only [PiLp.smul_apply, Complex.real_smul, mkC2_one, ← evalMixed_milnorArgPolyV] at hc1
    exact ⟨lam, by rw [← h0, hc0, h1w], by rw [← h1, hc1, h2w]⟩
  have hcross : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      (τ : ℂ) ^ (n₁ + P.p2) * (W₁ τ * v₁ τ) = (τ : ℂ) ^ (n₂ + P.p1) * (W₂ τ * u₁ τ) := by
    filter_upwards [hratio_ev] with τ ⟨lam, h1, h2⟩
    calc (τ : ℂ) ^ (n₁ + P.p2) * (W₁ τ * v₁ τ)
        = ((τ : ℂ) ^ n₁ * W₁ τ) * ((τ : ℂ) ^ P.p2 * v₁ τ) := by rw [pow_add]; ring
      _ = ((lam : ℂ) * ((τ : ℂ) ^ P.p2 * v₁ τ)) * ((τ : ℂ) ^ P.p1 * u₁ τ) := by rw [← h1]; ring
      _ = (τ : ℂ) ^ (n₂ + P.p1) * (W₂ τ * u₁ τ) := by rw [h2, pow_add]; ring
  have hno_lt {a b : ℕ} {F G : ℝ → ℂ} (hlt : a < b) (hF : AnalyticAt ℝ F 0)
      (hG : AnalyticAt ℝ G 0) (hF0 : F 0 ≠ 0)
      (heq : ∀ᶠ τ : ℝ in 𝓝[>] 0, (τ : ℂ) ^ a * F τ = (τ : ℂ) ^ b * G τ) : False := by
    have hk : 0 < b - a := Nat.sub_pos_of_lt hlt
    have hr : Tendsto (fun τ : ℝ ↦ (τ : ℂ) ^ (b - a) * G τ) (𝓝[>] 0) (𝓝 0) :=
      (show ((0 : ℝ) : ℂ) ^ (b - a) * G 0 = 0 by simp [hk.ne']) ▸
        ((Complex.continuous_ofReal.continuousAt.pow _).mul hG.continuousAt).continuousWithinAt
    refine hF0 (tendsto_nhds_unique_of_eventuallyEq hF.continuousAt.continuousWithinAt hr ?_)
    filter_upwards [heq, self_mem_nhdsWithin] with τ hτ (hpos : 0 < τ)
    refine mul_left_cancel₀ (pow_ne_zero a (Complex.ofReal_ne_zero.mpr hpos.ne')) ?_
    rw [hτ, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
  have hord_cross : n₁ + P.p2 = n₂ + P.p1 ∧ W₁ 0 * v₁ 0 = W₂ 0 * u₁ 0 := by
    rcases lt_trichotomy (n₁ + P.p2) (n₂ + P.p1) with hlt | heq | hgt
    · exact absurd hcross (hno_lt hlt (hW₁_an.mul hv₁) (hW₂_an.mul hu₁) (mul_ne_zero hW₁_ne hv₁0))
    · have hev : (fun τ ↦ W₁ τ * v₁ τ) =ᶠ[𝓝[>] 0] fun τ ↦ W₂ τ * u₁ τ := by
        filter_upwards [hcross, self_mem_nhdsWithin] with τ hτ (hpos : 0 < τ)
        exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')) (heq ▸ hτ)
      exact ⟨heq, tendsto_nhds_unique_of_eventuallyEq
        (hW₁_an.continuousAt.mul hv₁.continuousAt).continuousWithinAt
        (hW₂_an.continuousAt.mul hu₁.continuousAt).continuousWithinAt hev⟩
    · exact absurd (hcross.mono fun _ h ↦ h.symm)
        (hno_lt hgt (hW₂_an.mul hu₁) (hW₁_an.mul hv₁) (mul_ne_zero hW₂_ne hu₁0))
  obtain ⟨lam₀, hre_ne, hW1_eq⟩ := real_ratio_of_factor hW₁_an hu₁ hW₁_ne hu₁0
    (hratio_ev.mono fun _ ⟨lam, h1, _⟩ ↦ ⟨lam, h1⟩)
  refine ⟨by omega, lam₀, hre_ne, hW₁_0.symm.trans hW1_eq, ?_⟩
  rw [← hW₂_0]; have h2 := hord_cross.2; rw [hW1_eq] at h2
  exact mul_right_cancel₀ hu₁0 (by linear_combination -h2)
private theorem exists_pow_factor_coord_pos {u : ℝ → ℂ} (hu_an : AnalyticAt ℝ u 0)
    (hu0 : u 0 = 0) (hne : ¬ ∀ᶠ τ : ℝ in 𝓝 0, u τ = 0) :
    ∃ (p : ℕ) (u₁ : ℝ → ℂ), 0 < p ∧ AnalyticAt ℝ u₁ 0 ∧ u₁ 0 ≠ 0 ∧
      u =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ p * u₁ τ := by
  obtain ⟨p, u₁, hu₁_an, hu₁0, hev⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hu_an).mpr hne
  have hp_pos : 0 < p := by
    by_contra hp0; have h0 := hev.self_of_nhds; simp [show p = 0 by omega, hu0] at h0
    exact hu₁0 h0.symm
  exact ⟨p, u₁, hp_pos, hu₁_an, hu₁0, hev.mono fun τ hτ ↦ by simpa [Complex.real_smul] using hτ⟩
private theorem curveCoeff_milnorArgPolyU_eq {z : ℝ → C2} (hz : AnalyticAt ℝ z 0)
    {P : WeightVec} {u₁ v₁ : ℝ → ℂ} (hu₁ : AnalyticAt ℝ u₁ 0) (hv₁ : AnalyticAt ℝ v₁ 0)
    (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    (f : MixedPolynomial) (hq_ntop : curveOrder z f ≠ ⊤)
    {k : ℕ} (hk_le : (k : WithTop ℕ) ≤ milnorD1 P f) :
    (∀ j < curveOrderNat z f + k, curveCoeff z (milnorArgPolyU f) j = 0) ∧
      curveCoeff z (milnorArgPolyU f) (curveOrderNat z f + k) =
        Complex.I * (curveLeadCoeff z f *
          conj (evalMixed (homogPart P k (pderivU f)) (mkC2 (u₁ 0) (v₁ 0))) -
          conj (curveLeadCoeff z f) *
            evalMixed (homogPart P k (pderivUbar f)) (mkC2 (u₁ 0) (v₁ 0))) := by
  set q := curveOrderNat z f
  obtain ⟨F, hF_an, hF0, _, hF_ev⟩ := exists_analyticAt_factor_curveOrder hz hq_ntop
  obtain ⟨hord1, heval1⟩ := curveCoeff_homogPart_of_le hu₁ hv₁ hzu hzv (conjMixed (pderivU f))
    (by rw [minRadialDeg_conjMixed]; exact le_trans hk_le (min_le_left _ _))
  obtain ⟨hord2, heval2⟩ := curveCoeff_homogPart_of_le hu₁ hv₁ hzu hzv (pderivUbar f)
    (le_trans hk_le (min_le_right _ _))
  obtain ⟨G₁, hG₁_an, hG1_c, hG₁_ev⟩ := factor_of_le_curveOrder hz hord1
  obtain ⟨G₂, hG₂_an, hG2_c, hG₂_ev⟩ := factor_of_le_curveOrder hz hord2
  have hW_ev : (fun τ ↦ evalMixed (milnorArgPolyU f) (z τ)) =ᶠ[𝓝 0]
      fun τ ↦ (τ : ℂ) ^ (q + k) * (Complex.I * (F τ * G₁ τ - conj (F τ) * G₂ τ)) := by
    filter_upwards [hF_ev, hG₁_ev, hG₂_ev] with τ hFτ hG1τ hG2τ
    rw [evalMixed_milnorArgPolyU, hFτ,
      show conj (evalMixed (pderivU f) (z τ)) = (τ : ℂ) ^ k * G₁ τ by simpa using hG1τ,
      hG2τ, map_mul, map_pow, Complex.conj_ofReal, pow_add]
    change Complex.I * ((τ : ℂ) ^ q * F τ * ((τ : ℂ) ^ k * G₁ τ) -
      (τ : ℂ) ^ q * conj (F τ) * ((τ : ℂ) ^ k * G₂ τ)) = _; ring
  have hW_an : AnalyticAt ℝ (fun τ ↦ Complex.I * (F τ * G₁ τ - conj (F τ) * G₂ τ)) 0 :=
    (analyticAt_const (v := Complex.I)).mul
      ((hF_an.mul hG₁_an).sub ((analyticAt_conj_real hF_an).mul hG₂_an))
  obtain ⟨h0_below, hlead⟩ := taylorCoeffAtZero_of_eventuallyEq_pow_mul hW_an hW_ev
  refine ⟨fun j hj ↦ by simpa [curveCoeff_eq_taylorCoeff] using h0_below j hj, ?_⟩
  change taylorCoeffAtZero (fun τ ↦ evalMixed (milnorArgPolyU f) (z τ)) (q + k) = _
  rw [hlead, hF0, hG1_c, heval1, homogPart_conjMixed, evalMixed_conjMixed, hG2_c, heval2]
private theorem milnorW1_coeff_eq {f : MixedPolynomial} {P : WeightVec}
    (z : ℝ → C2) (hz : AnalyticAt ℝ z 0) {u₁ v₁ : ℝ → ℂ} (hu₁ : AnalyticAt ℝ u₁ 0)
    (hv₁ : AnalyticAt ℝ v₁ 0) (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    (hf : f ≠ 0) (hq : curveOrder z f ≠ ⊤) :
    (P.p1 ≤ minRadialDegNat P f →
      (∀ j < curveOrderNat z f + (minRadialDegNat P f - P.p1),
        curveCoeff z (milnorArgPolyU f) j = 0) ∧
        curveCoeff z (milnorArgPolyU f) (curveOrderNat z f + (minRadialDegNat P f - P.p1)) =
          evalMixed (milnorW1 f P (curveLeadCoeff z f)) (mkC2 (u₁ 0) (v₁ 0))) ∧
    (minRadialDegNat P f < P.p1 →
      evalMixed (milnorW1 f P (curveLeadCoeff z f)) (mkC2 (u₁ 0) (v₁ 0)) = 0) := by
  let d := minRadialDegNat P f
  refine ⟨fun hle ↦ ?_, fun hlt ↦ by
    rw [milnorW1_eq_untruncated, ite_eq_right (not_le_of_gt hlt), evalMixed_zero]⟩
  have hk_part (i : Fin 4) (hi : varWeight P i = P.p1) :
      ((d - P.p1 : ℕ) : WithTop ℕ) ≤ minRadialDeg P (MvPolynomial.pderiv i f) := by
    have h0 := minRadialDeg_le_pderiv_add P i f; simp only [hi, minRadialDeg_of_ne_zero hf] at h0
    by_cases hg : MvPolynomial.pderiv i f = 0
    · simp [hg]
    · rw [minRadialDeg_of_ne_zero hg] at h0 ⊢
      have hn0 : d ≤ minRadialDegNat P (MvPolynomial.pderiv i f) + P.p1 := by exact_mod_cast h0
      exact_mod_cast (by omega : d - P.p1 ≤ minRadialDegNat P (MvPolynomial.pderiv i f))
  have hk_le : ((d - P.p1 : ℕ) : WithTop ℕ) ≤ milnorD1 P f :=
    le_min (by rw [pderivU_def]; exact hk_part 0 (varWeight_zero P))
      (by rw [pderivUbar_def]; exact hk_part 1 (varWeight_one P))
  obtain ⟨h0, hlead⟩ := curveCoeff_milnorArgPolyU_eq hz hu₁ hv₁ hzu hzv f hq hk_le
  refine ⟨h0, ?_⟩; rw [hlead, milnorW1_eq_untruncated, ite_eq_left hle]
  simp [d, evalMixed_mul, evalMixed_C, evalMixed_sub, evalMixed_conjMixed]
private theorem milnorW1Tilde_coeff_eq {f : MixedPolynomial} {P : WeightVec}
    (z : ℝ → C2) (hz : AnalyticAt ℝ z 0) {u₁ v₁ : ℝ → ℂ} (hu₁ : AnalyticAt ℝ u₁ 0)
    (hv₁ : AnalyticAt ℝ v₁ 0) (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    (hq : curveOrder z f ≠ ⊤) (hd1 : milnorD1 P f ≠ ⊤) :
    (∀ j < curveOrderNat z f + milnorD1Nat P f, curveCoeff z (milnorArgPolyU f) j = 0) ∧
      curveCoeff z (milnorArgPolyU f) (curveOrderNat z f + milnorD1Nat P f) =
        evalMixed (milnorW1Tilde f P (curveLeadCoeff z f)) (mkC2 (u₁ 0) (v₁ 0)) := by
  obtain ⟨h0, hlead⟩ := curveCoeff_milnorArgPolyU_eq hz hu₁ hv₁ hzu hzv f hq
    (coe_milnorD1Nat_of_ne_top hd1).le
  refine ⟨h0, ?_⟩; rw [hlead, milnorW1Tilde_eq_untruncated]
  simp [evalMixed_mul, evalMixed_C, evalMixed_sub, evalMixed_conjMixed]
private theorem swap_curveOrder (z : ℝ → C2) (f : MixedPolynomial) :
    curveOrder (fun τ ↦ swapC2 (z τ)) (swapUV f) = curveOrder z f := by simp [curveOrder]
private theorem swap_curveOrderNat (z : ℝ → C2) (f : MixedPolynomial) :
    curveOrderNat (fun τ ↦ swapC2 (z τ)) (swapUV f) = curveOrderNat z f := by
  simp [curveOrderNat, curveOrder]
private theorem swap_curveLeadCoeff (z : ℝ → C2) (f : MixedPolynomial) :
    curveLeadCoeff (fun τ ↦ swapC2 (z τ)) (swapUV f) = curveLeadCoeff z f := by
  rw [curveLeadCoeff, curveLeadCoeff, swap_curveOrder, swap_curveOrderNat]; simp [curveCoeff]
private theorem milnorW2_coeff_eq {f : MixedPolynomial} {P : WeightVec}
    (z : ℝ → C2) (hz : AnalyticAt ℝ z 0) {u₁ v₁ : ℝ → ℂ} (hu₁ : AnalyticAt ℝ u₁ 0)
    (hv₁ : AnalyticAt ℝ v₁ 0) (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    (hf : f ≠ 0) (hq : curveOrder z f ≠ ⊤) :
    (P.p2 ≤ minRadialDegNat P f →
      (∀ j < curveOrderNat z f + (minRadialDegNat P f - P.p2),
        curveCoeff z (milnorArgPolyV f) j = 0) ∧
        curveCoeff z (milnorArgPolyV f) (curveOrderNat z f + (minRadialDegNat P f - P.p2)) =
          evalMixed (milnorW2 f P (curveLeadCoeff z f)) (mkC2 (u₁ 0) (v₁ 0))) ∧
    (minRadialDegNat P f < P.p2 →
      evalMixed (milnorW2 f P (curveLeadCoeff z f)) (mkC2 (u₁ 0) (v₁ 0)) = 0) := by
  have h := milnorW1_coeff_eq (f := swapUV f) (P := swapWeight P) (fun τ ↦ swapC2 (z τ))
    (analyticAt_swapC2_comp hz) hv₁ hu₁ (by simpa using hzv) (by simpa using hzu)
    (swapUV_eq_zero_iff.not.mpr hf) (by simpa [swap_curveOrder] using hq)
  have hw (j : ℕ) : curveCoeff (fun τ ↦ swapC2 (z τ)) (milnorArgPolyU (swapUV f)) j =
      curveCoeff z (milnorArgPolyV f) j := by simp [curveCoeff]
  simpa only [minRadialDegNat_swapUV, swapWeight_p1, swap_curveOrderNat, swap_curveLeadCoeff, hw,
    milnorW1_swapUV, evalMixed_swapUV, swapC2_mkC2] using h
private theorem milnorW2Tilde_coeff_eq {f : MixedPolynomial} {P : WeightVec}
    (z : ℝ → C2) (hz : AnalyticAt ℝ z 0) {u₁ v₁ : ℝ → ℂ} (hu₁ : AnalyticAt ℝ u₁ 0)
    (hv₁ : AnalyticAt ℝ v₁ 0) (hzu : (fun τ ↦ z τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hzv : (fun τ ↦ z τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    (hq : curveOrder z f ≠ ⊤) (hd2 : milnorD2 P f ≠ ⊤) :
    (∀ j < curveOrderNat z f + milnorD2Nat P f, curveCoeff z (milnorArgPolyV f) j = 0) ∧
      curveCoeff z (milnorArgPolyV f) (curveOrderNat z f + milnorD2Nat P f) =
        evalMixed (milnorW2Tilde f P (curveLeadCoeff z f)) (mkC2 (u₁ 0) (v₁ 0)) := by
  have h := milnorW1Tilde_coeff_eq (f := swapUV f) (P := swapWeight P) (fun τ ↦ swapC2 (z τ))
    (analyticAt_swapC2_comp hz) hv₁ hu₁ (by simpa using hzv) (by simpa using hzu)
    (by simpa [swap_curveOrder] using hq) (by simpa [milnorD1_swapUV] using hd2)
  have hw (j : ℕ) : curveCoeff (fun τ ↦ swapC2 (z τ)) (milnorArgPolyU (swapUV f)) j =
      curveCoeff z (milnorArgPolyV f) j := by simp [curveCoeff]
  simpa only [milnorD1Nat_swapUV, swap_curveOrderNat, swap_curveLeadCoeff, hw, milnorW1Tilde_swapUV,
    evalMixed_swapUV, swapC2_mkC2] using h
private theorem isVConvenient_of_not_eventually_u0 {g : MixedPolynomial} {c : ℝ → C2}
    (hg0 : evalMixed g 0 = 0) (hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg g)
    (hcu0 : ∀ᶠ τ : ℝ in 𝓝 0, c τ 0 = 0) : IsVConvenient g := by
  by_contra hnv
  have hru : restrictUZero g = 0 := by
    rw [← radialSupport_eq_empty_iff, radialSupport_restrictUZero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hw rfl; rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
    · exact zero_zero_notMem_radialSupport_of_evalMixed_zero hg0 hw
    · exact hnv ((isVConvenient_def g).mpr ⟨b, hb_pos, hw⟩)
  refine absurd_nhdsGT ?_
  filter_upwards [hcmem, hcu0.filter_mono nhdsWithin_le_nhds] with τ hm hu0
  have hcz := congrArg (fun q ↦ evalMixed q (c τ)) hru
  rw [evalMixed_restrictUZero, evalMixed_zero, show mkC2 0 (c τ 1) = c τ by rw [← hu0, mkC2_eta]]
    at hcz; exact (mem_milnorSetArg_iff.mp hm).1 hcz
private theorem exists_slope_gt_pderivV_ne_zero {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hf : f ≠ 0) (hvc : IsVConvenient f) {P : WeightVec}
    (hgt : (firstWeight f).slope < P.slope) :
    pderivV (faceFunction P f) ≠ 0 ∨ pderivVbar (faceFunction P f) ≠ 0 := by
  have hwL1 : (extremeVertexLeft f).1 = 0 := by
    obtain ⟨b, _, hb⟩ := (isVConvenient_def f).mp hvc
    rcases extremeVertexLeft_le hb with h | h <;> omega
  have hwL2_pos : 0 < (extremeVertexLeft f).2 := by
    by_contra h2; have heq0 : (extremeVertexLeft f).2 = 0 := by omega
    exact zero_zero_notMem_radialSupport_of_evalMixed_zero hf0
      ((Prod.ext hwL1 heq0 : extremeVertexLeft f = (0, 0)) ▸ extremeVertexLeft_mem hf)
  have hsupp : extremeVertexLeft f ∈ radialSupport (faceFunction P f) := by
    rw [radialSupport_faceFunction, faceSupport_eq_extremeVertexLeft_of_slope_gt hf hgt]; simp
  obtain ⟨m, hm, hexp⟩ := mem_radialSupport_iff.mp hsupp
  have hm2 : m 2 + m 3 = (extremeVertexLeft f).2 := by
    simpa [radialExp_snd] using congrArg Prod.snd hexp
  rcases (by omega : m 2 ≠ 0 ∨ m 3 ≠ 0) with h2 | h3
  · left; rw [pderivV_def]; intro hp0; have h0 := (pderiv_eq_zero_iff_notMem_vars 2 _).mp hp0
    rw [MvPolynomial.mem_vars_iff_mem_support] at h0
    exact h0 ⟨m, hm, Finsupp.mem_support_iff.mpr h2⟩
  · right; rw [pderivVbar_def]; intro hp0; have h0 := (pderiv_eq_zero_iff_notMem_vars 3 _).mp hp0
    rw [MvPolynomial.mem_vars_iff_mem_support] at h0
    exact h0 ⟨m, hm, Finsupp.mem_support_iff.mpr h3⟩
private theorem curveOrder_ne_top_of_mem_milnorSetArg {g : MixedPolynomial} {c : ℝ → C2}
    (hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg g) :
    curveOrder c g ≠ ⊤ := fun htop ↦ absurd_nhdsGT <| by
  filter_upwards [hcmem, (curveOrder_eq_top_iff.mp htop).filter_mono nhdsWithin_le_nhds]
    with τ hm h0; exact (mem_milnorSetArg_iff.mp hm).1 h0
private theorem curveOrder_and_lead_of_coeff_ne_zero {c : ℝ → C2} (hc_an : AnalyticAt ℝ c 0)
    {g : MixedPolynomial} {k : ℕ} {w : ℂ} (h0 : ∀ j < k, curveCoeff c g j = 0)
    (hk : curveCoeff c g k = w) (hw : w ≠ 0) :
    curveOrder c g ≠ ⊤ ∧ curveOrderNat c g = k ∧ curveLeadCoeff c g = w := by
  have hord : curveOrder c g = (k : ℕ∞) := (curveOrder_eq_nat_iff hc_an).mpr ⟨h0, hk ▸ hw⟩
  have hntop : curveOrder c g ≠ ⊤ := hord ▸ ENat.natCast_ne_top k
  have hnat : curveOrderNat c g = k := by rw [curveOrderNat, hord, ENat.toNat_natCast]
  exact ⟨hntop, hnat, by rw [curveLeadCoeff_of_ne_top hntop, hnat, hk]⟩
private theorem real_mul_of_milnorSetArg_u {f : MixedPolynomial} {c : ℝ → C2}
    (hc_an : AnalyticAt ℝ c 0) (hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg f)
    {p : ℕ} {u₁ : ℝ → ℂ} (hu₁ : AnalyticAt ℝ u₁ 0) (hu₁0 : u₁ 0 ≠ 0)
    (hcu : (fun τ ↦ c τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ p * u₁ τ)
    (hntop : curveOrder c (milnorArgPolyU f) ≠ ⊤) :
    ∃ lam₀ : ℝ, lam₀ ≠ 0 ∧ curveLeadCoeff c (milnorArgPolyU f) = (lam₀ : ℂ) * u₁ 0 := by
  obtain ⟨W, hW_an, hW0, hWne, hWev⟩ := exists_analyticAt_factor_curveOrder hc_an hntop
  obtain ⟨lam₀, hne_l, hW_eq⟩ := real_ratio_of_factor hW_an hu₁ hWne hu₁0 <| by
    filter_upwards [hcmem, hcu.filter_mono nhdsWithin_le_nhds,
      hWev.filter_mono nhdsWithin_le_nhds] with τ hm h0 hw
    obtain ⟨_, lam, hlam⟩ := mem_milnorSetArg_iff.mp hm; have hc0' := congrArg (· 0) hlam
    simp only [PiLp.smul_apply, Complex.real_smul, mkC2_zero, ← evalMixed_milnorArgPolyU] at hc0'
    exact ⟨lam, by rw [← h0, hc0', hw]⟩
  exact ⟨lam₀, hne_l, hW0.symm.trans hW_eq⟩
private theorem real_mul_of_milnorSetArg_v {f : MixedPolynomial} {c : ℝ → C2}
    (hc_an : AnalyticAt ℝ c 0) (hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg f)
    {p : ℕ} {v₁ : ℝ → ℂ} (hv₁ : AnalyticAt ℝ v₁ 0) (hv₁0 : v₁ 0 ≠ 0)
    (hcv : (fun τ ↦ c τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ p * v₁ τ)
    (hntop : curveOrder c (milnorArgPolyV f) ≠ ⊤) :
    ∃ lam₀ : ℝ, lam₀ ≠ 0 ∧ curveLeadCoeff c (milnorArgPolyV f) = (lam₀ : ℂ) * v₁ 0 := by
  simpa [swap_curveLeadCoeff, milnorArgPolyU_swapUV] using
    real_mul_of_milnorSetArg_u (f := swapUV f) (analyticAt_swapC2_comp hc_an)
      (hcmem.mono fun _ hm ↦ mem_milnorSetArg_swapUV_iff.mpr (by simpa using hm))
      hv₁ hv₁0 (by simpa using hcv) (by simpa [swap_curveOrder, milnorArgPolyU_swapUV] using hntop)
private theorem not_milnorSetArg_curve_of_isSIND_axis {g : MixedPolynomial} {c : ℝ → C2}
    (hg0 : evalMixed g 0 = 0) (hgsind : IsSIND g) (hc_an : AnalyticAt ℝ c 0) (hc0 : c 0 = 0)
    (hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg g ∧ c τ ≠ 0)
    (hcu0 : ∀ᶠ τ : ℝ in 𝓝 0, c τ 0 = 0) : False := by
  have hg : g ≠ 0 := hgsind.ne_zero
  have hcv_ne : ¬ ∀ᶠ τ : ℝ in 𝓝 0, c τ 1 = 0 := fun hcv0 ↦ absurd_nhdsGT <| by
    filter_upwards [hcmem, hcu0.filter_mono nhdsWithin_le_nhds,
      hcv0.filter_mono nhdsWithin_le_nhds] with τ ⟨_, hne⟩ hu hv
    exact hne (ext_C2 (by simpa using hu) (by simpa using hv))
  obtain ⟨p₂, v₁, hp₂_pos, hv₁_an, hv₁0, hcv_ev⟩ :=
    exists_pow_factor_coord_pos (analyticAt_coord_C2 1 hc_an) (by simp [hc0]) hcv_ne
  let p₁ : ℕ := (firstWeight g).p1 * p₂ + 1; let P := mkWeightVec p₁ p₂ (Nat.succ_pos _) hp₂_pos
  have hgt : (firstWeight g).slope < P.slope := by
    rw [WeightVec.slope_lt_iff]; simp only [P, mkWeightVec_p1, mkWeightVec_p2]
    exact lt_of_lt_of_le (by dsimp [p₁]; omega) (Nat.le_mul_of_pos_right p₁ (firstWeight g).hp2)
  have hc_not_top := curveOrder_ne_top_of_mem_milnorSetArg (hcmem.mono fun _ h ↦ h.1)
  have hvc := isVConvenient_of_not_eventually_u0 hg0 (hcmem.mono fun _ h ↦ h.1) hcu0
  set α := curveLeadCoeff c g
  have hα_ne : α ≠ 0 := (curveLeadCoeff_ne_zero_iff hc_an).mpr hc_not_top
  have hcu_pow : (fun τ ↦ c τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * (fun _ : ℝ ↦ (0 : ℂ)) τ :=
    hcu0.mono fun _ hτ ↦ by simp [hτ]
  have hcv_pow : (fun τ ↦ c τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ := by simpa [P] using hcv_ev
  have hW1_zero : ∀ᶠ τ : ℝ in 𝓝[>] 0, evalMixed (milnorArgPolyU g) (c τ) = 0 := by
    filter_upwards [hcmem, hcu0.filter_mono nhdsWithin_le_nhds] with τ ⟨hm, _⟩ hu0
    obtain ⟨_, lam, hlam⟩ := mem_milnorSetArg_iff.mp hm; have hc := congrArg (· 0) hlam
    simp only [PiLp.smul_apply, Complex.real_smul, mkC2_zero, ← evalMixed_milnorArgPolyU, hu0,
      mul_zero] at hc; exact hc.symm
  have hw1t_0 : evalMixed (milnorW1Tilde g P α) (mkC2 0 (v₁ 0)) = 0 := by
    by_cases hd1 : milnorD1 P g = ⊤
    · obtain ⟨hp1, hp1b⟩ := milnorD1_eq_top_iff.mp hd1
      rw [milnorW1Tilde_eq_untruncated]; simp [hp1, hp1b]
    · exact (milnorW1Tilde_coeff_eq c hc_an analyticAt_const hv₁_an hcu_pow hcv_pow
        hc_not_top hd1).2.symm.trans (curveCoeff_eq_zero_of_curveOrder_eq_top
          (curveOrder_eq_top_of_eventually_zero hc_an hW1_zero) _)
  obtain ⟨_, hd2_eq, _, hw2_eq⟩ :=
    milnorW2Tilde_eq_milnorW2_of_pderiv_ne_zero (exists_slope_gt_pderivV_ne_zero hg0 hg hvc hgt) α
  have hw2t_ne : evalMixed (milnorW2Tilde g P α) (mkC2 0 (v₁ 0)) ≠ 0 := fun hw2t_0 ↦ by
    have hsing := mem_singularSet_firstWeight_of_milnorWTilde_eq_zero hvc hgt hα_ne hw1t_0 hw2t_0
    simp only [mkC2_one] at hsing; exact Set.eq_empty_iff_forall_notMem.mp
      (isSIND_iff_effectiveWeights.mp hgsind).1 (mkC2 0 (v₁ 0)) ⟨hsing, by simpa using hv₁0⟩
  have hc2 := milnorW2Tilde_coeff_eq c hc_an analyticAt_const hv₁_an hcu_pow hcv_pow
    hc_not_top (by rw [hd2_eq]; exact WithTop.coe_ne_top)
  obtain ⟨h2_ntop, _, hlead2⟩ := curveOrder_and_lead_of_coeff_ne_zero hc_an hc2.1 hc2.2 hw2t_ne
  obtain ⟨lam₀, hlam₀_ne, hW₂_eq⟩ := real_mul_of_milnorSetArg_v hc_an
    (hcmem.mono fun _ h ↦ h.1) hv₁_an hv₁0 hcv_pow h2_ntop
  have hd_le : minRadialDegNat P g ≤ curveOrderNat c g := by
    have hle := minRadialDeg_le_curveOrder analyticAt_const hv₁_an hcu_pow hcv_pow g
    rw [← coe_curveOrderNat hc_not_top] at hle; exact_mod_cast hle
  have hherm := hermitian_euler_identity hc_an hd_le
    (curveCoeff_deriv_at_minRadialDeg analyticAt_const hv₁_an hcu_pow hcv_pow hg0 hg)
  rw [map_zero, mul_zero, zero_mul, zero_add] at hherm
  change ((P.p2 : ℂ) * conj (v₁ 0) * evalMixed (milnorW2 g P α) (mkC2 0 (v₁ 0))).re = 0 at hherm
  rw [show evalMixed (milnorW2 g P α) (mkC2 0 (v₁ 0)) = (lam₀ : ℂ) * v₁ 0 by
      rw [← hw2_eq, ← hlead2, hW₂_eq], nat_real_conj_mul_self, Complex.ofReal_re] at hherm
  exact mul_ne_zero hlam₀_ne (mul_ne_zero (Nat.cast_pos.mpr P.hp2).ne'
    (sq_pos_of_pos (norm_pos_iff.mpr hv₁0)).ne') hherm
private theorem not_milnorSetArg_curve_of_isSIND_slope_gt {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) {c : ℝ → C2} (hc_an : AnalyticAt ℝ c 0)
    (hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg f)
    {P : WeightVec} {u₁ v₁ : ℝ → ℂ} (hu₁ : AnalyticAt ℝ u₁ 0) (hv₁ : AnalyticAt ℝ v₁ 0)
    (hu₁0 : u₁ 0 ≠ 0) (hv₁0 : v₁ 0 ≠ 0)
    (hcu : (fun τ ↦ c τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ)
    (hcv : (fun τ ↦ c τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ)
    (hc_not_top : curveOrder c f ≠ ⊤) (hgt : (firstWeight f).slope < P.slope)
    (hw1_0 : evalMixed (milnorW1 f P (curveLeadCoeff c f)) (mkC2 (u₁ 0) (v₁ 0)) = 0)
    (hw2_0 : evalMixed (milnorW2 f P (curveLeadCoeff c f)) (mkC2 (u₁ 0) (v₁ 0)) = 0) : False := by
  have hf : f ≠ 0 := hsind.ne_zero; set α := curveLeadCoeff c f
  have hα_ne : α ≠ 0 := (curveLeadCoeff_ne_zero_iff hc_an).mpr hc_not_top
  by_cases hvc : IsVConvenient f
  · obtain ⟨hp2_le_d, hd2_eq, hd2_nat_eq, hw2_eq⟩ := milnorW2Tilde_eq_milnorW2_of_pderiv_ne_zero
      (exists_slope_gt_pderivV_ne_zero hf0 hf hvc hgt) α
    have hw2t_0 : evalMixed (milnorW2Tilde f P α) (mkC2 (u₁ 0) (v₁ 0)) = 0 := by rwa [hw2_eq]
    have hnot_s1 := Set.eq_empty_iff_forall_notMem.mp (isSIND_iff_effectiveWeights.mp hsind).1
    have hw1t_ne : evalMixed (milnorW1Tilde f P α) (mkC2 (u₁ 0) (v₁ 0)) ≠ 0 := fun hw1t_0 ↦ by
      have hsing := mem_singularSet_firstWeight_of_milnorWTilde_eq_zero hvc hgt hα_ne hw1t_0 hw2t_0
      simp only [mkC2_one] at hsing; exact hnot_s1 _ ⟨hsing, by simpa using hv₁0⟩
    obtain ⟨n, h1n⟩ : ∃ n : ℕ, (1, n) ∈ faceSupport (firstWeight f) f := by
      by_contra hno1; push Not at hno1
      have hsing := mem_singularSet_firstWeight_of_milnorW_eq_zero hvc hno1 hgt hα_ne hw1_0 hw2_0
      simp only [mkC2_one] at hsing; exact hnot_s1 _ ⟨hsing, by simpa using hv₁0⟩
    obtain ⟨hd1_eq, hd1_nat, _⟩ :=
      milnorD1_and_milnorW1Tilde_of_one_mem_faceSupport_firstWeight h1n hgt α
    have hc1 := milnorW1Tilde_coeff_eq c hc_an hu₁ hv₁ hcu hcv hc_not_top
      (by rw [hd1_eq]; exact WithTop.coe_ne_top)
    obtain ⟨h1_ntop, hn1', _⟩ := curveOrder_and_lead_of_coeff_ne_zero hc_an hc1.1 hc1.2 hw1t_ne
    have hn1 : curveOrderNat c (milnorArgPolyU f) = curveOrderNat c f + P.p2 * n :=
      hn1'.trans (by rw [hd1_nat])
    obtain ⟨ε, hε, hball⟩ := isPuncturedIsolatedSingularity_iff_ball.mp
      (isPuncturedIsolatedSingularity_of_isSPND (isSPND_of_isSIND hsind))
    have hc0 : c 0 = 0 := by
      apply ext_C2 <;> [have hv := hcu.self_of_nhds; have hv := hcv.self_of_nhds] <;>
        simp [P.hp1.ne', P.hp2.ne'] at hv <;> simpa using hv
    have hW_ne_ev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        MilnorFibration.milnorArgVector (evalMixed f) (c τ) ≠ 0 := by
      have hnt : Tendsto (fun τ : ℝ ↦ ‖c τ‖) (𝓝[>] 0) (𝓝 0) := by
        simpa [hc0] using (hc_an.continuousAt.norm.continuousWithinAt (s := Set.Ioi 0)).tendsto
      filter_upwards [hcmem, hnt (Metric.ball_mem_nhds 0 hε), hcu.filter_mono nhdsWithin_le_nhds,
        hu₁.continuousAt.continuousWithinAt.eventually_ne hu₁0, self_mem_nhdsWithin]
        with τ hm hnorm hcτ huτ (hpos : 0 < τ) hW0
      have hcτ_ne : c τ ≠ 0 := fun h0 ↦
        (mul_eq_zero.mp (by simpa [h0] using hcτ.symm : (τ : ℂ) ^ P.p1 * u₁ τ = 0)).elim
          (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')) huτ
      exact hball (c τ) (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hnorm) hcτ_ne
        (sigmaArg_subset_singularSet_diff_zeroSet f ⟨(mem_milnorSetArg_iff.mp hm).1, hW0⟩).1
    have h2_ntop : curveOrder c (milnorArgPolyV f) ≠ ⊤ := fun h2_top ↦ absurd_nhdsGT <| by
      filter_upwards [hcmem, hW_ne_ev,
        (curveOrder_eq_top_iff.mp h2_top).filter_mono nhdsWithin_le_nhds,
        hcv.filter_mono nhdsWithin_le_nhds, hv₁.continuousAt.continuousWithinAt.eventually_ne hv₁0,
        self_mem_nhdsWithin] with τ hm hWne h2z hvτ hvτ_ne (hpos : 0 < τ)
      obtain ⟨_, lam, hlam⟩ := mem_milnorSetArg_iff.mp hm; have hc1' := congrArg (· 1) hlam
      simp only [PiLp.smul_apply, Complex.real_smul, mkC2_one, ← evalMixed_milnorArgPolyV, h2z]
        at hc1'
      have hv_ne : c τ 1 ≠ 0 :=
        hvτ.symm ▸ mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')) hvτ_ne
      rw [Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hc1').resolve_right hv_ne), zero_smul, eq_comm,
        mkC2_eq_zero_iff] at hlam
      exact hWne (by rw [milnorArgVector_evalMixed]; simp [hlam.1, hlam.2])
    have hc2 := milnorW2Tilde_coeff_eq c hc_an hu₁ hv₁ hcu hcv hc_not_top
      (by rw [hd2_eq]; exact WithTop.coe_ne_top)
    have hord2_gt : curveOrderNat c f + milnorD2Nat P f < curveOrderNat c (milnorArgPolyV f) := by
      have hle : ((curveOrderNat c f + milnorD2Nat P f : ℕ) : ℕ∞) ≤
          curveOrder c (milnorArgPolyV f) := by
        rw [curveOrder, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
          (analyticAt_evalMixed_comp hc_an _)]
        exact fun j hj ↦ (div_eq_zero_iff.mp (by simpa [curveCoeff] using hc2.1 j hj)).resolve_right
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
      have hlt := lt_of_le_of_ne hle (Ne.symm fun heq ↦
        ((curveOrder_eq_nat_iff hc_an).mp heq).2 (hc2.2.trans hw2t_0))
      rwa [← coe_curveOrderNat h2_ntop, Nat.cast_lt] at hlt
    obtain ⟨hdif, _⟩ := milnorW_lead_real_mul_sign hc_an h1_ntop h2_ntop hn1 rfl
      hu₁ hv₁ hu₁0 hv₁0 hcu hcv hcmem
    obtain ⟨b, _, hb_mem⟩ := (isVConvenient_def f).mp hvc
    have hwL1 : (extremeVertexLeft f).1 = 0 := by
      rcases extremeVertexLeft_le hb_mem with h | h <;> omega
    set n₀ := (extremeVertexLeft f).2
    have hp1_pos := (firstWeight f).hp1; have hp2_pos := (firstWeight f).hp2
    have hP1_eq := (mem_faceSupport_iff.mp (extremeVertexLeft_mem_faceSupport_firstWeight hf)).2
      |>.trans (mem_faceSupport_iff.mp h1n).2.symm
    simp only [radialWeight_def, hwL1, mul_zero, zero_add, mul_one] at hP1_eq
    have hn_lt_n0 : n < n₀ := (Nat.mul_lt_mul_left hp2_pos).mp (by rw [hP1_eq]; omega)
    have hd_eq : minRadialDegNat P f = P.p2 * n₀ := by
      have hm : extremeVertexLeft f ∈ faceSupport P f := by
        rw [faceSupport_eq_extremeVertexLeft_of_slope_gt hf hgt]; simp
      simpa [radialWeight_def, hwL1, n₀] using (mem_faceSupport_iff.mp hm).2.symm
    have hp2_lt_p1 : P.p2 < P.p1 := by
      have hsl := WeightVec.slope_lt_iff.mp hgt
      have hp1_ge : (firstWeight f).p2 ≤ (firstWeight f).p1 := by
        zify at hP1_eq hp2_pos hn_lt_n0 ⊢; nlinarith
      nlinarith [hp1_ge, hp2_pos, hsl]
    have hp2_mul : P.p2 * n + P.p2 ≤ P.p2 * n₀ := by
      simpa [mul_add, mul_one] using Nat.mul_le_mul_left P.p2 hn_lt_n0
    zify [hp2_le_d] at hd_eq hd2_nat_eq hord2_gt hp2_lt_p1 hp2_mul
    push_cast at hdif hd_eq hd2_nat_eq hord2_gt hp2_lt_p1 hp2_mul; linarith
  · have hfsnd := isFaceSND_faceFunction_of_slope_gt_of_not_isVConvenient hf0 hsind hvc hgt
    exact Set.eq_empty_iff_forall_notMem.mp ((isFaceSND_def _).mp hfsnd)
      (mkC2 (u₁ 0) (v₁ 0)) ⟨mem_singularSet_faceFunction_of_milnorW_eq_zero hα_ne hw1_0 hw2_0,
        mkC2_mem_torusC2_iff.mpr ⟨hu₁0, hv₁0⟩⟩
private theorem not_milnorSetArg_curve_of_isSIND {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) {c : ℝ → C2} (hc_an : AnalyticAt ℝ c 0)
    (hc0 : c 0 = 0) (hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg f ∧ c τ ≠ 0) : False := by
  have hf := hsind.ne_zero; by_cases hcu0 : ∀ᶠ τ : ℝ in 𝓝 0, c τ 0 = 0
  · exact not_milnorSetArg_curve_of_isSIND_axis hf0 hsind hc_an hc0 hcmem hcu0
  · by_cases hcv0 : ∀ᶠ τ : ℝ in 𝓝 0, c τ 1 = 0
    · exact not_milnorSetArg_curve_of_isSIND_axis (by simpa using hf0)
        (isSIND_swapUV_iff.mpr hsind) (analyticAt_swapC2_comp hc_an) (by simp [hc0])
        (hcmem.mono fun τ ⟨hm, hne⟩ ↦ ⟨mem_milnorSetArg_swapUV_iff.mpr (by simpa using hm),
          fun h0 ↦ hne (by simpa using congrArg swapC2 h0)⟩) (by simpa using hcv0)
    · obtain ⟨p₁, u₁, hp₁_pos, hu₁_an, hu₁0, hcu_ev⟩ :=
        exists_pow_factor_coord_pos (analyticAt_coord_C2 0 hc_an) (by simp [hc0]) hcu0
      obtain ⟨p₂, v₁, hp₂_pos, hv₁_an, hv₁0, hcv_ev⟩ :=
        exists_pow_factor_coord_pos (analyticAt_coord_C2 1 hc_an) (by simp [hc0]) hcv0
      let P := mkWeightVec p₁ p₂ hp₁_pos hp₂_pos; set α := curveLeadCoeff c f
      have hcu_ev' : (fun τ ↦ c τ 0) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p1 * u₁ τ := by
        simpa [P] using hcu_ev
      have hcv_ev' : (fun τ ↦ c τ 1) =ᶠ[𝓝 0] fun τ ↦ (τ : ℂ) ^ P.p2 * v₁ τ := by
        simpa [P] using hcv_ev
      have hc_not_top := curveOrder_ne_top_of_mem_milnorSetArg (hcmem.mono fun _ h ↦ h.1)
      have hα_ne : α ≠ 0 := (curveLeadCoeff_ne_zero_iff hc_an).mpr hc_not_top
      set z₀ := mkC2 (u₁ 0) (v₁ 0); set d := minRadialDegNat P f
      have hw12 : evalMixed (milnorW1 f P α) z₀ = 0 ∧ evalMixed (milnorW2 f P α) z₀ = 0 := by
        by_contra hne_both; have hcm1 := hcmem.mono fun _ h ↦ h.1
        have hm1 := milnorW1_coeff_eq c hc_an hu₁_an hv₁_an hcu_ev' hcv_ev' hf hc_not_top
        have hm2 := milnorW2_coeff_eq c hc_an hu₁_an hv₁_an hcu_ev' hcv_ev' hf hc_not_top
        have hmatch1 (hne : evalMixed (milnorW1 f P α) z₀ ≠ 0) :=
          let ⟨h0, hl⟩ := hm1.1 (not_lt.mp fun hlt ↦ hne (hm1.2 hlt))
          curveOrder_and_lead_of_coeff_ne_zero hc_an h0 hl hne
        have hmatch2 (hne : evalMixed (milnorW2 f P α) z₀ ≠ 0) :=
          let ⟨h0, hl⟩ := hm2.1 (not_lt.mp fun hlt ↦ hne (hm2.2 hlt))
          curveOrder_and_lead_of_coeff_ne_zero hc_an h0 hl hne
        obtain ⟨lam₀, hne_l, hc1, hc2⟩ : ∃ lam₀ : ℝ, lam₀ ≠ 0 ∧
            (evalMixed (milnorW1 f P α) z₀ = 0 ∨
              evalMixed (milnorW1 f P α) z₀ = (lam₀ : ℂ) * u₁ 0) ∧
            (evalMixed (milnorW2 f P α) z₀ = 0 ∨
              evalMixed (milnorW2 f P α) z₀ = (lam₀ : ℂ) * v₁ 0) := by
          rcases em (evalMixed (milnorW1 f P α) z₀ = 0) with hw1z | hw1nz
          · rcases em (evalMixed (milnorW2 f P α) z₀ = 0) with hw2z | hw2nz
            · exact absurd ⟨hw1z, hw2z⟩ hne_both
            · obtain ⟨lam₀, hne_l, h2⟩ :=
                real_mul_of_milnorSetArg_v hc_an hcm1 hv₁_an hv₁0 hcv_ev' (hmatch2 hw2nz).1
              exact ⟨lam₀, hne_l, Or.inl hw1z, Or.inr ((hmatch2 hw2nz).2.2 ▸ h2)⟩
          · rcases em (evalMixed (milnorW2 f P α) z₀ = 0) with hw2z | hw2nz
            · obtain ⟨lam₀, hne_l, h1⟩ :=
                real_mul_of_milnorSetArg_u hc_an hcm1 hu₁_an hu₁0 hcu_ev' (hmatch1 hw1nz).1
              exact ⟨lam₀, hne_l, Or.inr ((hmatch1 hw1nz).2.2 ▸ h1), Or.inl hw2z⟩
            · obtain ⟨ho1, hn1, hl1⟩ := hmatch1 hw1nz; obtain ⟨ho2, hn2, hl2⟩ := hmatch2 hw2nz
              obtain ⟨_, lam₀, hne_l, hW1, hW2⟩ := milnorW_lead_real_mul_sign hc_an ho1 ho2 hn1
                hn2 hu₁_an hv₁_an hu₁0 hv₁0 hcu_ev' hcv_ev' hcm1
              exact ⟨lam₀, hne_l, Or.inr (hl1 ▸ hW1), Or.inr (hl2 ▸ hW2)⟩
        have hu_pos : 0 < (P.p1 : ℝ) * ‖u₁ 0‖ ^ 2 :=
          mul_pos (Nat.cast_pos.mpr P.hp1) (sq_pos_of_pos (norm_pos_iff.mpr hu₁0))
        have hv_pos : 0 < (P.p2 : ℝ) * ‖v₁ 0‖ ^ 2 :=
          mul_pos (Nat.cast_pos.mpr P.hp2) (sq_pos_of_pos (norm_pos_iff.mpr hv₁0))
        have h_nonz : ((P.p1 : ℂ) * conj (u₁ 0) * evalMixed (milnorW1 f P α) z₀ +
            (P.p2 : ℂ) * conj (v₁ 0) * evalMixed (milnorW2 f P α) z₀).re ≠ 0 := by
          rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
          · exact absurd ⟨h1, h2⟩ hne_both
          · rw [h1, h2, mul_zero, zero_add, nat_real_conj_mul_self, Complex.ofReal_re]
            exact mul_ne_zero hne_l hv_pos.ne'
          · rw [h1, h2, mul_zero, add_zero, nat_real_conj_mul_self, Complex.ofReal_re]
            exact mul_ne_zero hne_l hu_pos.ne'
          · rw [h1, h2, nat_real_conj_mul_self, nat_real_conj_mul_self, ← Complex.ofReal_add,
              Complex.ofReal_re, ← mul_add]; exact mul_ne_zero hne_l (add_pos hu_pos hv_pos).ne'
        have hd_le : d ≤ curveOrderNat c f := by
          have hle := minRadialDeg_le_curveOrder hu₁_an hv₁_an hcu_ev' hcv_ev' f
          rw [← coe_curveOrderNat hc_not_top] at hle; exact_mod_cast hle
        exact h_nonz (hermitian_euler_identity hc_an hd_le
          (curveCoeff_deriv_at_minRadialDeg hu₁_an hv₁_an hcu_ev' hcv_ev' hf0 hf))
      by_cases hgt : (firstWeight f).slope < P.slope
      · exact not_milnorSetArg_curve_of_isSIND_slope_gt hf0 hsind hc_an
          (hcmem.mono fun _ h ↦ h.1) hu₁_an hv₁_an hu₁0 hv₁0 hcu_ev' hcv_ev' hc_not_top hgt
          hw12.1 hw12.2
      · by_cases hlt : P.slope < (lastWeight f).slope
        · have hgt' : (firstWeight (swapUV f)).slope < (swapWeight P).slope := by
            rw [firstWeight_swapUV, swapWeight_slope_lt_iff]; exact hlt
          exact not_milnorSetArg_curve_of_isSIND_slope_gt (by simpa using hf0)
            (isSIND_swapUV_iff.mpr hsind) (analyticAt_swapC2_comp hc_an)
            (hcmem.mono fun _ ⟨hm, _⟩ ↦ mem_milnorSetArg_swapUV_iff.mpr (by simpa using hm))
            hv₁_an hu₁_an hv₁0 hu₁0 (by simpa using hcv_ev') (by simpa using hcu_ev')
            (by simpa [swap_curveOrder] using hc_not_top) hgt'
            (by simpa [swap_curveLeadCoeff] using hw12.2)
            (by simpa [swap_curveLeadCoeff] using hw12.1)
        · exact Set.eq_empty_iff_forall_notMem.mp
            ((isFaceSND_def _).mp ((isSIND_iff_effectiveWeights.mp hsind).2.2 P
              (not_lt.mp hlt) (not_lt.mp hgt)))
            z₀ ⟨mem_singularSet_faceFunction_of_milnorW_eq_zero hα_ne hw12.1 hw12.2,
              mkC2_mem_torusC2_iff.mpr ⟨hu₁0, hv₁0⟩⟩

/-- Disjointness from $M_{\arg f}$ near $0$ for strongly inner non-degenerate $f$. -/
theorem eventually_disjoint_milnorSetArg_of_isSIND {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) : ∃ U ∈ 𝓝 (0 : C2), U ∩ milnorSetArg f = ∅ := by
  by_contra hnot
  have hcl : (0 : C2) ∈ closure (milnorSetArg f) := by
    rw [mem_closure_iff_nhds]; intro U hU
    by_contra hemp; exact hnot ⟨U, hU, Set.not_nonempty_iff_eq_empty.mp hemp⟩
  obtain ⟨c, hc_on, _, hc0, hc_mem⟩ := exists_analyticOnNhd_Icc_milnorSetArg hf0 hcl
  have hcmem : ∀ᶠ τ : ℝ in 𝓝[>] 0, c τ ∈ milnorSetArg f ∧ c τ ≠ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with τ hτ
    have hm := hc_mem τ hτ; exact ⟨hm, fun h0 ↦ (mem_milnorSetArg_iff.mp hm).1 (h0 ▸ hf0)⟩
  exact not_milnorSetArg_curve_of_isSIND hf0 hsind (hc_on 0 ⟨le_rfl, zero_le_one⟩) hc0 hcmem

/-- **Theorem 1.4** (`\label{SMCteo}`): strong inner non-degeneracy implies `SatisfiesSMC`. -/
theorem theorem_1_4_satisfiesSMC_of_isSIND {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) : SatisfiesSMC f :=
  (satisfiesSMC_iff_eventually_disjoint_milnorSetArg hf0 (isPuncturedIsolatedSingularity_of_isSPND
    (isSPND_of_isSIND hsind)).isPuncturedWeaklyIsolatedSingularity).mpr
    (eventually_disjoint_milnorSetArg_of_isSIND hf0 hsind)
end Theorem14

/-! ### 3. Radially weighted homogeneous characterizations (`SMCprop` and `teo:rad`) -/
section RadiallyWeightedHomogeneous

private theorem evalMixed_scale_of_faceFunction_eq_self {f : MixedPolynomial} {P : WeightVec}
    (hfP : faceFunction P f = f) (r : ℝ) (z : C2) :
    evalMixed f (mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1)) =
      (r : ℂ) ^ minRadialDegNat P f * evalMixed f z := by
  have h := evalMixed_faceFunction_scale P f r (z 0) (z 1); rwa [mkC2_eta, hfP] at h

/-- Weighted Euler derivative identity: $Df_z(p_1 z_0, p_2 z_1) = d(P; f)\, f(z)$. -/
theorem fderiv_evalMixed_euler_apply {f : MixedPolynomial} {P : WeightVec}
    (hfP : faceFunction P f = f) (z : C2) :
    fderiv ℝ (evalMixed f) z (mkC2 ((P.p1 : ℂ) * z 0) ((P.p2 : ℂ) * z 1)) =
      (minRadialDegNat P f : ℝ) • evalMixed f z := by
  let γ : ℝ → C2 := fun r ↦ mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1)
  have hp_pow (p : ℕ) (w : ℂ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ p * w) ((p : ℂ) * w) 1 := by
    simpa [one_pow, mul_one] using (hasDerivAt_ofReal_pow p 1).mul_const w
  let L₀ : ℂ →L[ℝ] C2 := ((ContinuousLinearMap.id ℂ ℂ).smulRight (mkC2 1 0)).restrictScalars ℝ
  let L₁ : ℂ →L[ℝ] C2 := ((ContinuousLinearMap.id ℂ ℂ).smulRight (mkC2 0 1)).restrictScalars ℝ
  have hγ_deriv : HasDerivAt γ (mkC2 ((P.p1 : ℂ) * z 0) ((P.p2 : ℂ) * z 1)) 1 := by
    rw [show γ = fun r : ℝ ↦ L₀ ((r : ℂ) ^ P.p1 * z 0) + L₁ ((r : ℂ) ^ P.p2 * z 1) from
      funext fun r ↦ ext_C2 (by simp [γ, L₀, L₁]) (by simp [γ, L₀, L₁])]
    exact ((L₀.hasFDerivAt.comp_hasDerivAt 1 (hp_pow P.p1 (z 0))).add
      (L₁.hasFDerivAt.comp_hasDerivAt 1 (hp_pow P.p2 (z 1)))).congr_deriv
      (ext_C2 (by simp [L₀, L₁]) (by simp [L₀, L₁]))
  have hfd : HasFDerivAt (evalMixed f) (fderiv ℝ (evalMixed f) z) (γ 1) := by
    simpa [γ, one_pow, one_mul, mkC2_eta, fderiv_evalMixed] using hasFDerivAt_evalMixed f z
  have hL := hfd.comp_hasDerivAt 1 hγ_deriv
  rw [show (evalMixed f ∘ γ) = fun r : ℝ ↦ (r : ℂ) ^ minRadialDegNat P f * evalMixed f z from
    funext fun r ↦ evalMixed_scale_of_faceFunction_eq_self hfP r z] at hL
  exact hL.unique (by simpa [Complex.real_smul] using hp_pow (minRadialDegNat P f) (evalMixed f z))

theorem milnorSetArg_eq_sigmaArg_of_isRadiallyWeightedHomogeneous {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (h : IsRadiallyWeightedHomogeneous f) :
    milnorSetArg f = sigmaArg f := by
  refine Set.Subset.antisymm ?_ (sigmaArg_subset_milnorSetArg f)
  obtain ⟨P, hfP⟩ := (isRadiallyWeightedHomogeneous_def f).mp h
  intro z hz; obtain ⟨hfz, lam, hlam⟩ := mem_milnorSetArg_iff.mp hz
  have hz_ne : z ≠ 0 := fun h0 ↦ hfz (h0 ▸ hf0)
  let T := mkC2 ((P.p1 : ℂ) * z 0) ((P.p2 : ℂ) * z 1)
  have hT_inner : @inner ℝ C2 _ (MilnorFibration.milnorArgVector (evalMixed f) z) T = 0 := by
    have heul : conj (evalMixed f z) * (((minRadialDegNat P f : ℝ) : ℂ) * evalMixed f z) =
        (((minRadialDegNat P f : ℝ) * ‖evalMixed f z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, conj_mul_self]; push_cast; rfl
    rw [MilnorFibration.inner_milnorArgVector_eq, fderiv_evalMixed_euler_apply hfP z,
      Complex.real_smul, heul, Complex.ofReal_im]
  have hlam_eq : lam • z = MilnorFibration.milnorArgVector (evalMixed f) z := by
    rw [milnorArgVector_evalMixed, evalMixed_milnorArgPolyU, evalMixed_milnorArgPolyV]; exact hlam
  have hzT : @inner ℝ C2 _ z T = (P.p1 : ℝ) * ‖z 0‖ ^ 2 + (P.p2 : ℝ) * ‖z 1‖ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Complex.inner, Complex.inner]; dsimp only
    simp only [T, mkC2_zero, mkC2_one, nat_mul_conj_re]
  have h0_eq : lam * @inner ℝ C2 _ z T = 0 := by rw [← real_inner_smul_left, hlam_eq, hT_inner]
  have hzT_pos : 0 < @inner ℝ C2 _ z T := by
    rw [hzT]; have h01 : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hb; push Not at hb; exact hz_ne (ext_C2 (by simp [hb.1]) (by simp [hb.2]))
    have hp1_r : (0 : ℝ) < P.p1 := Nat.cast_pos.mpr P.hp1
    have hp2_r : (0 : ℝ) < P.p2 := Nat.cast_pos.mpr P.hp2
    rcases h01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos hp1_r (sq_pos_of_pos (norm_pos_iff.mpr h0)))
        (mul_nonneg hp2_r.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hp1_r.le (sq_nonneg _))
        (mul_pos hp2_r (sq_pos_of_pos (norm_pos_iff.mpr h1)))
  exact ⟨hfz, by rw [← hlam_eq, (mul_eq_zero.mp h0_eq).resolve_right hzT_pos.ne', zero_smul]⟩

theorem sigmaArg_eq_singularSet_diff_zeroSet_of_isRadiallyWeightedHomogeneous
    {f : MixedPolynomial} (hf0 : evalMixed f 0 = 0) (hf : f ≠ 0)
    (h : IsRadiallyWeightedHomogeneous f) : sigmaArg f = singularSet f \ zeroSet f := by
  refine Set.Subset.antisymm (sigmaArg_subset_singularSet_diff_zeroSet f) ?_
  obtain ⟨P, hfP⟩ := (isRadiallyWeightedHomogeneous_def f).mp h
  intro z ⟨hzS, hzZ⟩; have hfz : evalMixed f z ≠ 0 := mt mem_zeroSet_iff.mpr hzZ
  refine ⟨hfz, ?_⟩; by_contra hW; apply mem_singularSet_iff_not_surjective_fderiv.mp hzS
  set w₄ := MilnorFibration.milnorArgVector (evalMixed f) z
  let T := mkC2 ((P.p1 : ℂ) * z 0) ((P.p2 : ℂ) * z 1)
  have hd_pos : 0 < minRadialDegNat P f := minRadialDegNat_pos_of_evalMixed_zero hf0 hf
  let a := conj (evalMixed f z) * fderiv ℝ (evalMixed f) z T
  let b := conj (evalMixed f z) * fderiv ℝ (evalMixed f) z w₄
  have ha_eq : a = ((minRadialDegNat P f : ℝ) * ‖evalMixed f z‖ ^ 2 : ℝ) := by
    dsimp [a, T]; rw [fderiv_evalMixed_euler_apply hfP z, Complex.real_smul, mul_left_comm,
      conj_mul_self]; push_cast; rfl
  have ha_im : a.im = 0 := by rw [ha_eq, Complex.ofReal_im]
  have ha_re_ne : a.re ≠ 0 := by
    rw [ha_eq, Complex.ofReal_re]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') (sq_pos_of_pos (norm_pos_iff.mpr hfz)).ne'
  have hb_im_ne : b.im ≠ 0 := by
    rw [show b.im = ‖w₄‖ ^ 2 by
      dsimp [b]; rw [← MilnorFibration.inner_milnorArgVector_eq, real_inner_self_eq_norm_sq]]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hW)).ne'
  intro y; let w' := conj (evalMixed f z) * y
  let t₂ : ℝ := w'.im / b.im; let t₁ : ℝ := (w'.re - t₂ * b.re) / a.re
  refine ⟨t₁ • T + t₂ • w₄, mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hfz) ?_⟩
  rw [map_add, map_smul, map_smul, mul_add, Complex.real_smul, Complex.real_smul,
    mul_left_comm _ (t₁ : ℂ), mul_left_comm _ (t₂ : ℂ)]
  change (t₁ : ℂ) * a + (t₂ : ℂ) * b = w'; apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]; dsimp [t₁]; field_simp [ha_re_ne]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, ha_im, mul_zero, zero_add]; dsimp [t₂]; field_simp [hb_im_ne]

private theorem ne_zero_of_isPuncturedWeaklyIsolatedSingularity {f : MixedPolynomial}
    (hiso : IsPuncturedWeaklyIsolatedSingularity f) : f ≠ 0 := by
  rintro rfl; obtain ⟨ε, hε, hball⟩ := isPuncturedWeaklyIsolatedSingularity_iff_ball.mp hiso
  have hw_norm : ‖mkC2 ((ε / 2 : ℝ) : ℂ) 0‖ < ε := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hε.le, norm_mkC2_sq]
    simp only [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2),
      norm_zero, zero_pow two_ne_zero, add_zero]; nlinarith
  have hw_ne : mkC2 ((ε / 2 : ℝ) : ℂ) 0 ≠ 0 := fun h0 ↦ by
    have h := (mkC2_eq_zero_iff.mp h0).1; norm_cast at h; linarith
  exact hball _ hw_norm hw_ne (by simp) (by simp)
private theorem zeroSet_inter_singularSet_eq_empty_or_singleton_of_homog {f : MixedPolynomial}
    {P : WeightVec} (hfP : faceFunction P f = f) (hiso : IsPuncturedWeaklyIsolatedSingularity f) :
    zeroSet f ∩ singularSet f ⊆ {(0 : C2)} := by
  obtain ⟨ε, hε, hball⟩ := isPuncturedWeaklyIsolatedSingularity_iff_ball.mp hiso
  intro z ⟨hzZ, hzS⟩; rw [Set.mem_singleton_iff]; by_contra hzne
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne; let r : ℝ := min (1 / 2) (ε / (2 * ‖z‖))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set w := mkC2 ((r : ℂ) ^ P.p1 * z 0) ((r : ℂ) ^ P.p2 * z 1)
  have hw_norm : ‖w‖ < ε := by
    have hsq : ‖w‖ ^ 2 ≤ (r * ‖z‖) ^ 2 := by
      have hb (p : ℕ) (hp : p ≠ 0) (x : ℝ) : (r ^ p * x) ^ 2 ≤ r ^ 2 * x ^ 2 := by
        rw [mul_pow, sq (r ^ p), sq r]
        exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (pow_nonneg hr_pos.le p)
          (pow_le_of_le_one hr_pos.le hr_lt1.le hp)) (sq_nonneg x)
      rw [mul_pow, norm_mkC2_sq, norm_C2_sq, mul_add, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact add_le_add (hb P.p1 P.hp1.ne' _) (hb P.p2 P.hp2.ne' _)
    have hr_norm : r * ‖z‖ ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * ‖z‖))) hpos.le
      linarith [show ε / (2 * ‖z‖) * ‖z‖ = ε / 2 by field_simp]
    nlinarith [norm_nonneg w, mul_nonneg hr_pos.le hpos.le]
  have hr_ne := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have ⟨h0, h1⟩ := mkC2_eq_zero_iff.mp hw0
    exact hzne (ext_C2 ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hr_ne))
      ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hr_ne)))
  have hwZ : evalMixed f w = 0 := by
    rw [evalMixed_scale_of_faceFunction_eq_self hfP r z, mem_zeroSet_iff.mp hzZ, mul_zero]
  have hwS : w ∈ singularSet f := by
    have hp_scale (i : Fin 4) : evalMixed (MvPolynomial.pderiv i f) w =
        (r : ℂ) ^ (minRadialDegNat P f - varWeight P i) *
          evalMixed (MvPolynomial.pderiv i f) z := by
      have heq := pderiv_homogPart P (minRadialDegNat P f) i f
      rw [← faceFunction_eq_homogPart, hfP] at heq
      split_ifs at heq with hle <;> [rw [heq, evalMixed_homogPart_scale, mkC2_eta]; simp [heq]]
    obtain ⟨hs1, hs2, hs3⟩ := mem_singularSet_iff_norm_sq.mp hzS
    rw [mem_singularSet_iff_norm_sq, pderivU_def, pderivUbar_def, pderivV_def, pderivVbar_def,
      hp_scale 0, hp_scale 1, hp_scale 2, hp_scale 3]
    have h01 : varWeight P 0 = varWeight P 1 := by simp
    have h23 : varWeight P 2 = varWeight P 3 := by simp
    simp only [← pderivU_def, ← pderivUbar_def, ← pderivV_def, ← pderivVbar_def, h01, h23]
    refine ⟨?_, by simp only [norm_mul, mul_pow, hs2], by simp only [norm_mul, mul_pow, hs3]⟩
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    linear_combination ((r : ℂ) ^ (minRadialDegNat P f - varWeight P 1) *
      (r : ℂ) ^ (minRadialDegNat P f - varWeight P 3)) * hs1
  exact hball w hw_norm hw_ne hwZ hwS

/-- **Proposition 5.9 (punctured form)** (`\label{SMCprop}`). -/
theorem prop_5_9_radiallyHomogeneous_milnorSetArg_punctured {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hr : IsRadiallyWeightedHomogeneous f)
    (hw : IsPuncturedWeaklyIsolatedSingularity f) :
    milnorSetArg f = sigmaArg f ∧ sigmaArg f = singularSet f \ {0} ∧
      (SatisfiesSMC f ↔ IsPuncturedIsolatedSingularity f) := by
  have hf : f ≠ 0 := ne_zero_of_isPuncturedWeaklyIsolatedSingularity hw
  obtain ⟨P, hfP⟩ := (isRadiallyWeightedHomogeneous_def f).mp hr
  have hm_eq := milnorSetArg_eq_sigmaArg_of_isRadiallyWeightedHomogeneous hf0 hr
  have hs_eq := sigmaArg_eq_singularSet_diff_zeroSet_of_isRadiallyWeightedHomogeneous hf0 hf hr
  have hsub := zeroSet_inter_singularSet_eq_empty_or_singleton_of_homog hfP hw
  have hsigma : sigmaArg f = singularSet f \ {0} := hs_eq.trans <| by
    ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hzS, hzZ⟩ ↦ ⟨hzS, fun h0 ↦ hzZ (h0 ▸ mem_zeroSet_iff.mpr hf0)⟩,
      fun ⟨hzS, hne⟩ ↦ ⟨hzS, fun hzZ ↦ hne (Set.mem_singleton_iff.mp (hsub ⟨hzZ, hzS⟩))⟩⟩
  refine ⟨hm_eq, hsigma, ?_⟩; rw [satisfiesSMC_iff_eventually_disjoint_milnorSetArg hf0 hw, hm_eq,
    hsigma, isPuncturedIsolatedSingularity_def]
  exact ⟨fun ⟨U, hU, hdisj⟩ ↦ ⟨U, hU, fun z ⟨hzU, hzS⟩ ↦ Set.mem_singleton_iff.mpr <| by
      by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzU, hzS, hne⟩⟩,
    fun ⟨U, hU, hsub'⟩ ↦ ⟨U, hU, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzU, hzS, hne⟩ ↦
      hne (Set.mem_singleton_iff.mp (hsub' ⟨hzU, hzS⟩))⟩⟩

/-- **Proposition 5.9** (`\label{SMCprop}`). -/
theorem prop_5_9_radiallyHomogeneous_milnorSetArg {f : MixedPolynomial}
    (hr : IsRadiallyWeightedHomogeneous f) (hw : HasWeaklyIsolatedSingularity f) :
    milnorSetArg f = sigmaArg f ∧ sigmaArg f = singularSet f \ {0} ∧
      (SatisfiesSMC f ↔ HasIsolatedSingularity f) := by
  have h0 : (0 : C2) ∈ singularSet f := ((hasWeaklyIsolatedSingularity_def f).mp hw).1
  obtain ⟨hm, hs, hs_iff⟩ := prop_5_9_radiallyHomogeneous_milnorSetArg_punctured
    hw.evalMixed_zero hr hw.isPuncturedWeaklyIsolatedSingularity
  exact ⟨hm, hs, hs_iff.trans (hasIsolatedSingularity_iff_of_mem_singularSet h0).symm⟩

/-- **Proposition 1.5 (punctured form)** (`\label{teo:rad}`). -/
theorem prop_1_5_radiallyHomogeneous_tfae_punctured {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hr : IsRadiallyWeightedHomogeneous f) :
    [IsPuncturedWeaklyIsolatedSingularity f ∧ SatisfiesSMC f,
      IsPuncturedIsolatedSingularity f, IsSPND f, IsSIND f].TFAE := by
  have ht := hr.tfae_strong_punctured
  tfae_have 1 → 2 := fun ⟨hw, hsmc⟩ ↦
    (prop_5_9_radiallyHomogeneous_milnorSetArg_punctured hf0 hr hw).2.2.mp hsmc
  tfae_have 2 → 3 := fun hiso ↦ ht.2.mp (ht.1.mp hiso)
  tfae_have 3 → 4 := fun hspnd ↦ ht.2.mpr hspnd
  tfae_have 4 → 1 := fun hsind ↦
    ⟨(isPuncturedIsolatedSingularity_of_isSPND (isSPND_of_isSIND hsind))
      |>.isPuncturedWeaklyIsolatedSingularity, theorem_1_4_satisfiesSMC_of_isSIND hf0 hsind⟩
  tfae_finish

/-- **Proposition 1.5** (`\label{teo:rad}`). -/
theorem prop_1_5_radiallyHomogeneous_tfae {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hs0 : (0 : C2) ∈ singularSet f)
    (hr : IsRadiallyWeightedHomogeneous f) :
    [HasWeaklyIsolatedSingularity f ∧ SatisfiesSMC f,
      HasIsolatedSingularity f, IsSPND f, IsSIND f].TFAE := by
  have ht := hr.tfae_strong hs0
  tfae_have 1 → 2 := fun ⟨hw, hsmc⟩ ↦ (prop_5_9_radiallyHomogeneous_milnorSetArg hr hw).2.2.mp hsmc
  tfae_have 2 → 3 := fun hiso ↦ ht.2.mp (ht.1.mp hiso)
  tfae_have 3 → 4 := fun hspnd ↦ ht.2.mpr hspnd
  tfae_have 4 → 1 := fun hsind ↦ ⟨(hasIsolatedSingularity_of_isSPND (isSPND_of_isSIND hsind) hs0)
    |>.hasWeaklyIsolatedSingularity hf0, theorem_1_4_satisfiesSMC_of_isSIND hf0 hsind⟩
  tfae_finish
end RadiallyWeightedHomogeneous
end Papers.arxiv_2306_02905
