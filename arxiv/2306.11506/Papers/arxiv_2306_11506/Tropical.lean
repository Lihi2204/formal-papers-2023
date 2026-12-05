module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Tropical.Amoeba
public import PaperLib.Geometry.Toric.NewtonPolygon
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2306_11506.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tropical Geometry, Amoebas, Tentacle Lines, and Order Map Degeneration

This module formalizes Section 4 of Taylor Brysiewicz, Jonathan D.
Hauenstein, and Caroline Hills, *Max-convolution through numerics and tropical geometry*
(`arXiv:2306.11506`), under standard Lean axioms.

## Main declarations

- **Laurent polynomial, graph, Newton polygon, tropicalization, and amoebas**:
  `laurentExpSum`, `complexExpSum`, `laurentExpSum_eval_eq`, `graphSet`, `amoebaGraph`,
  `tauAmoeba`, `tauAmoeba_eq_smul_amoebaGraph`, `newtonPolygon`,
  `newtonPolygon_eq_newtonPolygonHull`, `tropCurve`.
- **Facts (1)–(6) relating $\mathcal{A}(X_v)$ and $\mathcal{L}_v$**:
  `mem_closure_amoebaGraph_of_root` (Fact (1)),
  `tendsto_log_norm_complexExpSum_nhdsNE_zero` (Fact (2)),
  `upperBoundary_mem_amoebaGraph` and `le_logExpSum_of_mem_amoebaGraph` (Fact (3)),
  `logApprox_exp_eq_ray_slope` (Fact (4)),
  `uDeriv_exp_eq_iteratedDeriv` (Fact (5)), and
  `higherRatio_one_exp_eq_slope` (Fact (6)).
- **Proposition 4.1**:
  `amoebaGraph_add_const`, `tendsto_upper_tentacleLine`, and `tendsto_lower_tentacleLine`.
- **Example 4.2**:
  `ex42Vec`, `ex42Vec_stats`, `complexExpSum_ex42Vec_eq`, and `ex42Vec_two_conjugate_root_pairs`.
- **Order map contour integral degeneration**:
  `complexExpSumDeriv`, `orderMapComp1`, `orderMapComp2`, `orderMapComp2_eq_zero`, and
  `orderMapComp1_eq_vecMax`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2306_11506

/-! ### 1. Laurent Polynomial, Graph, Newton Polygon, Tropicalization, and Amoebas -/

section TropicalSetup

variable {n : ℕ}

/-- The univariate complex Laurent polynomial $F_v(t) = \sum_{i=1}^n t^{v_i}$ associated to an
integer exponent vector `v : Fin n → ℤ`. -/
noncomputable def laurentExpSum (v : Fin n → ℤ) : LaurentPolynomial ℂ :=
  ∑ i : Fin n, LaurentPolynomial.T (v i)

/-- The complex function $t \mapsto \sum_{i=1}^n t^{v_i}$ on $\mathbb{C}$ (with `0 ^ 0 = 1` and
`0 ^ k = 0` for `k ≠ 0` by Lean convention; intended for $t \in \mathbb{C}^\times$). -/
noncomputable def complexExpSum (v : Fin n → ℤ) (t : ℂ) : ℂ :=
  ∑ i : Fin n, t ^ (v i)

/-- Definitional expansion of `laurentExpSum`. -/
lemma laurentExpSum_def (v : Fin n → ℤ) :
    laurentExpSum v = ∑ i : Fin n, LaurentPolynomial.T (v i) := rfl

/-- Definitional expansion of `complexExpSum`. -/
lemma complexExpSum_def (v : Fin n → ℤ) (t : ℂ) :
    complexExpSum v t = ∑ i : Fin n, t ^ (v i) := rfl

/-- Evaluating the Laurent polynomial `laurentExpSum v` at a nonzero complex number `t` agrees
with `complexExpSum v t`. -/
theorem laurentExpSum_eval_eq (v : Fin n → ℤ) {t : ℂ} (ht : t ≠ 0) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 t ht) (laurentExpSum v) =
      complexExpSum v t := by
  simp [laurentExpSum_def, complexExpSum_def, LaurentPolynomial.eval₂_T]

/-- On real inputs `t : ℝ`, `complexExpSum v (t : ℂ)` agrees with the real `expSum`. -/
theorem complexExpSum_ofReal (v : Fin n → ℤ) (t : ℝ) :
    complexExpSum v (t : ℂ) = (expSum (fun i ↦ (v i : ℝ)) t : ℂ) := by
  rw [complexExpSum_def, expSum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_zpow, Real.rpow_intCast]

/-- Evaluating `complexExpSum v` at `Real.exp u` equals `expSum` at `Real.exp u`. -/
theorem complexExpSum_exp_ofReal (v : Fin n → ℤ) (u : ℝ) :
    complexExpSum v (Real.exp u : ℂ) = (expSum (fun i ↦ (v i : ℝ)) (Real.exp u) : ℂ) :=
  complexExpSum_ofReal v (Real.exp u)

/-- Triangle inequality bound `‖complexExpSum v t‖ ≤ expSum vr ‖t‖`. -/
theorem norm_complexExpSum_le_expSum_norm (v : Fin n → ℤ) (t : ℂ) :
    ‖complexExpSum v t‖ ≤ expSum (fun i ↦ (v i : ℝ)) ‖t‖ := by
  rw [complexExpSum_def, expSum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_zpow, Real.rpow_intCast]

/-- The torus graph $X_v = \{(t, y) \in (\mathbb{C}^\times)^2 \mid y = F_v(t)\}$. -/
def graphSet (v : Fin n → ℤ) : Set (Fin 2 → ℂ) :=
  {z ∈ Complex.algebraicTorus (Fin 2) | z 1 = complexExpSum v (z 0)}

/-- Definitional expansion of `graphSet`. -/
lemma graphSet_def (v : Fin n → ℤ) :
    graphSet v = {z ∈ Complex.algebraicTorus (Fin 2) | z 1 = complexExpSum v (z 0)} := rfl

/-- Membership characterization for `graphSet v`. -/
@[simp, grind =]
theorem mem_graphSet_iff {v : Fin n → ℤ} {z : Fin 2 → ℂ} :
    z ∈ graphSet v ↔ z ∈ Complex.algebraicTorus (Fin 2) ∧ z 1 = complexExpSum v (z 0) :=
  Iff.rfl

/-- The $e$-amoeba $\mathcal{A}(X_v) \subseteq \mathbb{R}^2$ of the torus graph $X_v$. -/
noncomputable def amoebaGraph (v : Fin n → ℤ) : Set (Fin 2 → ℝ) :=
  Complex.amoeba (graphSet v)

/-- Definitional expansion of `amoebaGraph`. -/
lemma amoebaGraph_def (v : Fin n → ℤ) : amoebaGraph v = Complex.amoeba (graphSet v) := rfl

/-- Explicit parametric characterization of `amoebaGraph v`. -/
theorem mem_amoebaGraph_iff {v : Fin n → ℤ} {x : Fin 2 → ℝ} :
    x ∈ amoebaGraph v ↔
      ∃ t : ℂ, t ≠ 0 ∧ complexExpSum v t ≠ 0 ∧
        ![Real.log ‖t‖, Real.log ‖complexExpSum v t‖] = x := by
  rw [amoebaGraph_def, Complex.mem_amoeba_iff]
  constructor
  · rintro ⟨z, hzG, hzT, hlog⟩
    refine ⟨z 0, (Complex.mem_algebraicTorus_iff.mp hzT) 0, ?_, ?_⟩
    · rw [← hzG.2]
      exact (Complex.mem_algebraicTorus_iff.mp hzT) 1
    · rw [← hlog]
      ext i
      fin_cases i <;> simp [Complex.torusLog_apply, hzG.2]
  · rintro ⟨t, ht₀, hFt₀, hx⟩
    refine ⟨![t, complexExpSum v t], ⟨?_, rfl⟩, ?_, ?_⟩
    · rw [Complex.mem_algebraicTorus_iff]
      intro i
      fin_cases i <;> assumption
    · rw [Complex.mem_algebraicTorus_iff]
      intro i
      fin_cases i <;> assumption
    · rw [← hx]
      ext i
      fin_cases i <;> simp [Complex.torusLog_apply]

/-- The $\tau$-amoeba $\mathcal{A}_\tau(X_v) = \mathrm{Log}_\tau|\cdot|(X_v)$ for base $\tau$. -/
noncomputable def tauAmoeba (v : Fin n → ℤ) (τ : ℝ) : Set (Fin 2 → ℝ) :=
  (fun z : Fin 2 → ℂ ↦ ![Real.logb τ ‖z 0‖, Real.logb τ ‖z 1‖]) '' graphSet v

/-- Definitional expansion of `tauAmoeba`. -/
lemma tauAmoeba_def (v : Fin n → ℤ) (τ : ℝ) :
    tauAmoeba v τ =
      (fun z : Fin 2 → ℂ ↦ ![Real.logb τ ‖z 0‖, Real.logb τ ‖z 1‖]) '' graphSet v := rfl

/-- Base-change scaling identity $\mathcal{A}_\tau(X_v) = \frac{1}{\log \tau}\mathcal{A}(X_v)$
for $0 < \tau$ and $\tau \ne 1$. -/
theorem tauAmoeba_eq_smul_amoebaGraph (v : Fin n → ℤ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≠ 1) :
    tauAmoeba v τ = (Real.log τ)⁻¹ • amoebaGraph v := by
  have hlogτ : Real.log τ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hτ₀ hτ₁
  ext x
  simp only [tauAmoeba_def, amoebaGraph_def, Complex.amoeba_def, Set.mem_image,
    Set.mem_smul_set]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.torusLog z, ⟨z, ⟨hz, hz.1⟩, rfl⟩, ?_⟩
    ext i
    fin_cases i <;>
      simp [Complex.torusLog_apply, Real.logb, div_eq_inv_mul]
  · rintro ⟨y, ⟨z, ⟨hz, _⟩, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    ext i
    fin_cases i <;>
      simp [Complex.torusLog_apply, Real.logb, div_eq_inv_mul]

/-- The Newton polygon $\Delta_v = \mathrm{conv}\{(M, 0), (\min(v), 0), (0, 1)\}$ of
$\mathcal{F}_v(t, y) = y - F_v(t)$. -/
noncomputable def newtonPolygon (v : Fin n → ℤ) [NeZero n] : Set (Fin 2 → ℝ) :=
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  convexHull ℝ {![vecMax vr, 0], ![vecMin vr, 0], ![0, 1]}

/-- Definitional expansion of `newtonPolygon`. -/
lemma newtonPolygon_def (v : Fin n → ℤ) [NeZero n] :
    newtonPolygon v =
      convexHull ℝ
        {![vecMax (fun i ↦ (v i : ℝ)), 0], ![vecMin (fun i ↦ (v i : ℝ)), 0], ![0, 1]} := rfl

/-- Connection between `newtonPolygon v` and `TauCeti.Toric.newtonPolygonHull` on integer
lattice vertices. -/
theorem newtonPolygon_eq_newtonPolygonHull (v : Fin n → ℤ) [NeZero n] :
    newtonPolygon v =
      TauCeti.Toric.newtonPolygonHull
        {![Finset.univ.sup' Finset.univ_nonempty v, 0],
         ![Finset.univ.inf' Finset.univ_nonempty v, 0],
         ![0, 1]} := by
  have hcast : ∀ a b : ℤ,
      TauCeti.Toric.intCastVec (d := 2) ![a, b] = ![(a : ℝ), (b : ℝ)] := by
    intro a b
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [newtonPolygon_def, TauCeti.Toric.newtonPolygonHull_def]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    vecMax_intCast v, vecMin_intCast v, hcast, Int.cast_zero, Int.cast_one]

/-- The tropicalization $\mathrm{trop}(X_v)$, formed by the origin together with the three outer
normal rays of $\Delta_v$ spanned by $(0, -1)$, $(1, M)$, and $(-1, -\min(v))$. -/
noncomputable def tropCurve (v : Fin n → ℤ) [NeZero n] : Set (Fin 2 → ℝ) :=
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  ({![0, -r] | r : ℝ} ∩ {x : Fin 2 → ℝ | x 1 ≤ 0}) ∪
    {![r, vecMax vr * r] | (r : ℝ) (_ : 0 ≤ r)} ∪
    {![-r, -vecMin vr * r] | (r : ℝ) (_ : 0 ≤ r)}

/-- Definitional expansion of `tropCurve`. -/
lemma tropCurve_def (v : Fin n → ℤ) [NeZero n] :
    tropCurve v =
      ({![0, -r] | r : ℝ} ∩ {x : Fin 2 → ℝ | x 1 ≤ 0}) ∪
        {![r, vecMax (fun i ↦ (v i : ℝ)) * r] | (r : ℝ) (_ : 0 ≤ r)} ∪
        {![-r, -vecMin (fun i ↦ (v i : ℝ)) * r] | (r : ℝ) (_ : 0 ≤ r)} := rfl

/-- The origin `0` belongs to `tropCurve v`. -/
theorem zero_mem_tropCurve (v : Fin n → ℤ) [NeZero n] : (0 : Fin 2 → ℝ) ∈ tropCurve v := by
  rw [tropCurve_def]
  left; left
  refine ⟨⟨0, ?_⟩, by simp⟩
  ext i; fin_cases i <;> simp

end TropicalSetup

/-! ### 2. Facts (1)–(6) Relating $\mathcal{A}(X_v)$ and $\mathcal{L}_v$ -/

section AmoebaFacts

variable {n : ℕ}

/-- Shifted polynomial $P_v(t) = t^{-\min(v)} F_v(t) = \sum_{i=1}^n t^{v_i - \min(v)} \in
\mathbb{C}[X]$ with nonnegative integer exponents. -/
noncomputable def shiftedPoly (v : Fin n → ℤ) [NeZero n] : Polynomial ℂ :=
  let m : ℤ := Finset.univ.inf' Finset.univ_nonempty v
  ∑ i : Fin n, Polynomial.X ^ (v i - m).toNat

/-- Definitional expansion of `shiftedPoly`. -/
lemma shiftedPoly_def (v : Fin n → ℤ) [NeZero n] :
    shiftedPoly v =
      ∑ i : Fin n, Polynomial.X ^ (v i - Finset.univ.inf' Finset.univ_nonempty v).toNat := rfl

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- For every nonzero `t : ℂ`, `complexExpSum v t = t ^ min(v) * (shiftedPoly v).eval t`. -/
theorem complexExpSum_eq_zpow_mul_shiftedPoly_eval [NeZero n] (v : Fin n → ℤ) {t : ℂ}
    (ht : t ≠ 0) :
    complexExpSum v t =
      t ^ (Finset.univ.inf' Finset.univ_nonempty v) * (shiftedPoly v).eval t := by
  set m : ℤ := Finset.univ.inf' Finset.univ_nonempty v
  rw [complexExpSum_def, shiftedPoly_def, eval_finset_sum_poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm_le : m ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
  have htoNat : ((v i - m).toNat : ℤ) = v i - m := Int.toNat_of_nonneg (by omega)
  rw [Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast, htoNat, ← zpow_add₀ ht,
    add_sub_cancel]

/-- The shifted polynomial `shiftedPoly v` is nonzero whenever `n ≥ 1`. -/
theorem shiftedPoly_ne_zero [NeZero n] (v : Fin n → ℤ) : shiftedPoly v ≠ 0 := by
  intro hzero
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hzero
  rw [shiftedPoly_def, eval_finset_sum_poly] at heval
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Polynomial.eval_zero,
    Nat.cast_eq_zero] at heval
  exact NeZero.ne n heval

/-- **Fact (1)**: Each nonzero complex root $\xi$ of $F_v(t)$ produces a vertical tentacle line
$u = \log |\xi|$ of $\mathcal{A}(X_v)$ extending downward to $s \to -\infty$. -/
theorem mem_closure_amoebaGraph_of_root [NeZero n] (v : Fin n → ℤ) {ξ : ℂ} (hξ₀ : ξ ≠ 0)
    (hξ : complexExpSum v ξ = 0) {ε B : ℝ} (hε : 0 < ε) :
    ∃ x ∈ amoebaGraph v, |x 0 - Real.log ‖ξ‖| < ε ∧ x 1 < B := by
  have hcont_F : ContinuousAt (complexExpSum v) ξ := by
    have hfun : complexExpSum v = fun z : ℂ ↦ ∑ i : Fin n, z ^ (v i) :=
      funext (complexExpSum_def v)
    rw [hfun]
    suffices hgen : ∀ s : Finset (Fin n),
        ContinuousAt (fun z : ℂ ↦ ∑ i ∈ s, z ^ (v i)) ξ from hgen Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | @insert a s ha ih =>
      have hcongr : (fun z : ℂ ↦ ∑ i ∈ insert a s, z ^ (v i)) =
          fun z : ℂ ↦ z ^ (v a) + ∑ i ∈ s, z ^ (v i) := by ext z; exact Finset.sum_insert ha
      rw [hcongr]
      exact (continuousAt_id.zpow₀ (v a) (Or.inl hξ₀)).add ih
  have hcont_log : ContinuousAt (fun t : ℂ ↦ Real.log ‖t‖) ξ :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hξ₀)).comp continuous_norm.continuousAt
  have hlog_near : ∀ᶠ t in 𝓝[≠] ξ, |Real.log ‖t‖ - Real.log ‖ξ‖| < ε := by
    have h1 : Tendsto (fun t : ℂ ↦ Real.log ‖t‖) (𝓝[≠] ξ) (𝓝 (Real.log ‖ξ‖)) :=
      hcont_log.tendsto.mono_left nhdsWithin_le_nhds
    exact Metric.tendsto_nhds.mp h1 ε hε
  have hne_zero_near : ∀ᶠ t in 𝓝[≠] ξ, t ≠ 0 :=
    (isOpen_ne.eventually_mem hξ₀).filter_mono nhdsWithin_le_nhds
  have hF_ne_near : ∀ᶠ t in 𝓝[≠] ξ, complexExpSum v t ≠ 0 := by
    have hall : ∀ᶠ t in 𝓝[≠] ξ, ∀ r ∈ (shiftedPoly v).roots.toFinset, t ≠ r := by
      refine (Filter.eventually_all_finset _).mpr fun r _ ↦ ?_
      by_cases hrξ : r = ξ
      · subst hrξ
        exact eventually_nhdsWithin_of_forall fun _ ht ↦ ht
      · exact (isOpen_ne.eventually_mem (Ne.symm hrξ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne_zero_near, hall] with t ht₀ htr
    rw [complexExpSum_eq_zpow_mul_shiftedPoly_eval v ht₀]
    refine mul_ne_zero (zpow_ne_zero _ ht₀) ?_
    intro h0
    have hmem : t ∈ (shiftedPoly v).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (shiftedPoly_ne_zero v)).mpr h0)
    exact htr t hmem rfl
  have hnorm_tendsto : Tendsto (fun t : ℂ ↦ ‖complexExpSum v t‖) (𝓝[≠] ξ) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hF_ne_near.mono fun t ht ↦ norm_pos_iff.mpr ht⟩
    have h0 : Tendsto (fun t : ℂ ↦ ‖complexExpSum v t‖) (𝓝[≠] ξ) (𝓝 ‖complexExpSum v ξ‖) :=
      (continuous_norm.continuousAt.comp hcont_F).tendsto.mono_left nhdsWithin_le_nhds
    simpa [hξ] using h0
  have hlog_nhdsGT : Tendsto Real.log (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hlogF_lt : ∀ᶠ t in 𝓝[≠] ξ, Real.log ‖complexExpSum v t‖ < B :=
    (hlog_nhdsGT.comp hnorm_tendsto).eventually (eventually_lt_atBot B)
  have hev : ∀ᶠ t in 𝓝[≠] ξ,
      t ≠ 0 ∧ complexExpSum v t ≠ 0 ∧
        |Real.log ‖t‖ - Real.log ‖ξ‖| < ε ∧ Real.log ‖complexExpSum v t‖ < B :=
    hne_zero_near.and (hF_ne_near.and (hlog_near.and hlogF_lt))
  obtain ⟨t, ht₀, hFt₀, h0, h1⟩ := hev.exists
  refine ⟨![Real.log ‖t‖, Real.log ‖complexExpSum v t‖], ?_, by simpa using h0, by simpa using h1⟩
  exact (mem_amoebaGraph_iff).mpr ⟨t, ht₀, hFt₀, rfl⟩

/-- When $\min(v) = 0$, $F_v(t) \to \mu_0$ as $t \to 0$ in $\mathbb{C}$. -/
theorem tendsto_complexExpSum_nhds_zero_of_vecMin_eq_zero [NeZero n] (v : Fin n → ℤ)
    (hmin : vecMin (fun i ↦ (v i : ℝ)) = 0) :
    Tendsto (complexExpSum v) (𝓝 0) (𝓝 (minMult (fun i ↦ (v i : ℝ)) : ℂ)) := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hv_nonneg : ∀ i : Fin n, 0 ≤ v i := by
    intro i
    have hle : (0 : ℝ) ≤ (v i : ℝ) := hmin ▸ vecMin_le vr i
    exact_mod_cast hle
  have hsplit : ∀ t : ℂ, complexExpSum v t =
      (minMult vr : ℂ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < v i), t ^ (v i).toNat := by
    intro t
    rw [complexExpSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < v i)]
    have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬ 0 < v i) =
        Finset.univ.filter (fun i : Fin n ↦ vr i = vecMin vr) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnonneg := hv_nonneg i
      constructor
      · intro hlt
        have hv0 : v i = 0 := by omega
        simp [vr, hmin, hv0]
      · intro h0
        have hv0 : (v i : ℝ) = 0 := by simpa [vr, hmin] using h0
        have hv0' : v i = 0 := by exact_mod_cast hv0
        omega
    rw [hnot, add_comm]
    congr 1
    · have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i = vecMin vr),
          t ^ (v i) = 1 := by
        intro i hi
        have hvi : (v i : ℝ) = 0 := by
          have := (Finset.mem_filter.mp hi).2
          simpa [vr, hmin] using this
        have hvi0 : v i = 0 := by exact_mod_cast hvi
        simp [hvi0]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one, minMult_def,
        mult_def]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hpos : 0 < v i := (Finset.mem_filter.mp hi).2
      have htoNat : ((v i).toNat : ℤ) = v i := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast, htoNat]
  have hfun : complexExpSum v = fun t : ℂ ↦
      (minMult vr : ℂ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < v i), t ^ (v i).toNat := funext hsplit
  rw [hfun]
  have hsum_zero : Tendsto
      (fun t : ℂ ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < v i), t ^ (v i).toNat)
      (𝓝 0) (𝓝 0) := by
    suffices hgen : ∀ s : Finset (Fin n), (∀ i ∈ s, 0 < v i) →
        Tendsto (fun t : ℂ ↦ ∑ i ∈ s, t ^ (v i).toNat) (𝓝 0) (𝓝 0) from
      hgen _ fun _ hi ↦ (Finset.mem_filter.mp hi).2
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert a s ha ih =>
      intro hs
      have hpos : 0 < (v a).toNat := Int.lt_toNat.mpr (hs a (Finset.mem_insert_self a s))
      have hterm : Tendsto (fun t : ℂ ↦ t ^ (v a).toNat) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow hpos.ne'] using (continuous_pow (v a).toNat).tendsto (0 : ℂ)
      have hcongr : (fun t : ℂ ↦ ∑ i ∈ insert a s, t ^ (v i).toNat) =
          fun t : ℂ ↦ t ^ (v a).toNat + ∑ i ∈ s, t ^ (v i).toNat := by
        ext t; exact Finset.sum_insert ha
      rw [hcongr]
      nth_rw 2 [← add_zero (0 : ℂ)]
      exact hterm.add (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  have hadd0 : (minMult vr : ℂ) + 0 = (minMult (fun i ↦ (v i : ℝ)) : ℂ) := add_zero _
  nth_rw 2 [← hadd0]
  exact tendsto_const_nhds.add hsum_zero

/-- **Fact (2)**: When the lowest order term of $F_v(t)$ is a constant $\mu_0$ ($\min(v) = 0$),
$\log |F_v(t)| \to \log(\mu_0)$ as $t \to 0$ ($t \ne 0$). -/
theorem tendsto_log_norm_complexExpSum_nhdsNE_zero [NeZero n] (v : Fin n → ℤ)
    (hmin : vecMin (fun i ↦ (v i : ℝ)) = 0) :
    Tendsto (fun t : ℂ ↦ Real.log ‖complexExpSum v t‖) (𝓝[≠] 0)
      (𝓝 (Real.log (minMult (fun i ↦ (v i : ℝ))))) := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hpos : (0 : ℝ) < minMult vr := Nat.cast_pos.mpr (minMult_pos vr)
  have hF : Tendsto (complexExpSum v) (𝓝[≠] 0) (𝓝 (minMult vr : ℂ)) :=
    (tendsto_complexExpSum_nhds_zero_of_vecMin_eq_zero v hmin).mono_left nhdsWithin_le_nhds
  have hnorm : Tendsto (fun t : ℂ ↦ ‖complexExpSum v t‖) (𝓝[≠] 0) (𝓝 (minMult vr : ℝ)) := by
    have h1 := (continuous_norm.tendsto (minMult vr : ℂ)).comp hF
    rw [Complex.norm_natCast] at h1
    exact h1
  exact (Real.continuousAt_log hpos.ne').tendsto.comp hnorm

/-- **Fact (3), part 1**: Every point $(u, \mathcal{L}_v(e^u))$ on the graph of
$u \mapsto \mathcal{L}_v(e^u)$ lies in the amoeba $\mathcal{A}(X_v)$. -/
theorem upperBoundary_mem_amoebaGraph [NeZero n] (v : Fin n → ℤ) (u : ℝ) :
    ![u, logExpSum (fun i ↦ (v i : ℝ)) (Real.exp u)] ∈ amoebaGraph v := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hF_pos : 0 < expSum vr (Real.exp u) := expSum_pos vr hexp_pos
  refine (mem_amoebaGraph_iff).mpr ⟨(Real.exp u : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr hexp_pos.ne'
  · rw [complexExpSum_exp_ofReal]
    exact Complex.ofReal_ne_zero.mpr hF_pos.ne'
  · funext i
    match i with
    | ⟨0, _⟩ =>
      change Real.log ‖(Real.exp u : ℂ)‖ = u
      rw [Complex.norm_real, Real.norm_of_nonneg hexp_pos.le, Real.log_exp]
    | ⟨1, _⟩ =>
      change Real.log ‖complexExpSum v (Real.exp u : ℂ)‖ =
        logExpSum (fun i ↦ (v i : ℝ)) (Real.exp u)
      rw [complexExpSum_exp_ofReal, Complex.norm_real, Real.norm_of_nonneg hF_pos.le,
        logExpSum_def]

/-- **Fact (3), part 2**: Every point $(x_0, x_1) \in \mathcal{A}(X_v)$ satisfies
$x_1 \le \mathcal{L}_v(e^{x_0})$, so $u \mapsto \mathcal{L}_v(e^u)$ is the upper boundary of
$\mathcal{A}(X_v)$. -/
theorem le_logExpSum_of_mem_amoebaGraph (v : Fin n → ℤ) {x : Fin 2 → ℝ}
    (hx : x ∈ amoebaGraph v) :
    x 1 ≤ logExpSum (fun i ↦ (v i : ℝ)) (Real.exp (x 0)) := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  obtain ⟨t, ht₀, hFt₀, hxeq⟩ := (mem_amoebaGraph_iff).mp hx
  have hx0 : x 0 = Real.log ‖t‖ := by
    have := congrFun hxeq 0
    simpa using this.symm
  have hx1 : x 1 = Real.log ‖complexExpSum v t‖ := by
    have := congrFun hxeq 1
    simpa using this.symm
  have hnorm_t : ‖t‖ = Real.exp (x 0) := by
    rw [hx0, Real.exp_log (norm_pos_iff.mpr ht₀)]
  rw [hx1, logExpSum_def]
  refine Real.log_le_log (norm_pos_iff.mpr hFt₀) ?_
  rw [← hnorm_t]
  exact norm_complexExpSum_le_expSum_norm v t

/-- **Fact (4)**: For $u \ne 0$, $L_v(e^u) = \mathcal{L}_v(e^u) / u$ is the slope of the ray from
the origin to $(u, \mathcal{L}_v(e^u)) \in \mathcal{A}(X_v)$. -/
theorem logApprox_exp_eq_ray_slope (v : Fin n → ℤ) {u : ℝ} (hu : u ≠ 0) :
    logApprox (fun i ↦ (v i : ℝ)) (Real.exp u) =
      logExpSum (fun i ↦ (v i : ℝ)) (Real.exp u) / u := by
  rw [logApprox_exp _ hu, div_eq_inv_mul]

/-- **Fact (5)**: $\mathcal{D}_v^{(k)}(e^u) = \frac{d^k}{du^k}\mathcal{L}_v(e^u)$. -/
theorem uDeriv_exp_eq_iteratedDeriv (v : Fin n → ℤ) (k : ℕ) (u : ℝ) :
    uDeriv (fun i ↦ (v i : ℝ)) k (Real.exp u) =
      iteratedDeriv k (fun x ↦ logExpSum (fun i ↦ (v i : ℝ)) (Real.exp x)) u :=
  uDeriv_exp (fun i ↦ (v i : ℝ)) k u

/-- **Fact (6)**: $R_v^{(1)}(e^u) = \mathcal{D}_v^{(1)}(e^u)$ is the slope of the tangent line to
the upper boundary of $\mathcal{A}(X_v)$ at $(u, \mathcal{L}_v(e^u))$. -/
theorem higherRatio_one_exp_eq_slope [NeZero n] (v : Fin n → ℤ) (u : ℝ) :
    higherRatio (fun i ↦ (v i : ℝ)) 1 (Real.exp u) =
      deriv (fun x ↦ logExpSum (fun i ↦ (v i : ℝ)) (Real.exp x)) u := by
  rw [higherRatio_one _ (Real.exp_pos u), ratioApprox_exp_eq_deriv_logExpSum_exp]

end AmoebaFacts

/-! ### 3. Proposition 4.1: Tentacle Lines of $\mathcal{A}(X_v)$ -/

section TentacleLines

variable {n : ℕ}

/-- Shifting the integer exponent vector `v` by `a : ℤ` scales $F_v(t)$ by $t^a$ on $t \ne 0$. -/
theorem complexExpSum_add_const (v : Fin n → ℤ) (a : ℤ) {t : ℂ} (ht : t ≠ 0) :
    complexExpSum (fun i ↦ v i + a) t = t ^ a * complexExpSum v t := by
  rw [complexExpSum_def, complexExpSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zpow_add₀ ht, mul_comm]

/-- Translating $v \mapsto v + a$ shears the amoeba $\mathcal{A}(X_v)$ by
$(u, s) \mapsto (u, s + a u)$. -/
theorem amoebaGraph_add_const (v : Fin n → ℤ) (a : ℤ) :
    amoebaGraph (fun i ↦ v i + a) =
      (fun x : Fin 2 → ℝ ↦ ![x 0, x 1 + (a : ℝ) * x 0]) '' amoebaGraph v := by
  have hcoord : ∀ {t : ℂ}, t ≠ 0 → complexExpSum v t ≠ 0 →
      (![Real.log ‖t‖, Real.log ‖complexExpSum (fun i ↦ v i + a) t‖] : Fin 2 → ℝ) =
        ![Real.log ‖t‖, Real.log ‖complexExpSum v t‖ + (a : ℝ) * Real.log ‖t‖] := by
    intro t ht₀ hFv₀
    ext i; fin_cases i
    · simp
    · simp only [complexExpSum_add_const v a ht₀, norm_mul, norm_zpow]
      rw [Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr ht₀)) (norm_ne_zero_iff.mpr hFv₀),
        Real.log_zpow, add_comm]
  ext y
  simp only [Set.mem_image, mem_amoebaGraph_iff]
  constructor
  · rintro ⟨t, ht₀, hFt₀, rfl⟩
    have hFv₀ : complexExpSum v t ≠ 0 := by
      rw [complexExpSum_add_const v a ht₀] at hFt₀; exact right_ne_zero_of_mul hFt₀
    exact ⟨![Real.log ‖t‖, Real.log ‖complexExpSum v t‖], ⟨t, ht₀, hFv₀, rfl⟩,
      (hcoord ht₀ hFv₀).symm⟩
  · rintro ⟨x, ⟨t, ht₀, hFv₀, rfl⟩, rfl⟩
    have hFt₀ : complexExpSum (fun i ↦ v i + a) t ≠ 0 := by
      rw [complexExpSum_add_const v a ht₀]; exact mul_ne_zero (zpow_ne_zero _ ht₀) hFv₀
    exact ⟨t, ht₀, hFt₀, hcoord ht₀ hFv₀⟩

/-- Counterexample to the horizontal shear $(u, s) \mapsto (u - as, s)$ stated in the proof of
Proposition 4.1 (`\label{prop:tentacleLines}`, `SmoothMax.tex` line 803): for
$v = (0) \in \mathbb{Z}^1$ and $a = 1$, $(1, 1) \in \mathcal{A}(X_{v + \mathbf{1}})$, whereas every
point in the image of $\mathcal{A}(X_v)$ under $(u, s) \mapsto (u - s, s)$ has second coordinate
$0 \ne 1$. -/
theorem amoebaGraph_shear_counterexample :
    let v : Fin 1 → ℤ := ![0]
    (![1, 1] : Fin 2 → ℝ) ∈ amoebaGraph (fun i ↦ v i + 1) ∧
      (![1, 1] : Fin 2 → ℝ) ∉
        (fun x : Fin 2 → ℝ ↦ ![x 0 - (1 : ℝ) * x 1, x 1]) '' amoebaGraph v := by
  intro v
  refine ⟨?_, ?_⟩
  · rw [mem_amoebaGraph_iff]
    refine ⟨(Real.exp 1 : ℂ), Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 1), ?_, ?_⟩
    · simp [v, complexExpSum_def]
    · ext i; fin_cases i <;> simp [v, complexExpSum_def, Complex.norm_exp]
  · rintro ⟨x, hx, hxeq⟩
    rw [mem_amoebaGraph_iff] at hx
    obtain ⟨t, _, _, rfl⟩ := hx
    have h1 := congrFun hxeq 1
    simp [v, complexExpSum_def] at h1

/-- **Proposition 4.1 (a)**: As $u \to +\infty$, the upper boundary $s = \mathcal{L}_v(e^u)$
is asymptotic to the tentacle line $s = \log(\mu_M) + M u$. -/
theorem tendsto_upper_tentacleLine [NeZero n] (v : Fin n → ℤ) :
    Tendsto
      (fun u : ℝ ↦
        logExpSum (fun i ↦ (v i : ℝ)) (Real.exp u) -
          (Real.log (maxMult (fun i ↦ (v i : ℝ))) + vecMax (fun i ↦ (v i : ℝ)) * u))
      atTop (𝓝 0) := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hpos : (0 : ℝ) < maxMult vr := Nat.cast_pos.mpr (maxMult_pos vr)
  have hdiff : ∀ᶠ u : ℝ in atTop,
      logExpSum vr (Real.exp u) - (Real.log (maxMult vr) + vecMax vr * u) =
        Real.log ((maxMult vr : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr),
            Real.exp ((vr i - vecMax vr) * u)) - Real.log (maxMult vr) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    have hLA := logApprox_sub_vecMax_eq vr (Real.exp_pos u) hexp_gt.ne'
    rw [logApprox_exp vr hu.ne', Real.log_exp] at hLA
    have hmul : logExpSum vr (Real.exp u) - vecMax vr * u =
        Real.log ((maxMult vr : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr),
            (Real.exp u) ^ (vr i - vecMax vr)) := by
      have h1 := congrArg (fun z : ℝ ↦ z * u) hLA
      rw [sub_mul, mul_right_comm _ _ u, inv_mul_cancel₀ hu.ne', one_mul,
        div_mul_cancel₀ _ hu.ne'] at h1
      exact h1
    have hrpow : ∀ i : Fin n, (Real.exp u) ^ (vr i - vecMax vr) =
        Real.exp ((vr i - vecMax vr) * u) := by
      intro i
      rw [← Real.exp_mul, mul_comm]
    simp_rw [hrpow] at hmul
    linarith
  rw [tendsto_congr' hdiff]
  have hsum_zero : Tendsto
      (fun u : ℝ ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr),
          Real.exp ((vr i - vecMax vr) * u))
      atTop (𝓝 0) := by
    suffices hgen : ∀ s : Finset (Fin n), (∀ i ∈ s, vr i < vecMax vr) →
        Tendsto (fun u : ℝ ↦ ∑ i ∈ s, Real.exp ((vr i - vecMax vr) * u)) atTop (𝓝 0) from
      hgen _ fun _ hi ↦ (Finset.mem_filter.mp hi).2
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert a s ha ih =>
      intro hs
      have hneg : vr a - vecMax vr < 0 := sub_neg.mpr (hs a (Finset.mem_insert_self a s))
      have hterm : Tendsto (fun u : ℝ ↦ Real.exp ((vr a - vecMax vr) * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
      have hcongr : (fun u : ℝ ↦ ∑ i ∈ insert a s, Real.exp ((vr i - vecMax vr) * u)) =
          fun u : ℝ ↦ Real.exp ((vr a - vecMax vr) * u) +
            ∑ i ∈ s, Real.exp ((vr i - vecMax vr) * u) := by ext u; exact Finset.sum_insert ha
      rw [hcongr]
      simpa using hterm.add (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  have harg : Tendsto
      (fun u : ℝ ↦
        (maxMult vr : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr),
            Real.exp ((vr i - vecMax vr) * u))
      atTop (𝓝 (maxMult vr : ℝ)) := by
    simpa using tendsto_const_nhds.add hsum_zero
  have hlog : Tendsto
      (fun u : ℝ ↦
        Real.log ((maxMult vr : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr),
            Real.exp ((vr i - vecMax vr) * u)))
      atTop (𝓝 (Real.log (maxMult vr))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp harg
  simpa using hlog.sub (tendsto_const_nhds (x := Real.log (maxMult vr)))

/-- **Proposition 4.1 (b)**: As $u \to -\infty$, $s = \mathcal{L}_v(e^u)$ is asymptotic to the
tentacle line $s = \log(\mu_m) + m u$ where $m = \min(v)$. -/
theorem tendsto_lower_tentacleLine [NeZero n] (v : Fin n → ℤ) :
    Tendsto
      (fun u : ℝ ↦
        logExpSum (fun i ↦ (v i : ℝ)) (Real.exp u) -
          (Real.log (minMult (fun i ↦ (v i : ℝ))) + vecMin (fun i ↦ (v i : ℝ)) * u))
      atBot (𝓝 0) := by
  have hneg := (tendsto_upper_tentacleLine (-v)).comp tendsto_neg_atBot_atTop
  refine hneg.congr fun u ↦ ?_
  dsimp only [Function.comp_apply]
  have hvr : (fun i : Fin n ↦ ((-v) i : ℝ)) = -(fun i : Fin n ↦ (v i : ℝ)) := by
    ext i; simp
  have hexp_inv : logExpSum (fun i ↦ (v i : ℝ)) (Real.exp u) =
      logExpSum (-(fun i : Fin n ↦ (v i : ℝ))) (Real.exp (-u)) := by
    rw [Real.exp_neg, logExpSum_inv _ (Real.exp_pos u), neg_neg]
  rw [hvr, maxMult_neg, vecMax_neg, hexp_inv]
  ring

end TentacleLines

/-! ### 4. Example 4.2: Multiplicity Vector and Two Vertical Tentacle Lines -/

section Example42

/-- The vector $v = [0_8, 1_5, 2_{40}, 3_5, 4_{40}] \in \mathbb{Z}^{98}$ from Example 4.2. -/
def ex42Vec : Fin 98 → ℤ := fun i ↦
  if i.1 < 8 then 0 else if i.1 < 13 then 1 else if i.1 < 53 then 2 else if i.1 < 58 then 3 else 4

/-- Maximum entry of `ex42Vec` is `4`. -/
theorem ex42Vec_vecMax : vecMax (fun i ↦ (ex42Vec i : ℝ)) = 4 := by
  apply le_antisymm
  · rw [vecMax_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
    dsimp only [ex42Vec]; split_ifs <;> norm_num
  · have h58 : (ex42Vec ⟨58, by omega⟩ : ℝ) = 4 := by simp [ex42Vec]
    exact h58 ▸ le_vecMax (fun i ↦ (ex42Vec i : ℝ)) ⟨58, by omega⟩

/-- Minimum entry of `ex42Vec` is `0`. -/
theorem ex42Vec_vecMin : vecMin (fun i ↦ (ex42Vec i : ℝ)) = 0 := by
  apply le_antisymm
  · have h0 : (ex42Vec ⟨0, by omega⟩ : ℝ) = 0 := by simp [ex42Vec]
    exact h0 ▸ vecMin_le (fun i ↦ (ex42Vec i : ℝ)) ⟨0, by omega⟩
  · rw [vecMin_def]; refine Finset.le_inf' _ _ fun i _ ↦ ?_
    dsimp only [ex42Vec]; split_ifs <;> norm_num

private lemma ex42Vec_mult_int (c : ℤ) :
    mult (fun i ↦ (ex42Vec i : ℝ)) (c : ℝ) =
      ((Finset.range 98).filter fun k ↦
        (if k < 8 then (0 : ℤ) else if k < 13 then 1 else if k < 53 then 2
          else if k < 58 then 3 else 4) = c).card := by
  rw [mult_def]
  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_inj] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro k hk
    obtain ⟨hk98, hkc⟩ := Finset.mem_filter.mp hk
    refine ⟨⟨k, Finset.mem_range.mp hk98⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_inj]; exact hkc

/-- Maximum multiplicity of `ex42Vec` is `40`. -/
theorem ex42Vec_maxMult : maxMult (fun i ↦ (ex42Vec i : ℝ)) = 40 := by
  rw [maxMult_def, ex42Vec_vecMax]; have h := ex42Vec_mult_int 4; norm_num at h; rw [h]; decide

/-- Minimum multiplicity of `ex42Vec` is `8`. -/
theorem ex42Vec_minMult : minMult (fun i ↦ (ex42Vec i : ℝ)) = 8 := by
  rw [minMult_def, ex42Vec_vecMin]; have h := ex42Vec_mult_int 0; norm_num at h; rw [h]; decide

/-- Combined vector statistics for `ex42Vec`: `M = 4`, `m = 0`, `μ_M = 40`, `μ_m = 8`. -/
theorem ex42Vec_stats :
    vecMax (fun i ↦ (ex42Vec i : ℝ)) = 4 ∧
      vecMin (fun i ↦ (ex42Vec i : ℝ)) = 0 ∧
      maxMult (fun i ↦ (ex42Vec i : ℝ)) = 40 ∧
      minMult (fun i ↦ (ex42Vec i : ℝ)) = 8 :=
  ⟨ex42Vec_vecMax, ex42Vec_vecMin, ex42Vec_maxMult, ex42Vec_minMult⟩

/-- Exact polynomial formula $F_v(t) = 8 + 5 t + 40 t^2 + 5 t^3 + 40 t^4$ for Example 4.2. -/
theorem complexExpSum_ex42Vec_eq (t : ℂ) :
    complexExpSum ex42Vec t = 8 + 5 * t + 40 * t ^ 2 + 5 * t ^ 3 + 40 * t ^ 4 := by
  rw [complexExpSum_def]
  simp only [ex42Vec]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    t ^ (if k < 8 then (0 : ℤ) else if k < 13 then 1
      else if k < 53 then 2 else if k < 58 then 3 else 4))]
  have hterm : ∀ k ∈ Finset.range 98,
      t ^ (if k < 8 then (0 : ℤ) else if k < 13 then 1 else if k < 53 then 2
        else if k < 58 then 3 else 4) =
      if k < 8 then 1 else if k < 13 then t else if k < 53 then t ^ 2
        else if k < 58 then t ^ 3 else t ^ 4 := by
    intro k _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  have h1 : ((Finset.range 98).filter fun k ↦ k < 8).card = 8 := by decide
  have h2 : ((Finset.range 98).filter fun k ↦ ¬ k < 8 ∧ k < 13).card = 5 := by decide
  have h3 : ((Finset.range 98).filter fun k ↦ ¬ k < 8 ∧ ¬ k < 13 ∧ k < 53).card = 40 := by decide
  have h4 : ((Finset.range 98).filter fun k ↦ ¬ k < 8 ∧ ¬ k < 13 ∧ ¬ k < 53 ∧ k < 58).card = 5 := by
    decide
  have h5 : ((Finset.range 98).filter fun k ↦
      ¬ k < 8 ∧ ¬ k < 13 ∧ ¬ k < 53 ∧ ¬ k < 58).card = 40 := by decide
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter, and_assoc]
  rw [h1, h2, h3, h4, h5]
  push_cast
  ring

private noncomputable def ex42Poly : Polynomial ℂ :=
  Polynomial.C 8 + Polynomial.C 5 * Polynomial.X + Polynomial.C 40 * Polynomial.X ^ 2 +
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C 40 * Polynomial.X ^ 4

private lemma ex42Poly_eval (t : ℂ) :
    ex42Poly.eval t = 8 + 5 * t + 40 * t ^ 2 + 5 * t ^ 3 + 40 * t ^ 4 := by
  simp [ex42Poly]

private lemma ex42Poly_eval_conj {ξ : ℂ} (hξ : ex42Poly.eval ξ = 0) :
    ex42Poly.eval (starRingEnd ℂ ξ) = 0 := by
  rw [ex42Poly_eval] at hξ ⊢
  have h1 : starRingEnd ℂ (8 + 5 * ξ + 40 * ξ ^ 2 + 5 * ξ ^ 3 + 40 * ξ ^ 4) = 0 := by
    rw [hξ, map_zero]
  simpa only [map_add, map_mul, map_pow, map_ofNat] using h1

private lemma ex42Poly_ne_zero_of_im_eq_zero {ξ : ℂ} (him : ξ.im = 0) :
    ex42Poly.eval ξ ≠ 0 := by
  have hre : (ξ.re : ℂ) = ξ := Complex.ext rfl him.symm
  rw [← hre, ex42Poly_eval]
  intro h0
  have hreal : (8 : ℝ) + 5 * ξ.re + 40 * ξ.re ^ 2 + 5 * ξ.re ^ 3 + 40 * ξ.re ^ 4 = 0 := by
    have h := congrArg Complex.re h0
    norm_cast at h
  set x : ℝ := ξ.re
  by_cases hx : 0 ≤ x ∨ x ≤ -(1 / 8 : ℝ)
  · rcases hx with hx0 | hx8
    · nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    · have hfac : 8 + 5 * x + 40 * x ^ 2 + 5 * x ^ 3 + 40 * x ^ 4 =
          8 + 5 * x * (1 + 8 * x) * (1 + x ^ 2) := by ring
      have hpos1 : 0 ≤ 5 * x * (1 + 8 * x) := by nlinarith
      have hpos2 : 0 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
      nlinarith [mul_nonneg hpos1 hpos2]
  · push Not at hx
    have hx_lo : -(1 / 8 : ℝ) < x := hx.2
    have hx_hi : x < 0 := hx.1
    have h1 : x ^ 2 < 1 := by nlinarith
    have h2 : -1 < x ^ 3 := by nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]

private lemma ex42Poly_natDegree : ex42Poly.natDegree = 4 := by
  have h4 := Polynomial.natDegree_C_mul_X_pow 4 (40 : ℂ) (by norm_num)
  have h3 := Polynomial.natDegree_C_mul_X_pow 3 (5 : ℂ) (by norm_num)
  have h2 := Polynomial.natDegree_C_mul_X_pow 2 (40 : ℂ) (by norm_num)
  have h1 := Polynomial.natDegree_C_mul_X (5 : ℂ) (by norm_num)
  have h0 := Polynomial.natDegree_C (8 : ℂ)
  have ha : (Polynomial.C (8 : ℂ) + Polynomial.C 5 * Polynomial.X).natDegree = 1 := by
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> omega
  have hb : (Polynomial.C (8 : ℂ) + Polynomial.C 5 * Polynomial.X +
      Polynomial.C 40 * Polynomial.X ^ 2).natDegree = 2 := by
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> omega
  have hc : (Polynomial.C (8 : ℂ) + Polynomial.C 5 * Polynomial.X +
      Polynomial.C 40 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X ^ 3).natDegree = 3 := by
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> omega
  rw [ex42Poly, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> omega

private lemma ex42Poly_leadingCoeff : ex42Poly.leadingCoeff = 40 := by
  rw [Polynomial.leadingCoeff, ex42Poly_natDegree]
  simp [ex42Poly, Polynomial.coeff_X_pow]

private lemma ex42Poly_ne_zero : ex42Poly ≠ 0 := by
  intro h
  have := ex42Poly_leadingCoeff
  simp [h] at this

private lemma ex42Poly_not_sq_dvd {ξ : ℂ} (hξ : ex42Poly.eval ξ = 0) :
    ¬ (Polynomial.X - Polynomial.C ξ) ^ 2 ∣ ex42Poly := by
  rintro ⟨R, hR⟩
  have hderiv : ex42Poly.derivative.eval ξ = 0 := by
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp
  have he1 : 8 + 5 * ξ + 40 * ξ ^ 2 + 5 * ξ ^ 3 + 40 * ξ ^ 4 = 0 := by
    rwa [ex42Poly_eval] at hξ
  have he2 : 5 + 80 * ξ + 15 * ξ ^ 2 + 160 * ξ ^ 3 = 0 := by
    have hd : ex42Poly.derivative.eval ξ =
        5 + 80 * ξ + 15 * ξ ^ 2 + 160 * ξ ^ 3 := by
      simp only [ex42Poly, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      norm_num
      ring
    rwa [hd] at hderiv
  have hcomb1 : 52 + 335 * ξ + 140 * ξ ^ 2 + 645 * ξ ^ 3 = 0 := by
    linear_combination (4 - ξ) * he2 + 4 * he1
  have hcomb2 : -5095 - 2000 * ξ - 12725 * ξ ^ 2 = 0 := by
    linear_combination 645 * he2 - 160 * hcomb1
  have hcomb3 :
      (12725 ^ 2 * 335 - 645 * 12725 * 5095 - (140 * 12725 - 645 * 2000) * 2000) * ξ +
        (12725 ^ 2 * 52 - (140 * 12725 - 645 * 2000) * 5095) = 0 := by
    linear_combination
      12725 ^ 2 * hcomb1 + (645 * 12725 * ξ + (140 * 12725 - 645 * 2000)) * hcomb2
  have him : ξ.im = 0 := by
    have h := congrArg Complex.im hcomb3
    norm_num at h
    exact h
  exact ex42Poly_ne_zero_of_im_eq_zero him hξ

/-- **Example 4.2**: $F_v(t) = 8 + 5 t + 40 t^2 + 5 t^3 + 40 t^4$ has two pairs of non-real
complex conjugate roots $\xi_1, \overline{\xi_1}$ and $\xi_2, \overline{\xi_2}$ with distinct
moduli `‖ξ₁‖ ≠ ‖ξ₂‖`, accounting for all complex roots of $F_v(t)$ and producing two distinct
vertical tentacle lines $u = \log |\xi_1|$ and $u = \log |\xi_2|$ of $\mathcal{A}(X_v)$. -/
theorem ex42Vec_two_conjugate_root_pairs :
    ∃ ξ₁ ξ₂ : ℂ,
      ξ₁ ≠ 0 ∧ ξ₂ ≠ 0 ∧
      starRingEnd ℂ ξ₁ ≠ ξ₁ ∧ starRingEnd ℂ ξ₂ ≠ ξ₂ ∧
      ‖ξ₁‖ ≠ ‖ξ₂‖ ∧
      complexExpSum ex42Vec ξ₁ = 0 ∧ complexExpSum ex42Vec (starRingEnd ℂ ξ₁) = 0 ∧
      complexExpSum ex42Vec ξ₂ = 0 ∧ complexExpSum ex42Vec (starRingEnd ℂ ξ₂) = 0 ∧
      ∀ ξ : ℂ, complexExpSum ex42Vec ξ = 0 → ‖ξ‖ = ‖ξ₁‖ ∨ ‖ξ‖ = ‖ξ₂‖ := by
  have hdeg4 : 0 < ex42Poly.degree := by
    rw [Polynomial.degree_eq_natDegree ex42Poly_ne_zero, ex42Poly_natDegree]
    decide
  obtain ⟨ξ₁, hξ₁⟩ := IsAlgClosed.exists_root ex42Poly hdeg4.ne'
  rw [Polynomial.IsRoot] at hξ₁
  have hξ₁_conj := ex42Poly_eval_conj hξ₁
  have hξ₁_im : ξ₁.im ≠ 0 := fun h ↦ ex42Poly_ne_zero_of_im_eq_zero h hξ₁
  have hξ₁_ne_conj : starRingEnd ℂ ξ₁ ≠ ξ₁ := fun h ↦ hξ₁_im (Complex.conj_eq_iff_im.mp h)
  have hξ₁_ne0 : ξ₁ ≠ 0 := fun h ↦ hξ₁_im (by simp [h])
  set L₁ : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C ξ₁) * (Polynomial.X - Polynomial.C (starRingEnd ℂ ξ₁))
  have hL₁_dvd : L₁ ∣ ex42Poly := by
    refine IsCoprime.mul_dvd ?_ (Polynomial.dvd_iff_isRoot.mpr hξ₁)
      (Polynomial.dvd_iff_isRoot.mpr hξ₁_conj)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr hξ₁_ne_conj.symm))
  obtain ⟨Q, hQ⟩ := hL₁_dvd
  have hL₁_monic : L₁.Monic :=
    (Polynomial.monic_X_sub_C ξ₁).mul (Polynomial.monic_X_sub_C (starRingEnd ℂ ξ₁))
  have hL₁_deg : L₁.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact ex42Poly_ne_zero hQ
  have hQ_deg : Q.natDegree = 2 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [ex42Poly_natDegree, Polynomial.natDegree_mul hL₁_monic.ne_zero hQ_ne0, hL₁_deg] at hd
    omega
  have hQ_pos_deg : (0 : WithBot ℕ) < Q.degree := by
    rw [Polynomial.degree_eq_natDegree hQ_ne0, hQ_deg]
    decide
  obtain ⟨ξ₂, hξ₂Q⟩ := IsAlgClosed.exists_root Q hQ_pos_deg.ne'
  rw [Polynomial.IsRoot] at hξ₂Q
  have hξ₂ : ex42Poly.eval ξ₂ = 0 := by
    rw [hQ, Polynomial.eval_mul, hξ₂Q, mul_zero]
  have hξ₂_conj := ex42Poly_eval_conj hξ₂
  have hξ₂_im : ξ₂.im ≠ 0 := fun h ↦ ex42Poly_ne_zero_of_im_eq_zero h hξ₂
  have hξ₂_ne_conj : starRingEnd ℂ ξ₂ ≠ ξ₂ := fun h ↦ hξ₂_im (Complex.conj_eq_iff_im.mp h)
  have hξ₂_ne0 : ξ₂ ≠ 0 := fun h ↦ hξ₂_im (by simp [h])
  have hξ₂_conjQ : Q.eval (starRingEnd ℂ ξ₂) = 0 := by
    have hev := congrArg (Polynomial.eval (starRingEnd ℂ ξ₂)) hQ
    rw [hξ₂_conj, Polynomial.eval_mul] at hev
    have hnot_root : ∀ w : ℂ, ex42Poly.eval w = 0 →
        (Polynomial.X - Polynomial.C w) ∣ L₁ → (Polynomial.X - Polynomial.C w) ∣ Q → False := by
      intro w hw hL1w hQw
      apply ex42Poly_not_sq_dvd hw
      rw [hQ, sq]
      exact mul_dvd_mul hL1w hQw
    have hL₁_ne : L₁.eval (starRingEnd ℂ ξ₂) ≠ 0 := by
      simp only [L₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_ne_zero_iff, sub_ne_zero]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h' : ξ₂ = starRingEnd ℂ ξ₁ := by simpa using congrArg (starRingEnd ℂ) h
        exact hnot_root (starRingEnd ℂ ξ₁) hξ₁_conj (dvd_mul_left _ _)
          (Polynomial.dvd_iff_isRoot.mpr (h' ▸ hξ₂Q))
      · have h' : ξ₂ = ξ₁ := by simpa using congrArg (starRingEnd ℂ) h
        exact hnot_root ξ₁ hξ₁ (dvd_mul_right _ _)
          (Polynomial.dvd_iff_isRoot.mpr (h' ▸ hξ₂Q))
    exact (mul_eq_zero.mp hev.symm).resolve_left hL₁_ne
  set L₂ : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C ξ₂) * (Polynomial.X - Polynomial.C (starRingEnd ℂ ξ₂))
  have hL₂_dvd : L₂ ∣ Q := by
    refine IsCoprime.mul_dvd ?_ (Polynomial.dvd_iff_isRoot.mpr hξ₂Q)
      (Polynomial.dvd_iff_isRoot.mpr hξ₂_conjQ)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr hξ₂_ne_conj.symm))
  obtain ⟨C₀, hC₀⟩ := hL₂_dvd
  have hL₂_monic : L₂.Monic :=
    (Polynomial.monic_X_sub_C ξ₂).mul (Polynomial.monic_X_sub_C (starRingEnd ℂ ξ₂))
  have hL₂_deg : L₂.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hC₀_ne0 : C₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hC₀
    exact hQ_ne0 hC₀
  have hC₀_deg : C₀.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hC₀
    rw [hQ_deg, Polynomial.natDegree_mul hL₂_monic.ne_zero hC₀_ne0, hL₂_deg] at hd
    omega
  have hC₀_eq : C₀ = Polynomial.C 40 := by
    have hL12_monic : (L₁ * L₂).Monic := hL₁_monic.mul hL₂_monic
    have hL12_deg : (L₁ * L₂).natDegree = 4 := by
      rw [Polynomial.natDegree_mul hL₁_monic.ne_zero hL₂_monic.ne_zero, hL₁_deg, hL₂_deg]
    have hC0c := Polynomial.eq_C_of_natDegree_eq_zero hC₀_deg
    have hQ4 : ex42Poly = Polynomial.C (C₀.coeff 0) * (L₁ * L₂) := by
      rw [hQ, hC₀]
      nth_rw 1 [hC0c]
      rw [← mul_assoc, mul_comm (L₁ * L₂)]
    have hc4 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 4) hQ4
    have hex4 : ex42Poly.coeff 4 = 40 := by
      simp [ex42Poly, Polynomial.coeff_X_pow]
    rw [hex4, Polynomial.coeff_C_mul, ← hL12_deg, Polynomial.coeff_natDegree,
      hL12_monic.leadingCoeff, mul_one] at hc4
    rw [hC0c, ← hc4]
  have hfac_eval : ∀ t : ℂ,
      8 + 5 * t + 40 * t ^ 2 + 5 * t ^ 3 + 40 * t ^ 4 =
        40 * ((t - ξ₁) * (t - starRingEnd ℂ ξ₁)) * ((t - ξ₂) * (t - starRingEnd ℂ ξ₂)) := by
    intro t
    have h1 := congrArg (Polynomial.eval t) hQ
    rw [ex42Poly_eval, hC₀, hC₀_eq] at h1
    simp only [L₁, L₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h1
    linear_combination h1
  have hmod_ne : ‖ξ₁‖ ≠ ‖ξ₂‖ := by
    intro hnorm_eq
    have hquad_eq : ∀ (z t : ℂ),
        (t - z) * (t - starRingEnd ℂ z) =
          t ^ 2 - 2 * (z.re : ℂ) * t + ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z t
      have hsum : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
        simpa [two_mul] using Complex.add_conj z
      have hprod : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (t - z) * (t - starRingEnd ℂ z)
          = t ^ 2 - (z + starRingEnd ℂ z) * t + z * starRingEnd ℂ z := by ring
        _ = t ^ 2 - 2 * (z.re : ℂ) * t + ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hsum, hprod]
    have h0 := hfac_eval 0
    rw [hquad_eq ξ₁ 0, hquad_eq ξ₂ 0, hnorm_eq] at h0
    have h0_re := congrArg Complex.re h0
    simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_sub, neg_zero, zero_add,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im] at h0_re
    have h1 := hfac_eval 1
    have hm1 := hfac_eval (-1)
    rw [hquad_eq ξ₁ 1, hquad_eq ξ₂ 1, hnorm_eq] at h1
    rw [hquad_eq ξ₁ (-1), hquad_eq ξ₂ (-1), hnorm_eq] at hm1
    have hm1_pows : (-1 : ℂ) ^ 2 = 1 ∧ (-1 : ℂ) ^ 3 = -1 ∧ (-1 : ℂ) ^ 4 = 1 := by norm_num
    rw [hm1_pows.1, hm1_pows.2.1, hm1_pows.2.2] at hm1
    have hdiff := congrArg Complex.re (congrArg₂ (· - ·) h1 hm1)
    simp only [one_pow, mul_one, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im] at hdiff
    have hI := hfac_eval Complex.I
    rw [hquad_eq ξ₁ Complex.I, hquad_eq ξ₂ Complex.I, hnorm_eq] at hI
    have hI_im := congrArg Complex.im hI
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
    have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
    rw [hI2, hI3, hI4] at hI_im
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.add_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] at hI_im
    have hprod0 : (1 - ‖ξ₂‖ ^ 2) * (ξ₁.re + ξ₂.re) = 0 := by linarith
    rcases mul_eq_zero.mp hprod0 with h1r | hsum0
    · nlinarith
    · have hlin : 160 * (1 + ‖ξ₂‖ ^ 2) * (ξ₁.re + ξ₂.re) = -20 := by linarith
      rw [hsum0] at hlin
      norm_num at hlin
  refine ⟨ξ₁, ξ₂, hξ₁_ne0, hξ₂_ne0, hξ₁_ne_conj, hξ₂_ne_conj, hmod_ne,
    by rw [complexExpSum_ex42Vec_eq, ← ex42Poly_eval]; exact hξ₁,
    by rw [complexExpSum_ex42Vec_eq, ← ex42Poly_eval]; exact hξ₁_conj,
    by rw [complexExpSum_ex42Vec_eq, ← ex42Poly_eval]; exact hξ₂,
    by rw [complexExpSum_ex42Vec_eq, ← ex42Poly_eval]; exact hξ₂_conj, ?_⟩
  intro ξ hξ
  rw [complexExpSum_ex42Vec_eq, hfac_eval] at hξ
  simp only [mul_eq_zero, sub_eq_zero] at hξ
  rcases hξ with ((h40 | (h1 | h2)) | (h3 | h4))
  · norm_num at h40
  · exact Or.inl (congrArg norm h1)
  · exact Or.inl ((congrArg norm h2).trans (Complex.norm_conj ξ₁))
  · exact Or.inr (congrArg norm h3)
  · exact Or.inr ((congrArg norm h4).trans (Complex.norm_conj ξ₂))

end Example42

/-! ### 5. Order Map Contour Integral Degeneration -/

section OrderMap

variable {n : ℕ}

/-- Complex derivative $F_v'(t) = \sum_{i=1}^n v_i t^{v_i - 1}$ on $t \ne 0$. -/
noncomputable def complexExpSumDeriv (v : Fin n → ℤ) (t : ℂ) : ℂ :=
  ∑ i : Fin n, (v i : ℂ) * t ^ (v i - 1)

/-- Definitional expansion of `complexExpSumDeriv`. -/
lemma complexExpSumDeriv_def (v : Fin n → ℤ) (t : ℂ) :
    complexExpSumDeriv v t = ∑ i : Fin n, (v i : ℂ) * t ^ (v i - 1) := rfl

/-- Complex differentiability of `complexExpSum v` at every nonzero point `t : ℂ`. -/
theorem hasDerivAt_complexExpSum (v : Fin n → ℤ) {t : ℂ} (ht : t ≠ 0) :
    HasDerivAt (complexExpSum v) (complexExpSumDeriv v t) t := by
  have hfun : complexExpSum v = fun z : ℂ ↦ ∑ i : Fin n, z ^ (v i) :=
    funext (complexExpSum_def v)
  rw [hfun, complexExpSumDeriv_def]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  simpa using hasDerivAt_zpow (v i) t (Or.inl ht)

/-- First component of the Forsberg–Passare–Tsikh order map $\mathrm{ord}(u, s)$ for the defining
Laurent polynomial $\mathcal{F}_v(t, y) = y - F_v(t)$ of $X_v$:
$$\frac{1}{(2\pi i)^2} \oint_{|t|=e^u} \oint_{|y|=e^s} \frac{t \partial_t(y - F_v(t))}{y - F_v(t)}
\frac{dy\,dt}{t y} = \frac{1}{(2\pi i)^2} \oint_{|t|=e^u} \oint_{|y|=e^s}
\frac{t F_v'(t)}{F_v(t) - y} \frac{dy\,dt}{t y}.$$ -/
noncomputable def orderMapComp1 (v : Fin n → ℤ) (u s : ℝ) : ℂ :=
  ((2 * ↑Real.pi * I) ^ 2)⁻¹ *
    ∮ t in C(0, Real.exp u),
      ∮ y in C(0, Real.exp s),
        (t * complexExpSumDeriv v t / (complexExpSum v t - y)) * (t * y)⁻¹

/-- Second component of the order map $\mathrm{ord}(u, s)$ for $\mathcal{F}_v(t, y) = y - F_v(t)$:
$$\frac{1}{(2\pi i)^2} \oint_{|t|=e^u} \oint_{|y|=e^s} \frac{y \partial_y(y - F_v(t))}{y - F_v(t)}
\frac{dy\,dt}{t y} = \frac{1}{(2\pi i)^2} \oint_{|t|=e^u} \oint_{|y|=e^s}
\frac{y}{y - F_v(t)} \frac{dy\,dt}{t y}.$$ -/
noncomputable def orderMapComp2 (v : Fin n → ℤ) (u s : ℝ) : ℂ :=
  ((2 * ↑Real.pi * I) ^ 2)⁻¹ *
    ∮ t in C(0, Real.exp u),
      ∮ y in C(0, Real.exp s),
        (y / (y - complexExpSum v t)) * (t * y)⁻¹

/-- Definitional expansion of `orderMapComp1`. -/
lemma orderMapComp1_def (v : Fin n → ℤ) (u s : ℝ) :
    orderMapComp1 v u s =
      ((2 * ↑Real.pi * I) ^ 2)⁻¹ *
        ∮ t in C(0, Real.exp u),
          ∮ y in C(0, Real.exp s),
            (t * complexExpSumDeriv v t / (complexExpSum v t - y)) * (t * y)⁻¹ := rfl

/-- Definitional expansion of `orderMapComp2`. -/
lemma orderMapComp2_def (v : Fin n → ℤ) (u s : ℝ) :
    orderMapComp2 v u s =
      ((2 * ↑Real.pi * I) ^ 2)⁻¹ *
        ∮ t in C(0, Real.exp u),
          ∮ y in C(0, Real.exp s),
            (y / (y - complexExpSum v t)) * (t * y)⁻¹ := rfl

private lemma norm_complexExpSum_ge_dominant [NeZero n] (v : Fin n → ℤ) (z : ℂ) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    (maxMult vr : ℝ) * ‖z‖ ^ (Finset.univ.sup' Finset.univ_nonempty v) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr), ‖z‖ ^ (v i) ≤
      ‖complexExpSum v z‖ := by
  intro vr
  set M : ℤ := Finset.univ.sup' Finset.univ_nonempty v
  rw [complexExpSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ vr i < vecMax vr)]
  have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬ vr i < vecMax vr) =
      Finset.univ.filter (fun i : Fin n ↦ vr i = vecMax vr) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ le_antisymm (le_vecMax vr i) (not_lt.mp h), fun h ↦ by simp [h]⟩
  rw [hnot]
  have hdom : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i = vecMax vr), z ^ (v i) =
      (maxMult vr : ℂ) * z ^ M := by
    have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i = vecMax vr), z ^ (v i) = z ^ M := by
      intro i hi
      have hvi : (v i : ℝ) = (M : ℝ) := by
        have := (Finset.mem_filter.mp hi).2
        simpa [vr, vecMax_intCast v] using this
      have hviM : v i = M := by exact_mod_cast hvi
      rw [hviM]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, maxMult_def, mult_def]
  rw [hdom]
  set A : ℂ := (maxMult vr : ℂ) * z ^ M
  set B : ℂ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr), z ^ (v i)
  have htri : ‖A‖ ≤ ‖B + A‖ + ‖B‖ := by
    calc ‖A‖ = ‖(B + A) - B‖ := by ring_nf
      _ ≤ ‖B + A‖ + ‖B‖ := norm_sub_le _ _
  have hA : ‖A‖ = (maxMult vr : ℝ) * ‖z‖ ^ M := by
    simp [A, norm_zpow]
  have hB : ‖B‖ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr), ‖z‖ ^ (v i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_zpow]
  linarith

private lemma lower_bound_on_sphere [NeZero n] (v : Fin n → ℤ) (u s : ℝ)
    (hs :
      let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
      Real.exp s <
        (maxMult vr : ℝ) * Real.exp (vecMax vr * u) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr), Real.exp (vr i * u)) :
    ∀ t ∈ sphere (0 : ℂ) (Real.exp u), Real.exp s < ‖complexExpSum v t‖ := by
  intro t ht
  simp only [mem_sphere_zero_iff_norm] at ht
  have hge := norm_complexExpSum_ge_dominant v t
  rw [ht] at hge
  dsimp only at hge hs
  rw [vecMax_intCast v] at hge hs
  have hzpow : ∀ k : ℤ, (Real.exp u) ^ k = Real.exp ((k : ℝ) * u) := by
    intro k
    rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
  simp_rw [hzpow] at hge
  linarith

private lemma shiftedPoly_roots_in_ball [NeZero n] (v : Fin n → ℤ) (u s : ℝ)
    (hs :
      let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
      Real.exp s <
        (maxMult vr : ℝ) * Real.exp (vecMax vr * u) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr), Real.exp (vr i * u)) :
    ∀ r ∈ (shiftedPoly v).roots, r ∈ ball (0 : ℂ) (Real.exp u) := by
  intro r hr
  rw [mem_ball_zero_iff]
  by_cases hlt : ‖r‖ < Real.exp u
  · exact hlt
  · have hnot : Real.exp u ≤ ‖r‖ := not_lt.mp hlt
    have hR_pos : 0 < Real.exp u := Real.exp_pos u
    have hr_pos : 0 < ‖r‖ := hR_pos.trans_le hnot
    have hr0 : r ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
    have hroot : (shiftedPoly v).eval r = 0 :=
      (Polynomial.mem_roots (shiftedPoly_ne_zero v)).mp hr
    have hF0 : complexExpSum v r = 0 := by
      rw [complexExpSum_eq_zpow_mul_shiftedPoly_eval v hr0, hroot, mul_zero]
    have hge := norm_complexExpSum_ge_dominant v r
    rw [hF0, norm_zero] at hge
    dsimp only at hge hs
    rw [vecMax_intCast v] at hge hs
    set M : ℤ := Finset.univ.sup' Finset.univ_nonempty v
    set vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    have hfactor :
        (maxMult vr : ℝ) * ‖r‖ ^ M -
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)), ‖r‖ ^ (v i) =
          ‖r‖ ^ M * ((maxMult vr : ℝ) -
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)), ‖r‖ ^ (v i - M)) := by
      rw [mul_sub, Finset.mul_sum, mul_comm (‖r‖ ^ M) (maxMult vr : ℝ)]
      refine congrArg (fun x : ℝ ↦ (maxMult vr : ℝ) * ‖r‖ ^ M - x)
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← zpow_add₀ hr_pos.ne' M (v i - M), add_sub_cancel]
    rw [hfactor] at hge
    have hrM_pos : 0 < ‖r‖ ^ M := zpow_pos hr_pos M
    have hinner_le : (maxMult vr : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)), ‖r‖ ^ (v i - M) ≤ 0 :=
      nonpos_of_mul_nonpos_right hge hrM_pos
    have hsum_le :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)), ‖r‖ ^ (v i - M) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)), (Real.exp u) ^ (v i - M) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hlt : (v i : ℝ) < (M : ℝ) := (Finset.mem_filter.mp hi).2
      have hviM : v i < M := by exact_mod_cast hlt
      rw [← Real.rpow_intCast ‖r‖, ← Real.rpow_intCast (Real.exp u)]
      refine Real.rpow_le_rpow_of_nonpos hR_pos hnot ?_
      exact_mod_cast (by omega : v i - M ≤ 0)
    have hR_inner : (maxMult vr : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)),
          (Real.exp u) ^ (v i - M) ≤ 0 := by linarith
    have hRM_pos : 0 < (Real.exp u) ^ M := zpow_pos hR_pos M
    have hR_prod : (Real.exp u) ^ M * ((maxMult vr : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)), (Real.exp u) ^ (v i - M)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hRM_pos.le hR_inner
    have hR_expand : (Real.exp u) ^ M * ((maxMult vr : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)), (Real.exp u) ^ (v i - M)) =
        (maxMult vr : ℝ) * Real.exp ((M : ℝ) * u) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < (M : ℝ)),
            Real.exp ((v i : ℝ) * u) := by
      rw [mul_sub, Finset.mul_sum]
      have hzpow : ∀ k : ℤ, (Real.exp u) ^ k = Real.exp ((k : ℝ) * u) := by
        intro k
        rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
      congr 1
      · rw [hzpow M, mul_comm]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← zpow_add₀ hR_pos.ne' M (v i - M), add_sub_cancel, hzpow (v i)]
    linarith [Real.exp_pos s]

private lemma shiftedPoly_natDegree [NeZero n] (v : Fin n → ℤ) :
    (shiftedPoly v).natDegree =
      (Finset.univ.sup' Finset.univ_nonempty v -
        Finset.univ.inf' Finset.univ_nonempty v).toNat := by
  set M : ℤ := Finset.univ.sup' Finset.univ_nonempty v
  set m : ℤ := Finset.univ.inf' Finset.univ_nonempty v
  set d : ℕ := (M - m).toNat
  have hmM : m ≤ M :=
    (Finset.inf'_le v (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)).trans
      (Finset.le_sup' v (Finset.mem_univ _))
  have hd_cast : (d : ℤ) = M - m := Int.toNat_of_nonneg (by omega)
  apply le_antisymm
  · rw [shiftedPoly_def]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    rw [Polynomial.natDegree_X_pow]
    have hviM : v i ≤ M := Finset.le_sup' v (Finset.mem_univ i)
    omega
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    have hcoeff_sum : ∀ (s : Finset (Fin n)) (f : Fin n → Polynomial ℂ) (k : ℕ),
        (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
      intro s f k
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [ha]
    rw [shiftedPoly_def, hcoeff_sum]
    have hcond : ∀ i : Fin n,
        (Polynomial.X ^ (v i - m).toNat : Polynomial ℂ).coeff d =
          if v i = M then 1 else 0 := by
      intro i
      rw [Polynomial.coeff_X_pow]
      have hm_le : m ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
      by_cases hvi : v i = M
      · simp only [hvi, d, ↓reduceIte]
      · simp only [hvi, ↓reduceIte, ite_eq_right_iff]
        intro heq
        omega
    rw [Finset.sum_congr rfl fun i _ ↦ hcond i, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_ne_zero, Finset.card_ne_zero]
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty v
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩

private lemma poly_deriv_div_eq_sum_roots {P : Polynomial ℂ} (hP : P ≠ 0)
    (hsplits : P.Splits) {t : ℂ} (ht : P.eval t ≠ 0) :
    P.derivative.eval t / P.eval t = (P.roots.map fun r ↦ (t - r)⁻¹).sum := by
  have hprod : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    Polynomial.Splits.eq_prod_roots hsplits
  have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hroots : ∀ r ∈ P.roots, t - r ≠ 0 := by
    intro r hr heq
    have htr : t = r := sub_eq_zero.mp heq
    apply ht
    rw [htr]
    exact (Polynomial.mem_roots hP).mp hr
  suffices hgen : ∀ (s : Multiset ℂ), (∀ r ∈ s, t - r ≠ 0) →
      let Q : Polynomial ℂ := Polynomial.C P.leadingCoeff *
        (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod
      Q.eval t ≠ 0 ∧ Q.derivative.eval t / Q.eval t = (s.map fun r ↦ (t - r)⁻¹).sum by
    have h := hgen P.roots hroots
    dsimp only at h
    rw [← hprod] at h
    exact h.2
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    dsimp only
    simp [hc]
  | @cons a s ih =>
    intro hs
    obtain ⟨hQ0, hQdiv⟩ := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    have ha : t - a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    dsimp only
    set Q : Polynomial ℂ := Polynomial.C P.leadingCoeff *
      (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod
    have hstep : Polynomial.C P.leadingCoeff *
        ((a ::ₘ s).map fun r ↦ Polynomial.X - Polynomial.C r).prod =
        (Polynomial.X - Polynomial.C a) * Q := by
      simp only [Q, Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hstep, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Multiset.map_cons, Multiset.sum_cons]
    refine ⟨mul_ne_zero ha hQ0, ?_⟩
    rw [← hQdiv]
    field_simp [ha, hQ0]

private lemma complexExpSumDeriv_div_eq [NeZero n] (v : Fin n → ℤ) {t : ℂ} (ht₀ : t ≠ 0)
    (hFt₀ : complexExpSum v t ≠ 0) :
    complexExpSumDeriv v t / complexExpSum v t =
      ((Finset.univ.inf' Finset.univ_nonempty v : ℤ) : ℂ) / t +
        ((shiftedPoly v).roots.map fun r ↦ (t - r)⁻¹).sum := by
  set m : ℤ := Finset.univ.inf' Finset.univ_nonempty v
  set P : Polynomial ℂ := shiftedPoly v
  have hP0 : P ≠ 0 := shiftedPoly_ne_zero v
  have hPt₀ : P.eval t ≠ 0 := by
    intro h0
    apply hFt₀
    rw [complexExpSum_eq_zpow_mul_shiftedPoly_eval v ht₀, h0, mul_zero]
  have hderiv_eq : complexExpSumDeriv v t =
      (m : ℂ) * t ^ (m - 1) * P.eval t + t ^ m * P.derivative.eval t := by
    have hd1 := hasDerivAt_complexExpSum v ht₀
    have hd2 : HasDerivAt (fun z : ℂ ↦ z ^ m * P.eval z)
        ((m : ℂ) * t ^ (m - 1) * P.eval t + t ^ m * P.derivative.eval t) t :=
      (hasDerivAt_zpow m t (Or.inl ht₀)).mul (P.hasDerivAt t)
    have hfun : EqOn (complexExpSum v) (fun z : ℂ ↦ z ^ m * P.eval z) {z : ℂ | z ≠ 0} :=
      fun z hz ↦ complexExpSum_eq_zpow_mul_shiftedPoly_eval v hz
    exact hd1.unique (hd2.congr_of_eventuallyEq (hfun.eventuallyEq_of_mem (isOpen_ne.mem_nhds ht₀)))
  rw [hderiv_eq, complexExpSum_eq_zpow_mul_shiftedPoly_eval v ht₀]
  have hpoly_div : (shiftedPoly v).derivative.eval t / (shiftedPoly v).eval t =
      ((shiftedPoly v).roots.map fun r ↦ (t - r)⁻¹).sum :=
    poly_deriv_div_eq_sum_roots hP0 (IsAlgClosed.splits P) hPt₀
  rw [← hpoly_div]
  have hzm : t ^ m ≠ 0 := zpow_ne_zero m ht₀
  have hzsub : t ^ (m - 1) = t ^ m / t := by
    rw [zpow_sub₀ ht₀, zpow_one]
  rw [hzsub]
  dsimp only [P, m]
  field_simp [ht₀, hPt₀, hzm]
  rw [add_div, mul_div_cancel_right₀ _ hPt₀]

/-- **Order map second component degeneration**: for $(u, s)$ in the bottom-right region where
$e^s < \mu_M e^{M u} - \sum_{v_i < M} e^{v_i u}$ (so $|y| = e^s < |F_v(t)|$ on $|t| = e^u$), the
inner $y$-contour integral has no poles inside $|y| \le e^s$, so `orderMapComp2 v u s = 0`. -/
theorem orderMapComp2_eq_zero [NeZero n] (v : Fin n → ℤ) (u s : ℝ)
    (hs :
      let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
      Real.exp s <
        (maxMult vr : ℝ) * Real.exp (vecMax vr * u) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr), Real.exp (vr i * u)) :
    orderMapComp2 v u s = 0 := by
  rw [orderMapComp2_def]
  have hinner : ∀ t ∈ sphere (0 : ℂ) (Real.exp u),
      (∮ y in C(0, Real.exp s), (y / (y - complexExpSum v t)) * (t * y)⁻¹) = 0 := by
    intro t ht
    have ht₀ : t ≠ 0 := by
      simp only [mem_sphere_zero_iff_norm] at ht
      exact norm_ne_zero_iff.mp (ht ▸ (Real.exp_pos u).ne')
    have hFt : Real.exp s < ‖complexExpSum v t‖ := lower_bound_on_sphere v u s hs t ht
    have hcongr : EqOn (fun y : ℂ ↦ (y / (y - complexExpSum v t)) * (t * y)⁻¹)
        (fun y : ℂ ↦ t⁻¹ * (y - complexExpSum v t)⁻¹) (sphere (0 : ℂ) (Real.exp s)) := by
      intro y hy
      simp only [mem_sphere_zero_iff_norm] at hy
      have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ (Real.exp_pos s).ne')
      field_simp [ht₀, hy₀]
    rw [circleIntegral.integral_congr (Real.exp_pos s).le hcongr,
      circleIntegral.integral_const_mul]
    have hsub_diff : DifferentiableOn ℂ (fun y : ℂ ↦ y - complexExpSum v t)
        (closedBall (0 : ℂ) (Real.exp s)) :=
      differentiableOn_id.sub (differentiableOn_const _)
    have hdiff : DifferentiableOn ℂ (fun y : ℂ ↦ (y - complexExpSum v t)⁻¹)
        (closedBall (0 : ℂ) (Real.exp s)) := by
      intro y hy
      have hy_mem : y ∈ closedBall (0 : ℂ) (Real.exp s) := hy
      simp only [mem_closedBall, dist_zero_right] at hy
      have hne : y - complexExpSum v t ≠ 0 := by
        intro h0
        have heq : y = complexExpSum v t := sub_eq_zero.mp h0
        linarith [heq ▸ hy]
      exact (hsub_diff y hy_mem).inv hne
    rw [(hdiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
      (Real.exp_pos s).le, mul_zero]
  rw [circleIntegral.integral_congr (Real.exp_pos u).le hinner]
  simp [circleIntegral]

private lemma multiset_sum_sub_inv_circleIntegral {R : ℝ} (hR : 0 < R) (s : Multiset ℂ)
    (hs : ∀ r ∈ s, r ∈ ball (0 : ℂ) R) :
    CircleIntegrable (fun t : ℂ ↦ (s.map fun r ↦ (t - r)⁻¹).sum) 0 R ∧
      (∮ t in C(0, R), (s.map fun r ↦ (t - r)⁻¹).sum) = (2 * ↑Real.pi * I) * (s.card : ℂ) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [circleIntegral]
  | @cons r s ih =>
    obtain ⟨hci_s, hint_s⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hr : r ∈ ball (0 : ℂ) R := hs r (Multiset.mem_cons_self r s)
    have hci_r : CircleIntegrable (fun t : ℂ ↦ (t - r)⁻¹) 0 R := by
      refine ContinuousOn.circleIntegrable hR.le fun t ht ↦ ?_
      have hne : t - r ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem ht (ne_of_lt hr))
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt
    have hint_r : (∮ t in C(0, R), (t - r)⁻¹) = 2 * ↑Real.pi * I := by
      have hc := (differentiableOn_const (1 : ℂ)).circleIntegral_sub_inv_smul hr
      simpa only [smul_eq_mul, mul_one] using hc
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
    refine ⟨hci_r.add hci_s, ?_⟩
    rw [circleIntegral.integral_add hci_r hci_s, hint_r, hint_s]
    ring

/-- **Order map first component degeneration**: for $(u, s)$ in the bottom-right region where
$e^s < \mu_M e^{M u} - \sum_{v_i < M} e^{v_i u}$, the inner $y$-integral evaluates the residue at
$y = 0$, reducing `orderMapComp1 v u s` to the Cauchy integral $\frac{1}{2\pi i}\oint_{|t|=e^u}
\frac{F_v'(t)}{F_v(t)}\,dt = M$. -/
theorem orderMapComp1_eq_vecMax [NeZero n] (v : Fin n → ℤ) (u s : ℝ)
    (hs :
      let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
      Real.exp s <
        (maxMult vr : ℝ) * Real.exp (vecMax vr * u) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ vr i < vecMax vr), Real.exp (vr i * u)) :
    orderMapComp1 v u s = (vecMax (fun i ↦ (v i : ℝ)) : ℂ) := by
  rw [orderMapComp1_def]
  have hpi : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hci_c_inv : ∀ (c : ℂ) {R : ℝ}, 0 < R → CircleIntegrable (fun z : ℂ ↦ c * z⁻¹) 0 R :=
    fun c {R} hR ↦ by
      refine ContinuousOn.circleIntegrable hR.le fun z hz ↦ ?_
      simp only [mem_sphere_zero_iff_norm] at hz
      exact (continuousAt_const.mul (continuousAt_inv₀
        (norm_ne_zero_iff.mp (hz ▸ hR.ne')))).continuousWithinAt
  have h0_int : ∀ R : ℝ, 0 < R → (∮ z in C(0, R), z⁻¹) = 2 * ↑Real.pi * I := fun R hR ↦ by
    simpa only [smul_eq_mul, mul_one, sub_zero] using
      (differentiableOn_const (1 : ℂ)).circleIntegral_sub_inv_smul (mem_ball_self (x := (0 : ℂ)) hR)
  have hinner : ∀ t ∈ sphere (0 : ℂ) (Real.exp u),
      (∮ y in C(0, Real.exp s),
        (t * complexExpSumDeriv v t / (complexExpSum v t - y)) * (t * y)⁻¹) =
      (2 * ↑Real.pi * I) * (complexExpSumDeriv v t / complexExpSum v t) := by
    intro t ht
    have hFt : Real.exp s < ‖complexExpSum v t‖ := lower_bound_on_sphere v u s hs t ht
    simp only [mem_sphere_zero_iff_norm] at ht
    have ht₀ : t ≠ 0 := norm_ne_zero_iff.mp (ht ▸ (Real.exp_pos u).ne')
    have hFt₀ : complexExpSum v t ≠ 0 :=
      norm_ne_zero_iff.mp ((Real.exp_pos s).trans hFt).ne'
    have hne_cb : ∀ y ∈ closedBall (0 : ℂ) (Real.exp s), complexExpSum v t - y ≠ 0 := by
      intro y hy h0
      simp only [mem_closedBall, dist_zero_right] at hy
      have heq : y = complexExpSum v t := (sub_eq_zero.mp h0).symm
      linarith [heq ▸ hy]
    have hcongr : EqOn
        (fun y : ℂ ↦ (t * complexExpSumDeriv v t / (complexExpSum v t - y)) * (t * y)⁻¹)
        (fun y : ℂ ↦ (complexExpSumDeriv v t / complexExpSum v t) *
          (y⁻¹ + (complexExpSum v t - y)⁻¹))
        (sphere (0 : ℂ) (Real.exp s)) := by
      intro y hy
      have hsub := hne_cb y (sphere_subset_closedBall hy)
      simp only [mem_sphere_zero_iff_norm] at hy
      have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ (Real.exp_pos s).ne')
      field_simp [ht₀, hy₀, hFt₀, hsub]
      ring
    rw [circleIntegral.integral_congr (Real.exp_pos s).le hcongr,
      circleIntegral.integral_const_mul]
    have hdiff2 : DifferentiableOn ℂ (fun y : ℂ ↦ (complexExpSum v t - y)⁻¹)
        (closedBall (0 : ℂ) (Real.exp s)) := fun y hy ↦
      (((differentiableAt_const _).sub differentiableAt_id).inv
        (hne_cb y hy)).differentiableWithinAt
    have hci1 : CircleIntegrable (fun y : ℂ ↦ y⁻¹) 0 (Real.exp s) := by
      simpa only [one_mul] using hci_c_inv 1 (Real.exp_pos s)
    have hci2 : CircleIntegrable (fun y : ℂ ↦ (complexExpSum v t - y)⁻¹) 0 (Real.exp s) :=
      (hdiff2.continuousOn.mono sphere_subset_closedBall).circleIntegrable (Real.exp_pos s).le
    rw [circleIntegral.integral_add hci1 hci2,
      (hdiff2.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
        (Real.exp_pos s).le, add_zero, h0_int _ (Real.exp_pos s), mul_comm]
  rw [circleIntegral.integral_congr (Real.exp_pos u).le hinner,
    circleIntegral.integral_const_mul]
  have houter_congr : EqOn (fun t : ℂ ↦ complexExpSumDeriv v t / complexExpSum v t)
      (fun t : ℂ ↦
        ((Finset.univ.inf' Finset.univ_nonempty v : ℤ) : ℂ) * t⁻¹ +
          ((shiftedPoly v).roots.map fun r ↦ (t - r)⁻¹).sum)
      (sphere (0 : ℂ) (Real.exp u)) := by
    intro t ht
    have hFt : Real.exp s < ‖complexExpSum v t‖ := lower_bound_on_sphere v u s hs t ht
    simp only [mem_sphere_zero_iff_norm] at ht
    have ht₀ : t ≠ 0 := norm_ne_zero_iff.mp (ht ▸ (Real.exp_pos u).ne')
    have hFt₀ : complexExpSum v t ≠ 0 :=
      norm_ne_zero_iff.mp ((Real.exp_pos s).trans hFt).ne'
    dsimp only
    rw [complexExpSumDeriv_div_eq v ht₀ hFt₀, div_eq_mul_inv]
  rw [circleIntegral.integral_congr (Real.exp_pos u).le houter_congr]
  obtain ⟨hci_roots, hint_roots⟩ := multiset_sum_sub_inv_circleIntegral (Real.exp_pos u)
    (shiftedPoly v).roots (shiftedPoly_roots_in_ball v u s hs)
  rw [circleIntegral.integral_add (hci_c_inv _ (Real.exp_pos u)) hci_roots,
    circleIntegral.integral_const_mul, hint_roots, h0_int _ (Real.exp_pos u)]
  set M : ℤ := Finset.univ.sup' Finset.univ_nonempty v
  set m : ℤ := Finset.univ.inf' Finset.univ_nonempty v
  have hmM : m ≤ M :=
    (Finset.inf'_le v (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)).trans
      (Finset.le_sup' v (Finset.mem_univ _))
  have hcard : (shiftedPoly v).roots.card = (M - m).toNat := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (shiftedPoly v)),
      shiftedPoly_natDegree v]
  have hcard_cast : ((shiftedPoly v).roots.card : ℂ) = (M : ℂ) - (m : ℂ) := by
    rw [hcard]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcard_cast, vecMax_intCast v]
  push_cast
  field_simp [hpi]
  ring
end OrderMap
end Papers.arxiv_2306_11506
