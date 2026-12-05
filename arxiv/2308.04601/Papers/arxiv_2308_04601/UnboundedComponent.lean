module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04601.ArgumentPrinciple
public import Papers.arxiv_2308_04601.Defs
public import Papers.arxiv_2308_04601.EtaAndJensen
public import Papers.arxiv_2308_04601.PowerSeries
public import Papers.arxiv_2308_04601.RonkinConvexity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Unbounded Component: Theorems 1.2 & 7.1, and Equation (13)

This module formalizes the unbounded-component theory from Sections 3 and 7, building on
`RonkinConvexity`:
- The local affine / partial-derivative formula for `ronkinFunction` in terms of `laurentOrder`.
- Vanishing of `laurentOrder` on the unbounded component $U_{\mathfrak{a}}$, Theorem 7.1,
  Theorem 1.2, and the period-integral identity
  eq. (13).

All proofs use standard Lean axioms only.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - §3 (L409–431) & §7 (L961–970): `hasDerivAt_ronkinFunction_coord`,
    `laurentOrder_eq_zero_of_mem_unboundedComponent`, `theorem_nvarthm`, `theorem_mainthm`.
  - §3.2 eq. (13) (`\label{firsteq}`, L478–480): `periodIntegral_eq_standard_on_unbounded`,
    `periodIntegral_eq_on_unbounded`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus Complex
open scoped ComplexConjugate

/-- A convex function on $\mathbb{R}^{m+1}$ whose coordinate partial derivatives all vanish at
$u_0$ attains its global minimum at $u_0$. -/
private lemma le_of_convexOn_hasDerivAt_update_zero {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {u₀ : Fin (m + 1) → ℝ}
    (hderiv : ∀ j : Fin (m + 1), HasDerivAt (fun s : ℝ ↦ f (Function.update u₀ j s)) 0 (u₀ j))
    (x : Fin (m + 1) → ℝ) : f u₀ ≤ f x := by
  let n : ℝ := (m + 1 : ℕ)
  have hn_pos : 0 < n := by positivity
  let c : Fin (m + 1) → ℝ := fun j ↦ n * (u₀ j - x j)
  have hbound : ∀ t : ℝ, 0 < t →
      f u₀ - f x ≤
        ∑ j : Fin (m + 1),
          (1 / n) * (t⁻¹ * (f (Function.update u₀ j (u₀ j + t * c j)) - f u₀)) := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hu₀_comb : u₀ = (1 / (1 + t)) • (u₀ + t • (u₀ - x)) + (t / (1 + t)) • x := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [h1t.ne']
      ring
    have hconv1 := hf.2 (Set.mem_univ (u₀ + t • (u₀ - x))) (Set.mem_univ x)
      (by positivity : 0 ≤ 1 / (1 + t)) (by positivity : 0 ≤ t / (1 + t))
      (by field_simp [h1t.ne'])
    rw [← hu₀_comb] at hconv1
    simp only [smul_eq_mul] at hconv1
    have hdiff : f u₀ - f x ≤ t⁻¹ * (f (u₀ + t • (u₀ - x)) - f u₀) := by
      have hmul : (1 + t) * f u₀ ≤ f (u₀ + t • (u₀ - x)) + t * f x := by
        have h := mul_le_mul_of_nonneg_left hconv1 h1t.le
        have hl : (1 + t) * ((1 / (1 + t)) * f (u₀ + t • (u₀ - x)) + (t / (1 + t)) * f x) =
            f (u₀ + t • (u₀ - x)) + t * f x := by
          field_simp [h1t.ne']
        linarith
      have h2 : t * (f u₀ - f x) ≤ f (u₀ + t • (u₀ - x)) - f u₀ := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
      rwa [inv_mul_cancel_left₀ ht.ne'] at h3
    have hsum_vec : u₀ + t • (u₀ - x) =
        ∑ j : Fin (m + 1), (1 / n) • Function.update u₀ j (u₀ j + t * c j) := by
      classical
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      have hsplit : (∑ j : Fin (m + 1), (1 / n) * Function.update u₀ j (u₀ j + t * c j) i) =
          ∑ j : Fin (m + 1), ((1 / n) * u₀ i + if j = i then (1 / n) * (t * c i) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [Function.update_self]; ring
        · simp [Function.update_of_ne (Ne.symm hji), hji]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
      dsimp only [c, n]
      field_simp [hn_pos.ne']
    have hsum_w : (∑ _j : Fin (m + 1), (1 / n)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [n]
      field_simp [hn_pos.ne']
    have hconv2 := hf.map_sum_le (t := Finset.univ) (w := fun _ ↦ 1 / n)
      (p := fun j ↦ Function.update u₀ j (u₀ j + t * c j))
      (fun _ _ ↦ by positivity) hsum_w (fun _ _ ↦ Set.mem_univ _)
    rw [← hsum_vec] at hconv2
    simp only [smul_eq_mul] at hconv2
    have hfu₀ : f u₀ = ∑ _j : Fin (m + 1), (1 / n) * f u₀ := by
      rw [← Finset.sum_mul, hsum_w, one_mul]
    calc f u₀ - f x
        ≤ t⁻¹ * (f (u₀ + t • (u₀ - x)) - f u₀) := hdiff
      _ ≤ t⁻¹ * ((∑ j : Fin (m + 1), (1 / n) * f (Function.update u₀ j (u₀ j + t * c j))) -
            (∑ _j : Fin (m + 1), (1 / n) * f u₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
          linarith
      _ = ∑ j : Fin (m + 1),
            (1 / n) * (t⁻¹ * (f (Function.update u₀ j (u₀ j + t * c j)) - f u₀)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ ∑ j : Fin (m + 1),
        (1 / n) * (t⁻¹ * (f (Function.update u₀ j (u₀ j + t * c j)) - f u₀)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hzero : (0 : ℝ) = ∑ _j : Fin (m + 1), (1 / n) * 0 := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    refine Filter.Tendsto.const_mul (1 / n) ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ u₀ j + s * c j) (c j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c j)).const_add (u₀ j)
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (Function.update u₀ j (u₀ j + s * c j))) 0 0 := by
      have hderiv' :
          HasDerivAt (fun s : ℝ ↦ f (Function.update u₀ j s)) 0 (u₀ j + 0 * c j) := by
        simpa [zero_mul, add_zero] using hderiv j
      have h := hderiv'.comp (0 : ℝ) hlin
      simpa [Function.comp_def] using h
    have hslope := hcomp.tendsto_slope_zero_right
    simpa [smul_eq_mul, zero_add, zero_mul, add_zero, Function.update_eq_self] using hslope
  have hle : f u₀ - f x ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_nhdsWithin_of_forall fun t ht ↦ hbound t ht)
  linarith

/-! ### Partial Derivatives of the Ronkin Function and Theorems 7.1 & 1.2 -/

private lemma multiset_map_sub_sum (s : Multiset ℂ) (f g : ℂ → ℝ) :
    (s.map f).sum - (s.map g).sum = (s.map fun r ↦ f r - g r).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith

private lemma multiset_sum_ite_const (s : Multiset ℂ) (p : ℂ → Prop) [DecidablePred p] (c : ℝ) :
    (s.map fun r ↦ if p r then c else 0).sum = ((s.filter p).card : ℝ) * c := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    by_cases ha : p a
    · simp only [ha, ↓reduceIte, Multiset.filter_cons_of_pos s ha, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, ih]
      ring
    · simp only [ha, ↓reduceIte, Multiset.filter_cons_of_neg s ha, ih, zero_add]

/-- Local affine formula and partial derivative of the Ronkin function: for
$k \notin \mathcal{K}_{\mathfrak{a}}$ and any coordinate $j$, the partial derivative of
$u \mapsto N_{P_k}(u)$ in direction $e_j$ at $u = (\log a_1, \dots, \log a_n)$ equals the
Laurent order $\nu_{\mathfrak{a}, k}^j$. -/
theorem hasDerivAt_ronkinFunction_coord {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {k : ℂ} (hk : k ∉ torusImage a P) :
    HasDerivAt
      (fun t : ℝ ↦
        ronkinFunction (familyPoly P k) (Function.update (fun i ↦ Real.log (a i)) j t))
      (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) (Real.log (a j)) := by
  classical
  let u₀ : Fin (m + 1) → ℝ := fun i ↦ Real.log (a i)
  let t₀ : ℝ := Real.log (a j)
  let Q : LaurentPoly (m + 1) := familyPoly P k
  let rad : ℝ → Fin (m + 1) → ℝ := fun t i ↦ Real.exp (Function.update u₀ j t i)
  have hrad_pos : ∀ t i, 0 < rad t i := fun t i ↦ Real.exp_pos _
  have hrad_t₀ : rad t₀ = a := by
    ext i
    dsimp only [rad, u₀, t₀]
    rw [Function.update_eq_self, Real.exp_log (ha i)]
  have hrad_eq : ∀ t i, rad t i = if i = j then Real.exp t else a i := by
    intro t i
    dsimp only [rad, u₀]
    by_cases hi : i = j
    · subst hi; simp
    · simp [Real.exp_log (ha i), hi]
  let F : ℝ × UnitAddTorus (Fin (m + 1)) → ℂ := fun p ↦
    evalLaurent Q (torusParam (rad p.1) p.2)
  have hF_cont : Continuous F := by
    have hsum : ∀ (S : Finset (Fin (m + 1) → ℤ)),
        Continuous (fun p : ℝ × UnitAddTorus (Fin (m + 1)) ↦
          ∑ α ∈ S, Q.coeff α * ∏ i : Fin (m + 1), (torusParam (rad p.1) p.2 i) ^ (α i)) := by
      intro S
      refine continuous_finsetSum _ fun α _ ↦ continuous_const.mul ?_
      refine continuous_finsetProd _ fun i _ ↦ ?_
      have hcoord : Continuous (fun p : ℝ × UnitAddTorus (Fin (m + 1)) ↦
          torusParam (rad p.1) p.2 i) := by
        simp_rw [torusParam_apply, hrad_eq]
        by_cases hi : i = j
        · simp only [hi, ↓reduceIte]
          exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
            ((fourier 1).continuous.comp ((continuous_apply j).comp continuous_snd))
        · simp only [hi, ↓reduceIte]
          exact continuous_const.mul
            ((fourier 1).continuous.comp ((continuous_apply i).comp continuous_snd))
      exact hcoord.zpow₀ (α i) (fun p ↦ Or.inl (torusParam_ne_zero (hrad_pos p.1) p.2 i))
    have heq : F = fun p : ℝ × UnitAddTorus (Fin (m + 1)) ↦
        ∑ α ∈ Q.coeff.support,
          Q.coeff α * ∏ i : Fin (m + 1), (torusParam (rad p.1) p.2 i) ^ (α i) := by
      ext p; simp [F, evalLaurent_def, Finsupp.sum]
    rw [heq]
    exact hsum Q.coeff.support
  have hS_open : IsOpen {t : ℝ | ∀ θ : UnitAddTorus (Fin (m + 1)), F (t, θ) ≠ 0} := by
    have hcl : IsClosed (Prod.fst '' {p : ℝ × UnitAddTorus (Fin (m + 1)) | F p = 0}) :=
      isClosedMap_fst_of_compactSpace _ (isClosed_eq hF_cont continuous_const)
    have hcompl : {t : ℝ | ∀ θ : UnitAddTorus (Fin (m + 1)), F (t, θ) ≠ 0} =
        (Prod.fst '' {p : ℝ × UnitAddTorus (Fin (m + 1)) | F p = 0})ᶜ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, Prod.exists, exists_and_right,
        exists_eq_right]
      push Not
      rfl
    rw [hcompl]
    exact hcl.isOpen_compl
  have ht₀_mem : t₀ ∈ {t : ℝ | ∀ θ : UnitAddTorus (Fin (m + 1)), F (t, θ) ≠ 0} := by
    intro θ h0
    dsimp only [F, Q] at h0
    rw [hrad_t₀, evalLaurent_familyPoly, sub_eq_zero] at h0
    exact hk ((mem_torusImage_iff a P k).mpr ⟨θ, h0.symm⟩)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hS_open t₀ ht₀_mem
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) j
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) j).symm
  have hpar_symm : ∀ (t : ℝ) (φ : UnitAddCircle) (θ' : UnitAddTorus (Fin m)),
      torusParam (rad t) (e.symm (φ, θ')) =
        j.insertNth ((Real.exp t : ℂ) * fourier 1 φ) (torusParam (omitRadius j a) θ') := by
    intro t φ θ'
    ext i
    by_cases hi : i = j
    · subst hi
      simp [e, torusParam_apply, hrad_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNth_apply_same]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [e, torusParam_apply, hrad_eq, omitRadius_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove, hi]
  have hronkin_eq : ∀ t ∈ Metric.ball t₀ δ,
      ronkinFunction Q (Function.update u₀ j t) =
        ∫ θ' : UnitAddTorus (Fin m),
          (circleAverage
            (fun z ↦ Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval z‖)
            0 (Real.exp t) - (poleOrderVar j Q : ℝ) * t) := by
    intro t ht
    rw [ronkinFunction_def, generalizedMahlerMeasure_def]
    have hcont : Continuous (fun θ : UnitAddTorus (Fin (m + 1)) ↦
        Real.log ‖evalLaurent Q (torusParam (rad t) θ)‖) := by
      refine Continuous.log
        (continuous_norm.comp (continuous_evalLaurent_torusParam (hrad_pos t) Q))
        fun θ ↦ norm_ne_zero_iff.mpr (hball ht θ)
    have hint : Integrable (fun θ : UnitAddTorus (Fin (m + 1)) ↦
        Real.log ‖evalLaurent Q (torusParam (rad t) θ)‖) volume :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_prod : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦
        Real.log ‖evalLaurent Q (torusParam (rad t) (e.symm p))‖) (volume.prod volume) :=
      hmp.integrable_comp_of_integrable hint
    rw [← hmp.integral_comp' (g := fun θ ↦ Real.log ‖evalLaurent Q (torusParam (rad t) θ)‖)]
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    congr 1; ext θ'
    have hinner : ∀ φ : UnitAddCircle,
        Real.log ‖evalLaurent Q (torusParam (rad t) (e.symm (φ, θ')))‖ =
          Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval
            ((Real.exp t : ℂ) * fourier 1 φ)‖ - (poleOrderVar j Q : ℝ) * t := by
      intro φ
      set z : ℂ := (Real.exp t : ℂ) * fourier 1 φ
      have hz_norm : ‖z‖ = Real.exp t := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le, fourier_apply]
        simp
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [hz_norm]; exact Real.exp_pos t)
      have hQ_ne : evalLaurent Q (torusParam (rad t) (e.symm (φ, θ'))) ≠ 0 :=
        hball ht (e.symm (φ, θ'))
      rw [hpar_symm t φ θ'] at hQ_ne ⊢
      rw [eval_slicePoly j (torusParam (omitRadius j a) θ') Q hz_ne, norm_mul, norm_pow, hz_norm,
        Real.log_mul (pow_ne_zero _ (Real.exp_pos t).ne') (norm_ne_zero_iff.mpr hQ_ne),
        Real.log_pow, Real.log_exp]
      ring
    simp_rw [hinner]
    have hcont_φ : Continuous (fun φ : UnitAddCircle ↦
        Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval
          ((Real.exp t : ℂ) * fourier 1 φ)‖) := by
      refine Continuous.log (continuous_norm.comp
        ((Polynomial.continuous _).comp (continuous_const.mul (fourier 1).continuous))) fun φ ↦ ?_
      set z : ℂ := (Real.exp t : ℂ) * fourier 1 φ
      have hz_ne : z ≠ 0 := by
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne') ?_
        rw [fourier_apply]; exact Circle.coe_ne_zero _
      rw [eval_slicePoly j _ _ hz_ne]
      refine norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hz_ne) ?_)
      rw [← hpar_symm t φ θ']
      exact hball ht (e.symm (φ, θ'))
    rw [integral_sub
      (hcont_φ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),
      integral_unitAddCircle_eq_circleAverage
        (fun z ↦ Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval z‖),
      integral_const, probReal_univ, one_smul]
  have hno_root : ∀ (θ' : UnitAddTorus (Fin m)) (r : ℂ),
      r ∈ (slicePoly j (torusParam (omitRadius j a) θ') Q).roots →
        ¬ (Real.exp (t₀ - δ) < ‖r‖ ∧ ‖r‖ < Real.exp (t₀ + δ)) := by
    intro θ' r hr ⟨hlo, hhi⟩
    have hr_pos : 0 < ‖r‖ := lt_trans (Real.exp_pos _) hlo
    have hr_ne : r ≠ 0 := norm_pos_iff.mp hr_pos
    let s : ℝ := Real.log ‖r‖
    have hs_ball : s ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : t₀ - δ < s := by
        dsimp only [s]; rw [Real.lt_log_iff_exp_lt hr_pos]; exact hlo
      have h2 : s < t₀ + δ := by
        dsimp only [s]; rw [Real.log_lt_iff_lt_exp hr_pos]; exact hhi
      exact ⟨by linarith, by linarith⟩
    have hunit : ‖r / (‖r‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    let w : Circle := ⟨r / (‖r‖ : ℂ), mem_sphere_zero_iff_norm.mpr hunit⟩
    let φ₀ : UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm w
    have hφ₀ : (fourier 1 φ₀ : ℂ) = r / (‖r‖ : ℂ) := by
      have h1 : AddCircle.toCircle φ₀ = w := by
        rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
        exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply w
      have h2 : (fourier 1 φ₀ : ℂ) = (AddCircle.toCircle φ₀ : ℂ) := by
        simp [fourier_apply, one_smul]
      rw [h2, h1]
    have hz_eq : (Real.exp s : ℂ) * fourier 1 φ₀ = r := by
      rw [hφ₀, Real.exp_log hr_pos]
      exact mul_div_cancel₀ r (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have heval0 : (slicePoly j (torusParam (omitRadius j a) θ') Q).eval r = 0 :=
      (Polynomial.mem_roots (by
        intro h0
        have hne0 := hball (Metric.mem_ball_self hδ_pos) (e.symm (0, θ'))
        dsimp only [F] at hne0
        rw [hpar_symm t₀ 0 θ'] at hne0
        have hz0 : (Real.exp t₀ : ℂ) * fourier 1 (0 : UnitAddCircle) ≠ 0 := by
          refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t₀).ne') ?_
          rw [fourier_apply]; exact Circle.coe_ne_zero _
        have h1 := eval_slicePoly j (torusParam (omitRadius j a) θ') Q hz0
        rw [h0, Polynomial.eval_zero] at h1
        exact hne0 ((mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hz0)))).mp hr
    rw [eval_slicePoly j _ _ hr_ne] at heval0
    have hQ0 := (mul_eq_zero.mp heval0).resolve_left (pow_ne_zero _ hr_ne)
    have hne := hball hs_ball (e.symm (φ₀, θ'))
    dsimp only [F] at hne
    rw [hpar_symm s φ₀ θ', hz_eq] at hne
    exact hne hQ0
  have haffine : ∀ t ∈ Metric.ball t₀ δ,
      ronkinFunction Q (Function.update u₀ j t) =
        ronkinFunction Q u₀ + (laurentOrder j a (realSlicePoint j a) Q : ℝ) * (t - t₀) := by
    intro t ht
    have ht_abs : |t - t₀| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at ht
    rw [hronkin_eq t ht]
    have h0_eq := hronkin_eq t₀ (Metric.mem_ball_self hδ_pos)
    rw [Function.update_eq_self] at h0_eq
    have hpt_diff : ∀ θ' : UnitAddTorus (Fin m),
        (circleAverage
            (fun z ↦ Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval z‖)
            0 (Real.exp t) - (poleOrderVar j Q : ℝ) * t) =
          (circleAverage
            (fun z ↦ Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval z‖)
            0 (Real.exp t₀) - (poleOrderVar j Q : ℝ) * t₀) +
          (laurentOrder j a (realSlicePoint j a) Q : ℝ) * (t - t₀) := by
      intro θ'
      set p := slicePoly j (torusParam (omitRadius j a) θ') Q
      rw [circleAverage_log_norm_eval_poly (Real.exp_pos t) p,
        circleAverage_log_norm_eval_poly (Real.exp_pos t₀) p]
      have hdiff_sum :
          (p.roots.map fun r ↦ Real.log (max ‖r‖ (Real.exp t))).sum -
            (p.roots.map fun r ↦ Real.log (max ‖r‖ (Real.exp t₀))).sum =
          (rootsInsideCount j a (torusParam (omitRadius j a) θ') Q : ℝ) * (t - t₀) := by
        rw [multiset_map_sub_sum]
        have hcongr : p.roots.map (fun r ↦ Real.log (max ‖r‖ (Real.exp t)) -
            Real.log (max ‖r‖ (Real.exp t₀))) =
            p.roots.map (fun r ↦ if ‖r‖ < a j then t - t₀ else 0) := by
          refine Multiset.map_congr rfl fun r hr ↦ ?_
          have hno := hno_root θ' r hr
          have hexp_t0 : Real.exp t₀ = a j := Real.exp_log (ha j)
          have hlo_lt_t : Real.exp (t₀ - δ) < Real.exp t :=
            Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp ht_abs).1])
          have ht_lt_hi : Real.exp t < Real.exp (t₀ + δ) :=
            Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp ht_abs).2])
          have hlo_lt_a : Real.exp (t₀ - δ) < a j := by
            rw [← hexp_t0]; exact Real.exp_lt_exp.mpr (by linarith)
          have ha_lt_hi : a j < Real.exp (t₀ + δ) := by
            rw [← hexp_t0]; exact Real.exp_lt_exp.mpr (by linarith)
          by_cases hlt : ‖r‖ < a j
          · have hr_le : ‖r‖ ≤ Real.exp (t₀ - δ) := by
              by_contra hgt; push Not at hgt
              exact hno ⟨hgt, lt_trans hlt ha_lt_hi⟩
            have hr_lt_t : ‖r‖ < Real.exp t := lt_of_le_of_lt hr_le hlo_lt_t
            simp only [hlt, ↓reduceIte]
            rw [max_eq_right hr_lt_t.le, max_eq_right (by rw [hexp_t0]; exact hlt.le),
              Real.log_exp, Real.log_exp]
          · have hr_ge : Real.exp (t₀ + δ) ≤ ‖r‖ := by
              by_contra hlt'; push Not at hlt'
              exact hno ⟨lt_of_lt_of_le hlo_lt_a (not_lt.mp hlt), hlt'⟩
            have ht_le_r : Real.exp t ≤ ‖r‖ := le_trans ht_lt_hi.le hr_ge
            have ha_le_r : Real.exp t₀ ≤ ‖r‖ := by rw [hexp_t0]; exact not_lt.mp hlt
            simp only [hlt, ↓reduceIte]
            rw [max_eq_left ht_le_r, max_eq_left ha_le_r, sub_self]
        rw [hcongr, multiset_sum_ite_const, rootsInsideCount_def]
      have hconst_rc : rootsInsideCount j a (torusParam (omitRadius j a) θ') Q =
          rootsInsideCount j a (realSlicePoint j a) Q := by
        rw [realSlicePoint_eq_torusParam_zero]
        exact rootsInsideCount_const_on_torus j ha P hk θ' 0
      rw [laurentOrder_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← hconst_rc]
      linarith
    simp_rw [hpt_diff]
    have hint_t₀ : Integrable (fun θ' : UnitAddTorus (Fin m) ↦
        circleAverage
          (fun z ↦ Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval z‖)
          0 (Real.exp t₀) - (poleOrderVar j Q : ℝ) * t₀) volume := by
      have hcont0 : Continuous (fun θ : UnitAddTorus (Fin (m + 1)) ↦
          Real.log ‖evalLaurent Q (torusParam (rad t₀) θ)‖) :=
        Continuous.log (continuous_norm.comp (continuous_evalLaurent_torusParam (hrad_pos t₀) Q))
          fun θ ↦ norm_ne_zero_iff.mpr (hball (Metric.mem_ball_self hδ_pos) θ)
      have hint0 : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦
          Real.log ‖evalLaurent Q (torusParam (rad t₀) (e.symm p))‖) (volume.prod volume) :=
        hmp.integrable_comp_of_integrable
          (hcont0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hint_right := hint0.integral_prod_right
      refine hint_right.congr (Filter.Eventually.of_forall fun θ' ↦ ?_)
      have hinner : ∀ φ : UnitAddCircle,
          Real.log ‖evalLaurent Q (torusParam (rad t₀) (e.symm (φ, θ')))‖ =
            Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval
              ((Real.exp t₀ : ℂ) * fourier 1 φ)‖ - (poleOrderVar j Q : ℝ) * t₀ := by
        intro φ
        set z : ℂ := (Real.exp t₀ : ℂ) * fourier 1 φ
        have hz_norm : ‖z‖ = Real.exp t₀ := by
          dsimp only [z]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t₀).le, fourier_apply]
          simp
        have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [hz_norm]; exact Real.exp_pos t₀)
        have hQ_ne : evalLaurent Q (torusParam (rad t₀) (e.symm (φ, θ'))) ≠ 0 :=
          hball (Metric.mem_ball_self hδ_pos) (e.symm (φ, θ'))
        rw [hpar_symm t₀ φ θ'] at hQ_ne ⊢
        rw [eval_slicePoly j (torusParam (omitRadius j a) θ') Q hz_ne, norm_mul, norm_pow, hz_norm,
          Real.log_mul (pow_ne_zero _ (Real.exp_pos t₀).ne') (norm_ne_zero_iff.mpr hQ_ne),
          Real.log_pow, Real.log_exp]
        ring
      simp_rw [hinner]
      have hcont_φ : Continuous (fun φ : UnitAddCircle ↦
          Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval
            ((Real.exp t₀ : ℂ) * fourier 1 φ)‖) := by
        refine Continuous.log (continuous_norm.comp
          ((Polynomial.continuous _).comp (continuous_const.mul (fourier 1).continuous))) fun φ ↦ ?_
        set z : ℂ := (Real.exp t₀ : ℂ) * fourier 1 φ
        have hz_ne : z ≠ 0 := by
          refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t₀).ne') ?_
          rw [fourier_apply]; exact Circle.coe_ne_zero _
        rw [eval_slicePoly j _ _ hz_ne]
        refine norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hz_ne) ?_)
        rw [← hpar_symm t₀ φ θ']
        exact hball (Metric.mem_ball_self hδ_pos) (e.symm (φ, θ'))
      rw [integral_sub
        (hcont_φ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const _),
        integral_unitAddCircle_eq_circleAverage
          (fun z ↦ Real.log ‖(slicePoly j (torusParam (omitRadius j a) θ') Q).eval z‖),
        integral_const, probReal_univ, one_smul]
    rw [integral_add hint_t₀ (integrable_const _), integral_const, probReal_univ, one_smul, ← h0_eq]
  have hd_aff : HasDerivAt
      (fun t : ℝ ↦
        ronkinFunction Q u₀ + (laurentOrder j a (realSlicePoint j a) Q : ℝ) * (t - t₀))
      (laurentOrder j a (realSlicePoint j a) Q : ℝ) t₀ := by
    have h1 := ((hasDerivAt_id t₀).sub_const t₀).const_mul
      (laurentOrder j a (realSlicePoint j a) Q : ℝ)
    simpa using h1.const_add (ronkinFunction Q u₀)
  refine hd_aff.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
  exact haffine t ht

/-- On the unbounded component $U_{\mathfrak{a}}$, every Laurent order
$\nu_{\mathfrak{a}, k}^j$ vanishes identically. -/
theorem laurentOrder_eq_zero_of_mem_unboundedComponent {m : ℕ} (j : Fin (m + 1))
    {a : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1))
    {k : ℂ} (hk : k ∈ unboundedComponent a P) :
    laurentOrder j a (realSlicePoint j a) (familyPoly P k) = 0 := by
  let u₀ : Fin (m + 1) → ℝ := fun i ↦ Real.log (a i)
  let t₀ : ℝ := Real.log (a j)
  let rad : ℝ → Fin (m + 1) → ℝ := fun t i ↦ Real.exp (Function.update u₀ j t i)
  have hrad_pos : ∀ t i, 0 < rad t i := fun t i ↦ Real.exp_pos _
  have hrad_eq : ∀ t i, rad t i = if i = j then Real.exp t else a i := by
    intro t i
    dsimp only [rad, u₀]
    by_cases hi : i = j
    · subst hi; simp
    · simp [Real.exp_log (ha i), hi]
  have hrad_t₀ : rad t₀ = a := by
    ext i; rw [hrad_eq]; by_cases hi : i = j
    · subst hi; simp [t₀, Real.exp_log (ha i)]
    · simp [hi]
  have hF_cont : Continuous (fun p : ℝ × UnitAddTorus (Fin (m + 1)) ↦
      ‖evalLaurent P (torusParam (rad p.1) p.2)‖) := by
    classical
    refine continuous_norm.comp ?_
    have heq : (fun p : ℝ × UnitAddTorus (Fin (m + 1)) ↦
        evalLaurent P (torusParam (rad p.1) p.2)) =
        fun p ↦ ∑ α ∈ P.coeff.support,
          P.coeff α * ∏ i : Fin (m + 1), (torusParam (rad p.1) p.2 i) ^ (α i) := by
      ext p; simp [evalLaurent_def, Finsupp.sum]
    rw [heq]
    refine continuous_finsetSum _ fun α _ ↦ continuous_const.mul ?_
    refine continuous_finsetProd _ fun i _ ↦ ?_
    have hcoord : Continuous (fun p : ℝ × UnitAddTorus (Fin (m + 1)) ↦
        torusParam (rad p.1) p.2 i) := by
      simp_rw [torusParam_apply, hrad_eq]
      by_cases hi : i = j
      · simp only [hi, ↓reduceIte]
        exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).mul
          ((fourier 1).continuous.comp ((continuous_apply j).comp continuous_snd))
      · simp only [hi, ↓reduceIte]
        exact continuous_const.mul
          ((fourier 1).continuous.comp ((continuous_apply i).comp continuous_snd))
    exact hcoord.zpow₀ (α i) (fun p ↦ Or.inl (torusParam_ne_zero (hrad_pos p.1) p.2 i))
  let K : Set (ℝ × UnitAddTorus (Fin (m + 1))) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.univ
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hK_ne : K.Nonempty := ⟨(t₀, 0), ⟨by linarith, by linarith⟩, trivial⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn hK_ne hF_cont.continuousOn
  let M : ℝ := ‖evalLaurent P (torusParam (rad p₀.1) p₀.2)‖
  let R : ℝ := max M (torusRadius (fun _ ↦ 1) P) + 1
  have hR_pos : 0 < R := by
    have hM : 0 ≤ M := norm_nonneg _
    dsimp only [R]
    linarith [le_max_left M (torusRadius (fun _ ↦ 1) P)]
  let k₀ : ℂ := (R : ℂ)
  have hk₀_norm : ‖k₀‖ = R := by
    dsimp only [k₀]; rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hrad_lt : ∀ t ∈ Metric.ball t₀ 1, torusRadius (rad t) P < ‖k₀‖ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have hle : torusRadius (rad t) P ≤ M := by
      rw [torusRadius_def]
      refine csSup_le ((torusImage_nonempty (rad t) P).image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨θ, rfl⟩ := (mem_torusImage_iff (rad t) P z).mp hz
      exact hp₀ (show (t, θ) ∈ K from ⟨⟨by linarith, by linarith⟩, trivial⟩)
    rw [hk₀_norm]
    dsimp only [R]
    linarith [le_max_left M (torusRadius (fun _ ↦ 1) P)]
  have ha_lt : torusRadius a P < ‖k₀‖ := by
    rw [← hrad_t₀]; exact hrad_lt t₀ (Metric.mem_ball_self zero_lt_one)
  have hk₀_mem : k₀ ∈ unboundedComponent a P := exterior_subset_unboundedComponent ha P ha_lt
  have hk₀_not : k₀ ∉ torusImage a P := not_mem_torusImage_of_torusRadius_lt ha P ha_lt
  have hd_const : HasDerivAt
      (fun t : ℝ ↦ ronkinFunction (familyPoly P k₀) (Function.update u₀ j t)) 0 t₀ := by
    refine (hasDerivAt_const t₀ (mTilde (fun _ ↦ 1) P k₀).re).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    rw [ronkinFunction_def]
    change generalizedMahlerMeasure (rad t) (familyPoly P k₀) = (mTilde (fun _ ↦ 1) P k₀).re
    rw [← re_mTilde_eq_generalizedMahlerMeasure (hrad_pos t) P (hrad_lt t ht),
      mTilde_eq_standard (hrad_pos t) P k₀]
  have hd_nu := hasDerivAt_ronkinFunction_coord j ha P hk₀_not
  have hzero_k₀ : laurentOrder j a (realSlicePoint j a) (familyPoly P k₀) = 0 := by
    have hreal : (laurentOrder j a (realSlicePoint j a) (familyPoly P k₀) : ℝ) = 0 :=
      hd_nu.unique hd_const
    exact_mod_cast hreal
  rw [realSlicePoint_eq_torusParam_zero] at hzero_k₀ ⊢
  rw [laurentOrder_const_on_connected j ha P (isConnected_unboundedComponent ha P)
    (unboundedComponent_subset_compl_torusImage a P) hk hk₀_mem, hzero_k₀]

/-- On $U_{\mathfrak{a}} \cap U_{\mathfrak{1}}$, the generalized Mahler measure
$\mathrm{m}_{\mathfrak{a}}(P_k)$ coincides with the standard Mahler measure $\mathrm{m}(P_k)$. -/
theorem generalizedMahlerMeasure_eq_standard_on_unbounded {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {k : ℂ}
    (hk : k ∈ unboundedComponent a P ∩ unboundedComponent (fun _ ↦ 1) P) :
    generalizedMahlerMeasure a (familyPoly P k) = standardMahlerMeasure (familyPoly P k) := by
  have hk_not : k ∉ torusImage a P := unboundedComponent_subset_compl_torusImage a P hk.1
  have hPk_ne : familyPoly P k ≠ 0 := by
    intro h0
    apply hk_not
    rw [mem_torusImage_iff]
    refine ⟨0, ?_⟩
    have h := congrArg (fun Q ↦ evalLaurent Q (torusParam a 0)) h0
    simp only [evalLaurent_familyPoly, evalLaurent_zero, sub_eq_zero] at h
    exact h.symm
  have hconv := convexOn_ronkinFunction hPk_ne
  let u_a : Fin (m + 1) → ℝ := fun i ↦ Real.log (a i)
  have hda : ∀ j : Fin (m + 1),
      HasDerivAt (fun s : ℝ ↦ ronkinFunction (familyPoly P k) (Function.update u_a j s)) 0
        (u_a j) := by
    intro j
    have h := hasDerivAt_ronkinFunction_coord j ha P hk_not
    rwa [laurentOrder_eq_zero_of_mem_unboundedComponent j ha P hk.1, Int.cast_zero] at h
  have hd1 : ∀ j : Fin (m + 1),
      HasDerivAt (fun s : ℝ ↦ ronkinFunction (familyPoly P k) (Function.update 0 j s)) 0 0 := by
    intro j
    have h1_not : k ∉ torusImage (fun _ ↦ 1) P :=
      unboundedComponent_subset_compl_torusImage (fun _ ↦ 1) P hk.2
    have h := hasDerivAt_ronkinFunction_coord j (fun _ ↦ zero_lt_one) P h1_not
    rw [laurentOrder_eq_zero_of_mem_unboundedComponent j (fun _ ↦ zero_lt_one) P hk.2,
      Int.cast_zero, Real.log_one] at h
    exact h
  have hle1 := le_of_convexOn_hasDerivAt_update_zero hconv hda 0
  have hle2 := le_of_convexOn_hasDerivAt_update_zero hconv hd1 u_a
  have heq : ronkinFunction (familyPoly P k) u_a = ronkinFunction (familyPoly P k) 0 :=
    le_antisymm hle1 hle2
  rw [ronkinFunction_def, ronkinFunction_def] at heq
  have hexp_a : (fun i : Fin (m + 1) ↦ Real.exp (u_a i)) = a := by
    ext i; exact Real.exp_log (ha i)
  have hexp_0 : (fun i : Fin (m + 1) ↦ Real.exp ((0 : Fin (m + 1) → ℝ) i)) = fun _ ↦ 1 := by
    ext i; simp
  rw [hexp_a, hexp_0, ← standardMahlerMeasure_def] at heq
  exact heq

/-- **Theorem 7.1**: for $\mathfrak{a} \in (\mathbb{R}_{>0})^{m+1}$ and
$P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_{m+1}^{\pm 1}]$, for every
$k \in U_{\mathfrak{a}} \cap U_{\mathfrak{1}}$,
$\mathrm{m}_{\mathfrak{a}}(P_k) = \mathrm{m}(P_k) + \sum_{j} \nu_{\mathfrak{a}, k}^j \log a_j$,
and each $\nu_{\mathfrak{a}, k}^j$ is independent of $k \in U_{\mathfrak{a}} \cap U_{\mathfrak{1}}$
(in fact identically $0$). -/
theorem theorem_nvarthm {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly (m + 1)) :
    (∀ k ∈ unboundedComponent a P ∩ unboundedComponent (fun _ ↦ 1) P,
      generalizedMahlerMeasure a (familyPoly P k) =
        standardMahlerMeasure (familyPoly P k) +
          ∑ j : Fin (m + 1),
            (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) * Real.log (a j)) ∧
    (∀ k₁ ∈ unboundedComponent a P ∩ unboundedComponent (fun _ ↦ 1) P,
      ∀ k₂ ∈ unboundedComponent a P ∩ unboundedComponent (fun _ ↦ 1) P,
        ∀ j : Fin (m + 1),
          laurentOrder j a (realSlicePoint j a) (familyPoly P k₁) =
            laurentOrder j a (realSlicePoint j a) (familyPoly P k₂)) := by
  refine ⟨fun k hk ↦ ?_, fun k₁ hk₁ k₂ hk₂ j ↦ ?_⟩
  · have hzero : ∀ j : Fin (m + 1),
        laurentOrder j a (realSlicePoint j a) (familyPoly P k) = 0 :=
      fun j ↦ laurentOrder_eq_zero_of_mem_unboundedComponent j ha P hk.1
    simp_rw [hzero, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact generalizedMahlerMeasure_eq_standard_on_unbounded ha P hk
  · rw [laurentOrder_eq_zero_of_mem_unboundedComponent j ha P hk₁.1,
      laurentOrder_eq_zero_of_mem_unboundedComponent j ha P hk₂.1]

/-- **Theorem 1.2**: for $a, b > 0$ and
$Q \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}]$, for every $r \in U_{a, b} \cap U_{1, 1}$,
$\mathrm{m}_{a, b}(Q_r) = \mathrm{m}(Q_r) + \nu_{a, b, r}^1 \log a + \nu_{a, b, r}^2 \log b$,
and $\nu_{a, b, r}^1, \nu_{a, b, r}^2$ depend only on $(a, b)$ (in fact both vanish). -/
theorem theorem_mainthm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : LaurentPoly 2) :
    (∀ r ∈ unboundedComponent (pairRadii a b) Q ∩ unboundedComponent (pairRadii 1 1) Q,
      generalizedMahlerMeasure2 a b (familyPoly Q r) =
        standardMahlerMeasure (familyPoly Q r) +
          (laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
            (familyPoly Q r) : ℝ) * Real.log a +
          (laurentOrder 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b))
            (familyPoly Q r) : ℝ) * Real.log b) ∧
    (∀ r₁ ∈ unboundedComponent (pairRadii a b) Q ∩ unboundedComponent (pairRadii 1 1) Q,
      ∀ r₂ ∈ unboundedComponent (pairRadii a b) Q ∩ unboundedComponent (pairRadii 1 1) Q,
        laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b)) (familyPoly Q r₁) =
          laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b)) (familyPoly Q r₂) ∧
        laurentOrder 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b)) (familyPoly Q r₁) =
          laurentOrder 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b)) (familyPoly Q r₂)) := by
  have hab : ∀ i : Fin 2, 0 < pairRadii a b i := by intro i; fin_cases i <;> simp [ha, hb]
  have h11 : pairRadii 1 1 = (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext i; fin_cases i <;> simp
  have hthm := theorem_nvarthm hab Q
  rw [h11]
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  · have h := hthm.1 r hr
    rw [generalizedMahlerMeasure2_def, h, Fin.sum_univ_two]
    simp only [pairRadii_zero, pairRadii_one]
    ring
  · exact ⟨hthm.2 r₁ hr₁ r₂ hr₂ 0, hthm.2 r₁ hr₁ r₂ hr₂ 1⟩

/-! ### Period Integral Equality on the Unbounded Component (Equation (13)) -/

/-- Directional derivative of $k \mapsto \mathrm{m}_{\mathfrak{a}}(P_k)$ at
$k_0 \notin \mathcal{K}_{\mathfrak{a}}$ in direction $v \in \mathbb{C}$. -/
private lemma hasDerivAt_generalizedMahlerMeasure_dir {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) {k₀ : ℂ} (hk₀ : k₀ ∉ torusImage a P) (v : ℂ) :
    HasDerivAt (fun t : ℝ ↦ generalizedMahlerMeasure a (familyPoly P (k₀ + (t : ℂ) * v)))
      ((periodIntegral a P k₀ * v).re) 0 := by
  have hcont_dist : Continuous (fun θ : UnitAddTorus (Fin n) ↦
      ‖k₀ - evalLaurent P (torusParam a θ)‖) :=
    continuous_norm.comp (continuous_const.sub (continuous_evalLaurent_torusParam ha P))
  obtain ⟨θ₀, _, hθ₀⟩ := isCompact_univ.exists_isMinOn ⟨0, trivial⟩ hcont_dist.continuousOn
  let m₀ : ℝ := ‖k₀ - evalLaurent P (torusParam a θ₀)‖
  have hm₀_pos : 0 < m₀ := by
    refine norm_pos_iff.mpr ?_
    intro h0
    exact hk₀ ((mem_torusImage_iff a P k₀).mpr ⟨θ₀, (sub_eq_zero.mp h0).symm⟩)
  let δ : ℝ := m₀ / (2 * (‖v‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hdist_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ θ : UnitAddTorus (Fin n),
      m₀ / 2 ≤ ‖k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ)‖ := by
    intro t ht θ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hge : m₀ ≤ ‖k₀ - evalLaurent P (torusParam a θ)‖ := hθ₀ (Set.mem_univ θ)
    have htv : ‖(t : ℂ) * v‖ ≤ m₀ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |t| * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg v)
      have h2 : δ * ‖v‖ ≤ m₀ / 2 := by
        dsimp only [δ]
        have hpos : 0 < ‖v‖ + 1 := by positivity
        have hle : ‖v‖ ≤ ‖v‖ + 1 := by linarith
        calc m₀ / (2 * (‖v‖ + 1)) * ‖v‖
            ≤ m₀ / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = m₀ / 2 := by field_simp [hpos.ne']
      linarith
    have htri : ‖k₀ - evalLaurent P (torusParam a θ)‖ - ‖(t : ℂ) * v‖ ≤
        ‖k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ)‖ := by
      have h := norm_sub_norm_le (k₀ - evalLaurent P (torusParam a θ)) (-((t : ℂ) * v))
      have heq : k₀ - evalLaurent P (torusParam a θ) - -((t : ℂ) * v) =
          k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ) := by ring
      rw [heq, norm_neg] at h
      exact h
    linarith
  let F : ℝ → UnitAddTorus (Fin n) → ℝ := fun t θ ↦
    Real.log ‖k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ)‖
  let F' : ℝ → UnitAddTorus (Fin n) → ℝ := fun t θ ↦
    ((k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ))⁻¹ * v).re
  have hF_cont : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (F t) := fun t ht ↦
    Continuous.log
      (continuous_norm.comp (continuous_const.sub (continuous_evalLaurent_torusParam ha P)))
      fun θ ↦ norm_ne_zero_iff.mpr (norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
        (hdist_ball t ht θ)))
  have hF'0_cont : Continuous (F' 0) := by
    have hne : ∀ θ : UnitAddTorus (Fin n),
        k₀ + ((0 : ℝ) : ℂ) * v - evalLaurent P (torusParam a θ) ≠ 0 :=
      fun θ ↦ norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
        (hdist_ball 0 (Metric.mem_ball_self hδ_pos) θ))
    exact Complex.continuous_re.comp
      (((continuous_const.sub (continuous_evalLaurent_torusParam ha P)).inv₀ hne).mul
        continuous_const)
  have hd_int : HasDerivAt (fun t : ℝ ↦ ∫ θ : UnitAddTorus (Fin n), F t θ)
      (∫ θ : UnitAddTorus (Fin n), F' 0 θ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (s := Metric.ball (0 : ℝ) δ) (bound := fun _ ↦ (m₀ / 2)⁻¹ * ‖v‖)
      (Metric.ball_mem_nhds 0 hδ_pos) ?_ ?_ hF'0_cont.aestronglyMeasurable ?_
      (integrable_const _) ?_).2
    · filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with t ht
      exact (hF_cont t ht).aestronglyMeasurable
    · exact (hF_cont 0 (Metric.mem_ball_self hδ_pos)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · refine Filter.Eventually.of_forall fun θ t ht ↦ ?_
      dsimp only [F']
      calc ‖((k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ))⁻¹ * v).re‖
          ≤ ‖(k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ))⁻¹ * v‖ :=
            Complex.abs_re_le_norm _
        _ = ‖k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ)‖⁻¹ * ‖v‖ := by
            rw [norm_mul, norm_inv]
        _ ≤ (m₀ / 2)⁻¹ * ‖v‖ :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (hdist_ball t ht θ))
              (norm_nonneg v)
    · refine Filter.Eventually.of_forall fun θ t ht ↦ ?_
      set w₀ := k₀ - evalLaurent P (torusParam a θ)
      have hw_ne : w₀ + (t : ℂ) * v ≠ 0 := by
        have h := hdist_ball t ht θ
        have heq : k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ) = w₀ + (t : ℂ) * v := by
          dsimp only [w₀]; ring
        rw [heq] at h
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h)
      have hlin : HasDerivAt (fun s : ℝ ↦ w₀ + (s : ℂ) * v) v t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa [one_mul] using (h1.mul_const v).const_add w₀
      have hre : HasDerivAt (fun s : ℝ ↦ (w₀ + (s : ℂ) * v).re) v.re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hlin
      have him : HasDerivAt (fun s : ℝ ↦ (w₀ + (s : ℂ) * v).im) v.im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlin
      have hns : HasDerivAt (fun s : ℝ ↦ Complex.normSq (w₀ + (s : ℂ) * v))
          (2 * (conj (w₀ + (t : ℂ) * v) * v).re) t := by
        have hsq := (hre.pow 2).add (him.pow 2)
        have hfun : ((fun s : ℝ ↦ (w₀ + (s : ℂ) * v).re) ^ 2 +
            (fun s : ℝ ↦ (w₀ + (s : ℂ) * v).im) ^ 2) =
            fun s : ℝ ↦ Complex.normSq (w₀ + (s : ℂ) * v) := by
          ext s; simp [Complex.normSq_apply, sq]
        rw [hfun] at hsq
        refine hsq.congr_deriv ?_
        simp [Complex.mul_re]
        ring
      have hns_pos : 0 < Complex.normSq (w₀ + (t : ℂ) * v) := Complex.normSq_pos.mpr hw_ne
      have hlog := ((Real.hasDerivAt_log hns_pos.ne').comp t hns).const_mul (1 / 2 : ℝ)
      have hfun_log : (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (w₀ + (s : ℂ) * v))) =
          fun s : ℝ ↦ F s θ := by
        ext s
        dsimp only [F, w₀]
        have heq : k₀ - evalLaurent P (torusParam a θ) + (s : ℂ) * v =
            k₀ + (s : ℂ) * v - evalLaurent P (torusParam a θ) := by ring
        rw [heq, Complex.normSq_eq_norm_sq, Real.log_pow]
        push_cast; ring
      dsimp only [Function.comp_def] at hlog
      rw [hfun_log] at hlog
      refine hlog.congr_deriv ?_
      dsimp only [F', w₀]
      have heq : k₀ + (t : ℂ) * v - evalLaurent P (torusParam a θ) =
          k₀ - evalLaurent P (torusParam a θ) + (t : ℂ) * v := by ring
      rw [heq]
      set z := k₀ - evalLaurent P (torusParam a θ) + (t : ℂ) * v
      simp only [Complex.inv_def, mul_right_comm, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
  have hval : (∫ θ : UnitAddTorus (Fin n), F' 0 θ) = (periodIntegral a P k₀ * v).re := by
    have hcont_inv : Continuous (fun θ : UnitAddTorus (Fin n) ↦
        (k₀ - evalLaurent P (torusParam a θ))⁻¹) :=
      (continuous_const.sub (continuous_evalLaurent_torusParam ha P)).inv₀ fun θ ↦
        norm_pos_iff.mp (lt_of_lt_of_le hm₀_pos (hθ₀ (Set.mem_univ θ)))
    have hint_inv : Integrable (fun θ : UnitAddTorus (Fin n) ↦
        (k₀ - evalLaurent P (torusParam a θ))⁻¹ * v) volume :=
      (hcont_inv.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre := Complex.reCLM.integral_comp_comm hint_inv
    have heq : (fun θ : UnitAddTorus (Fin n) ↦ F' 0 θ) =
        fun θ ↦ Complex.reCLM ((k₀ - evalLaurent P (torusParam a θ))⁻¹ * v) := by
      ext θ; simp [F']
    rw [heq, hre, integral_mul_const, periodIntegral_def, Complex.reCLM_apply]
  have hfun_m : (fun t : ℝ ↦ generalizedMahlerMeasure a (familyPoly P (k₀ + (t : ℂ) * v))) =
      fun t : ℝ ↦ ∫ θ : UnitAddTorus (Fin n), F t θ := by
    ext t; simp [generalizedMahlerMeasure_def, evalLaurent_familyPoly, F]
  rw [hfun_m, ← hval]
  exact hd_int

/-- **$n$-variable Equation (13)**: for any
$k \in U_{\mathfrak{a}} \cap U_{\mathfrak{1}}$, the period integral
$\mathcal{F}_{\mathfrak{a}}(k)$ equals $\mathcal{F}_{\mathfrak{1}}(k)$. -/
theorem periodIntegral_eq_standard_on_unbounded {m : ℕ} {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {k : ℂ}
    (hk : k ∈ unboundedComponent a P ∩ unboundedComponent (fun _ ↦ 1) P) :
    periodIntegral a P k = periodIntegral (fun _ ↦ 1) P k := by
  have hopen : IsOpen (unboundedComponent a P ∩ unboundedComponent (fun _ ↦ 1) P) :=
    (isOpen_unboundedComponent ha P).inter (isOpen_unboundedComponent (fun _ ↦ zero_lt_one) P)
  have hdir : ∀ v : ℂ, (periodIntegral a P k * v).re = (periodIntegral (fun _ ↦ 1) P k * v).re := by
    intro v
    have hda := hasDerivAt_generalizedMahlerMeasure_dir ha P
      (unboundedComponent_subset_compl_torusImage a P hk.1) v
    have hd1 := hasDerivAt_generalizedMahlerMeasure_dir (fun _ ↦ zero_lt_one) P
      (unboundedComponent_subset_compl_torusImage (fun _ ↦ 1) P hk.2) v
    have hcont : ContinuousAt (fun t : ℝ ↦ k + (t : ℂ) * v) 0 := by fun_prop
    have hev : (fun t : ℝ ↦
          generalizedMahlerMeasure (fun _ ↦ 1) (familyPoly P (k + (t : ℂ) * v))) =ᶠ[nhds 0]
        fun t : ℝ ↦ generalizedMahlerMeasure a (familyPoly P (k + (t : ℂ) * v)) := by
      have hmem : (fun t : ℝ ↦ k + (t : ℂ) * v) ⁻¹'
          (unboundedComponent a P ∩ unboundedComponent (fun _ ↦ 1) P) ∈ nhds (0 : ℝ) :=
        hcont.preimage_mem_nhds (by simpa using hopen.mem_nhds hk)
      filter_upwards [hmem] with t ht
      rw [← standardMahlerMeasure_def]
      exact (generalizedMahlerMeasure_eq_standard_on_unbounded ha P ht).symm
    exact (hda.congr_of_eventuallyEq hev).unique hd1
  apply Complex.ext
  · simpa using hdir 1
  · simpa using hdir (-Complex.I)

/-- **Equation (13)**: for $a, b > 0$ and
$r \in U_{a, b} \cap U_{1, 1}$, $\mathcal{F}_{a, b}(r) = \mathcal{F}_{1, 1}(r)$. -/
theorem periodIntegral_eq_on_unbounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : LaurentPoly 2)
    {r : ℂ} (hr : r ∈ unboundedComponent (pairRadii a b) Q ∩ unboundedComponent (pairRadii 1 1) Q) :
    periodIntegral (pairRadii a b) Q r = periodIntegral (pairRadii 1 1) Q r := by
  have hab : ∀ i : Fin 2, 0 < pairRadii a b i := by intro i; fin_cases i <;> simp [ha, hb]
  have h11 : pairRadii 1 1 = (fun _ : Fin 2 ↦ (1 : ℝ)) := by ext i; fin_cases i <;> simp
  rw [h11] at hr ⊢
  exact periodIntegral_eq_standard_on_unbounded hab Q hr

end Papers.arxiv_2308_04601
