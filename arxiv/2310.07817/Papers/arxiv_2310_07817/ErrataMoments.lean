module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CarlemanRegression
public import PaperLib.Probability.Tightness
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2310_07817.Estimation

import PaperLib.Probability.EmpiricalProcess.HilbertCovariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Counterexamples for Moment and Covariance Tightness Discrepancies

This module formalizes compiling counterexamples under standard Lean axioms for the first two
statement discrepancies in Bhattacharjee, Li, and Xue,
*Nonlinear global Fréchet regression for random objects via weak conditional expectation*
(`draft3.tex`):
1. Assumption 3 (`\label{assumption:finite moments}`, line 279) without `Integrable U P` fails
   to ensure Bochner integrability of $U$.
2. Lemma 1 (`\label{lem:conv_aux1}`, line 710) without a fourth-moment condition
   $E[\kappa_X(X, X)^2] < \infty$ fails to yield $O_P(n^{-1/2})$ tightness of
   $\hat{\Sigma}_{XX} - \Sigma_{XX}$.

## Main declarations

* `exists_assumption3_not_integrable_counterexample`
* `exists_lemma1_cov_not_sqrtN_tight_counterexample`

## Source correspondence

In `draft3.tex`:
* `\label{assumption:finite moments}`, `\label{theorem:regression and conditional mean}`
  (lines 279, 316, 337, 347–350): `exists_assumption3_not_integrable_counterexample`.
* `\label{lem:conv_aux1}` (line 710):
  `exists_lemma1_cov_not_sqrtN_tight_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1 and 4).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2310_07817

/-! ### 1. Erratum 1 (`draft3.tex` lines 279, 316, 337): Assumption 3 Without `Integrable U` -/

section Erratum1

/-- **Counterexample to Erratum 1 (`draft3.tex` lines 279, 316, 350)**:
there exist a probability space `(Ω, P)`, a complete separable real scalar RKHS `M` on `ℝ` with
linear kernel `κ(x₁, x₂) = x₁ * x₂`, and measurable random variables `X : Ω → ℝ` and `U : Ω → ℝ`
such that `E[κ(X, X)] < ∞` and `E[√(κ(X, X)) ‖U‖] < ∞` hold, yet `¬ Integrable U P`
(so `μ_U = E[U]`, `Σ_XU`, and `E[U | X]` fail to exist as `L¹` Bochner expectations). -/
theorem exists_assumption3_not_integrable_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M ℝ ℝ) (_ : TopologicalSpace.SeparableSpace M)
      (X U : Ω → ℝ),
      (∀ a b : ℝ, RKHS.kernel M a b 1 = a * b) ∧
      Measurable X ∧
      Measurable U ∧
      Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P ∧
      Integrable (fun ω ↦ √(RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P ∧
      ¬ Integrable U P := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp_ne : p ≠ 0 := by
    intro h
    have hval : (p : ℝ) = 0 := congrArg Subtype.val h
    norm_num [p] at hval
  let P : Measure ℕ := geometricMeasure p
  let k : Matrix ℝ ℝ ℝ := Matrix.of fun a b ↦ a * b
  have hk_psd : k.PosSemidef :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := id) fun a b ↦ by
      simp [k, RCLike.inner_apply, mul_comm]
  obtain ⟨M, _, _, _, _, hMker⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae k).out 1 4).mp hk_psd
  have hkx (x : ℝ) : RKHS.kerFun M x 1 = x • RKHS.kerFun M 1 1 := RKHS.ext fun y ↦ by
    simp [RKHS.kerFun_apply, hMker, k, mul_comm]
  have he1_apply (x : ℝ) : RKHS.kerFun M 1 1 x = x := by
    rw [← RKHS.inner_kerFun_one_real M (RKHS.kerFun M 1 1) x, hkx x, real_inner_smul_right,
      RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, hMker]
    simp [k]
  have hsurj : Function.Surjective (fun c : ℝ ↦ c • RKHS.kerFun M 1 1) := fun f ↦
    ⟨f 1, RKHS.ext fun x ↦ by
      rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, he1_apply,
        ← RKHS.inner_kerFun_one_real M f x, hkx x, real_inner_smul_right,
        RKHS.inner_kerFun_one_real M f 1, mul_comm]⟩
  have hsepM : TopologicalSpace.SeparableSpace M :=
    hsurj.denseRange.separableSpace (continuous_id.smul continuous_const)
  let X : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  let U : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (2 : ℝ) ^ n
  have hdiag : Integrable (fun n ↦ RKHS.kernel M (X n) (X n) 1) P := by
    rw [integrable_geometricMeasure_iff hp_ne]
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [X, hn0, hMker, k]
  have hcross : Integrable (fun n ↦ √(RKHS.kernel M (X n) (X n) 1) * ‖U n‖) P := by
    have hzero : (fun n ↦ √(RKHS.kernel M (X n) (X n) 1) * ‖U n‖) = 0 := by
      funext n
      by_cases hn0 : n = 0
      · simp [X, U, hn0]
      · simp [X, U, hn0, hMker, k]
    rw [hzero]
    exact integrable_zero _ _ _
  have hnotU : ¬ Integrable U P := by
    rw [integrable_geometricMeasure_iff hp_ne]
    intro hsum
    have hshift : Summable (fun k : ℕ ↦ (1 - (p : ℝ)) ^ (k + 1) * (p : ℝ) * ‖U (k + 1)‖) :=
      (summable_nat_add_iff 1).mpr hsum
    have hconst : (fun k : ℕ ↦ (1 - (p : ℝ)) ^ (k + 1) * (p : ℝ) * ‖U (k + 1)‖) =
        fun _ : ℕ ↦ (1 / 2 : ℝ) := by
      funext k
      have hp2 : (p : ℝ) = 1 / 2 := by norm_num [p]
      simp only [U, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hp2,
        Real.norm_of_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) _)]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_right_comm, ← mul_pow]
      norm_num
    rw [hconst] at hshift
    exact absurd hshift.tendsto_atTop_zero (by norm_num)
  exact ⟨ℕ, inferInstance, P, inferInstance, M, inferInstance, inferInstance, inferInstance,
    inferInstance, hsepM, X, U, hMker, measurable_of_countable X, measurable_of_countable U,
    hdiag, hcross, hnotU⟩

end Erratum1

/-! ### 2. Erratum 2 (`draft3.tex` line 710): Missing Fourth-Moment Hypothesis -/

section Erratum2

private lemma one_sub_pow_ge_half_mul {p : ℝ} (hp0 : 0 ≤ p) {n : ℕ}
    (hnp : (n : ℝ) * p ≤ 1 / 2) :
    (n : ℝ) * p / 2 ≤ 1 - (1 - p) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
  have h1mp : 0 ≤ 1 - p := by nlinarith
  suffices haux : ∀ m : ℕ, (m : ℝ) * p ≤ 1 / 2 →
      (1 - p) ^ m ≤ 1 - (m : ℝ) * p + ((m : ℝ) * p) ^ 2 by
    have hm := haux n hnp
    have hnp0 : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp0
    nlinarith [sq_nonneg ((n : ℝ) * p)]
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : (k : ℝ) * p ≤ 1 / 2 := by push_cast at hm; linarith
    have ihk := ih hk
    rw [pow_succ]
    calc (1 - p) ^ k * (1 - p)
        ≤ (1 - (k : ℝ) * p + ((k : ℝ) * p) ^ 2) * (1 - p) :=
          mul_le_mul_of_nonneg_right ihk h1mp
      _ = 1 - ((k + 1 : ℕ) : ℝ) * p + (((k + 1 : ℕ) : ℝ) * p) ^ 2 -
            p ^ 2 * ((k : ℝ) + 1 + (k : ℝ) ^ 2 * p) := by push_cast; ring
      _ ≤ 1 - ((k + 1 : ℕ) : ℝ) * p + (((k + 1 : ℕ) : ℝ) * p) ^ 2 := by
          have hterm : 0 ≤ p ^ 2 * ((k : ℝ) + 1 + (k : ℝ) ^ 2 * p) := by positivity
          linarith

private lemma isTightFamily_prod_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} (hf : IsTightFamily P atTop f) :
    IsTightFamily (P.prod P) atTop (fun n (p : Ω × Ω) ↦ f n p.1 - f n p.2) := by
  have hfst : IsTightFamily (P.prod P) atTop (fun n (p : Ω × Ω) ↦ f n p.1) := fun ε hε ↦ by
    obtain ⟨M, hM, hEv⟩ := hf ε hε
    refine ⟨M, hM, hEv.mono fun n hn ↦ ?_⟩
    have hset : {p : Ω × Ω | M < ‖f n p.1‖} = {ω | M < ‖f n ω‖} ×ˢ Set.univ := by ext; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
    exact hn
  have hsnd : IsTightFamily (P.prod P) atTop (fun n (p : Ω × Ω) ↦ f n p.2) := fun ε hε ↦ by
    obtain ⟨M, hM, hEv⟩ := hf ε hε
    refine ⟨M, hM, hEv.mono fun n hn ↦ ?_⟩
    have hset : {p : Ω × Ω | M < ‖f n p.2‖} = Set.univ ×ˢ {ω | M < ‖f n ω‖} := by ext; simp
    rw [hset, Measure.prod_prod, measure_univ, one_mul]
    exact hn
  exact hfst.sub hsnd

private lemma pushforward_prod_infinitePi_fst (μ_base : Measure (ℕ × Bool))
    [IsProbabilityMeasure μ_base] (n : ℕ) :
    MeasurePreserving
      (fun (p : (ℕ → ℕ × Bool) × (ℕ → ℕ × Bool)) (i : Fin n) ↦ ((p.1 i).1, (p.2 i).1))
      ((Measure.infinitePi fun _ : ℕ ↦ μ_base).prod (Measure.infinitePi fun _ : ℕ ↦ μ_base))
      (Measure.pi fun _ : Fin n ↦ (μ_base.map Prod.fst).prod (μ_base.map Prod.fst)) := by
  set P : Measure (ℕ → ℕ × Bool) := Measure.infinitePi fun _ : ℕ ↦ μ_base
  set γ : Measure ℕ := μ_base.map Prod.fst
  have hγ_prob : IsProbabilityMeasure γ :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let ξ : Fin n → (ℕ → ℕ × Bool) → ℕ := fun i ω ↦ (ω i).1
  have hξ_meas (i : Fin n) : Measurable (ξ i) := measurable_fst.comp (measurable_pi_apply (i : ℕ))
  have hξ_indep : iIndepFun ξ P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ_base) fun _ ↦ measurable_fst).precomp
      Fin.val_injective
  have hξ_map (i : Fin n) : P.map (ξ i) = γ := by
    change P.map (Prod.fst ∘ fun ω : ℕ → ℕ × Bool ↦ ω i) = γ
    rw [← Measure.map_map measurable_fst (measurable_pi_apply (i : ℕ)),
      Measure.infinitePi_map_eval]
  let π₁ : (ℕ → ℕ × Bool) → (Fin n → ℕ) := fun ω i ↦ ξ i ω
  have hπ₁_mp : MeasurePreserving π₁ P (Measure.pi fun _ : Fin n ↦ γ) :=
    { measurable := Measurable.of_eval hξ_meas
      map_eq := by
        rw [hξ_indep.map_fun_eq_pi_map fun i ↦ (hξ_meas i).aemeasurable]
        simp_rw [hξ_map] }
  let zipFn : (Fin n → ℕ) × (Fin n → ℕ) → (Fin n → ℕ × ℕ) := fun uv i ↦ (uv.1 i, uv.2 i)
  have hzip_mp : MeasurePreserving zipFn
      ((Measure.pi fun _ : Fin n ↦ γ).prod (Measure.pi fun _ : Fin n ↦ γ))
      (Measure.pi fun _ : Fin n ↦ γ.prod γ) :=
    { measurable := measurable_of_countable zipFn
      map_eq := by
        refine Measure.ext_of_singleton fun w ↦ ?_
        rw [Measure.map_apply (measurable_of_countable zipFn) (MeasurableSet.of_discrete)]
        have hpre : zipFn ⁻¹' {w} = {fun i ↦ (w i).1} ×ˢ {fun i ↦ (w i).2} := by
          ext ⟨u, v⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, funext_iff, zipFn,
            Prod.ext_iff]
          exact forall_and
        have hsing1 (u : Fin n → ℕ) :
            (Measure.pi fun _ : Fin n ↦ γ) {u} = ∏ i : Fin n, γ {u i} := by
          have heq : ({u} : Set (Fin n → ℕ)) = Set.univ.pi fun i ↦ {u i} := by
            ext x; simp [funext_iff]
          rw [heq, Measure.pi_pi]
        have hsing2 : (Measure.pi fun _ : Fin n ↦ γ.prod γ) {w} =
            ∏ i : Fin n, (γ {(w i).1} * γ {(w i).2}) := by
          have heq : ({w} : Set (Fin n → ℕ × ℕ)) = Set.univ.pi fun i ↦ {w i} := by
            ext x; simp [funext_iff]
          rw [heq, Measure.pi_pi]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hp : ({w i} : Set (ℕ × ℕ)) = {(w i).1} ×ˢ {(w i).2} := by ext ⟨a, b⟩; simp
          rw [hp, Measure.prod_prod]
        rw [hpre, Measure.prod_prod, hsing1, hsing1, hsing2, Finset.prod_mul_distrib] }
  simpa [Function.comp_def, zipFn, π₁, ξ, Prod.map] using hzip_mp.comp (hπ₁_mp.prod hπ₁_mp)

private lemma finite_symmetric_levy_ineq (γ : Measure ℕ) [IsProbabilityMeasure γ] (n : ℕ)
    (T : ℝ) :
    let ν := Measure.pi fun _ : Fin n ↦ γ.prod γ
    let d : Fin n → (Fin n → ℕ × ℕ) → ℝ := fun i w ↦ (4 : ℝ) ^ (w i).1 - (4 : ℝ) ^ (w i).2
    ν {w | ∃ k : Fin n, T < |d k w|} ≤ 2 * ν {w | T < |∑ i : Fin n, d i w|} := by
  classical
  intro ν d
  let flip : Fin n → (Fin n → ℕ × ℕ) → (Fin n → ℕ × ℕ) :=
    fun k w ↦ Function.update w k (w k).swap
  have hflip_inv (k : Fin n) (w : Fin n → ℕ × ℕ) : flip k (flip k w) = w := by
    funext i
    by_cases hik : i = k
    · subst hik; simp [flip]
    · simp [flip, hik]
  have hflip_mp (k : Fin n) : MeasurePreserving (flip k) ν ν :=
    { measurable := measurable_of_countable (flip k)
      map_eq := by
        refine Measure.ext_of_singleton fun w ↦ ?_
        rw [Measure.map_apply (measurable_of_countable (flip k)) MeasurableSet.of_discrete]
        have hpre : flip k ⁻¹' {w} = {flip k w} := by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun h ↦ by rw [← h, hflip_inv], fun h ↦ by rw [h, hflip_inv]⟩
        have hsing (u : Fin n → ℕ × ℕ) :
            ν {u} = ∏ i : Fin n, (γ {(u i).1} * γ {(u i).2}) := by
          have heq : ({u} : Set (Fin n → ℕ × ℕ)) = Set.univ.pi fun i ↦ {u i} := by
            ext x; simp [funext_iff]
          rw [heq, Measure.pi_pi]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hp : ({u i} : Set (ℕ × ℕ)) = {(u i).1} ×ˢ {(u i).2} := by ext ⟨a, b⟩; simp
          rw [hp, Measure.prod_prod]
        rw [hpre, hsing, hsing]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [flip, mul_comm]
        · simp [flip, hik] }
  have hd_flip_self (k : Fin n) (w : Fin n → ℕ × ℕ) : d k (flip k w) = -d k w := by
    simp only [d, flip, Function.update_self, Prod.fst_swap, Prod.snd_swap]; ring
  have hd_flip_ne {i k : Fin n} (hik : i ≠ k) (w : Fin n → ℕ × ℕ) : d i (flip k w) = d i w := by
    simp [d, flip, hik]
  have hd_abs_flip (i k : Fin n) (w : Fin n → ℕ × ℕ) : |d i (flip k w)| = |d i w| := by
    by_cases hik : i = k
    · subst hik; rw [hd_flip_self, abs_neg]
    · rw [hd_flip_ne hik]
  let S : (Fin n → ℕ × ℕ) → ℝ := fun w ↦ ∑ i : Fin n, d i w
  have hS_diff (k : Fin n) (w : Fin n → ℕ × ℕ) : S w - S (flip k w) = 2 * d k w := by
    simp only [S, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · rw [hd_flip_self]; ring
    · intro i _ hik; rw [hd_flip_ne hik, sub_self]
    · simp
  let A : Fin n → Set (Fin n → ℕ × ℕ) :=
    fun k ↦ {w | T < |d k w| ∧ ∀ j : Fin n, j < k → |d j w| ≤ T}
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) A := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact not_lt_of_ge (hw2.2 k₁ hlt) hw1.1
    · exact not_lt_of_ge (hw1.2 k₂ hlt) hw2.1
  have hA_union : (⋃ k ∈ (Finset.univ : Finset (Fin n)), A k) = {w | ∃ k : Fin n, T < |d k w|} := by
    ext w
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk.1⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    let B : Finset (Fin n) := Finset.univ.filter fun j ↦ T < |d j w|
    have hB_ne : B.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    refine ⟨B.min' hB_ne, trivial, (Finset.mem_filter.mp (Finset.min'_mem B hB_ne)).2,
      fun j hj ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    exact not_le_of_gt hj (Finset.min'_le B j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩))
  have hA_bound (k : Fin n) : ν (A k) ≤ 2 * ν (A k ∩ {w | T < |S w|}) := by
    have hsub : A k ⊆ (A k ∩ {w | T < |S w|}) ∪ flip k ⁻¹' (A k ∩ {w | T < |S w|}) := by
      intro w hw
      by_cases hSw : T < |S w|
      · exact Or.inl ⟨hw, hSw⟩
      · refine Or.inr ⟨⟨?_, fun j hj ↦ ?_⟩, ?_⟩
        · rw [hd_abs_flip]; exact hw.1
        · rw [hd_abs_flip]; exact hw.2 j hj
        · change T < |S (flip k w)|
          push Not at hSw
          by_contra hSw'
          push Not at hSw'
          have htri : |S w - S (flip k w)| ≤ |S w| + |S (flip k w)| := abs_sub _ _
          rw [hS_diff k w, abs_mul, abs_of_pos zero_lt_two] at htri
          linarith [hw.1]
    calc ν (A k)
        ≤ ν (A k ∩ {w | T < |S w|}) + ν (flip k ⁻¹' (A k ∩ {w | T < |S w|})) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ν (A k ∩ {w | T < |S w|}) + ν (A k ∩ {w | T < |S w|}) := by
          rw [(hflip_mp k).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
      _ = 2 * ν (A k ∩ {w | T < |S w|}) := (two_mul _).symm
  have hdisj_inter : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun k ↦ A k ∩ {w | T < |S w|}) :=
    fun _ hk₁ _ hk₂ hne ↦ (hA_disj hk₁ hk₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [← hA_union, measure_biUnion_finset hA_disj (fun _ _ ↦ MeasurableSet.of_discrete)]
  calc ∑ k : Fin n, ν (A k)
      ≤ ∑ k : Fin n, 2 * ν (A k ∩ {w | T < |S w|}) := Finset.sum_le_sum fun k _ ↦ hA_bound k
    _ = 2 * ∑ k : Fin n, ν (A k ∩ {w | T < |S w|}) := (Finset.mul_sum _ _ _).symm
    _ = 2 * ν (⋃ k ∈ (Finset.univ : Finset (Fin n)), A k ∩ {w | T < |S w|}) := by
        rw [measure_biUnion_finset hdisj_inter (fun _ _ ↦ MeasurableSet.of_discrete)]
    _ ≤ 2 * ν {w | T < |S w|} := by
        gcongr; intro w hw; simp only [Set.mem_iUnion] at hw; obtain ⟨_, _, h⟩ := hw; exact h.2

private lemma measure_pi_exists_eq_pair_ge {p_geom : unitInterval}
    (hp_val : (p_geom : ℝ) = 7 / 8) (r : ℕ) :
    let γ := geometricMeasure p_geom
    let ν := Measure.pi fun _ : Fin (8 ^ r) ↦ γ.prod γ
    ENNReal.ofReal (49 / 1024) ≤ ν {w : Fin (8 ^ r) → ℕ × ℕ | ∃ k, w k = (r + 1, 0)} := by
  intro γ ν
  have hp_ne : p_geom ≠ 0 := by
    intro h; have hv : (p_geom : ℝ) = 0 := congrArg Subtype.val h; linarith
  let q : ℝ := (49 / 64 : ℝ) * (1 / 8 : ℝ) ^ (r + 1)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have hpow : (1 / 8 : ℝ) ^ (r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [q]
    linarith
  have hatom : (γ.prod γ) {(r + 1, 0)} = ENNReal.ofReal q := by
    have hp_prod : ({(r + 1, 0)} : Set (ℕ × ℕ)) = {r + 1} ×ˢ {0} := by ext ⟨a, b⟩; simp
    rw [hp_prod, Measure.prod_prod, geometricMeasure_singleton hp_ne,
      geometricMeasure_singleton hp_ne, hp_val,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [q]
    rw [show (1 - 7 / 8 : ℝ) = 1 / 8 by norm_num, pow_zero]
    ring
  have hcompl_atom : (γ.prod γ) ({(r + 1, 0)}ᶜ) = ENNReal.ofReal (1 - q) := by
    rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, hatom, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub 1 hq0]
  have hcompl_pi : ν ({w : Fin (8 ^ r) → ℕ × ℕ | ∃ k, w k = (r + 1, 0)}ᶜ) =
      ENNReal.ofReal ((1 - q) ^ (8 ^ r)) := by
    have heq : ({w : Fin (8 ^ r) → ℕ × ℕ | ∃ k, w k = (r + 1, 0)}ᶜ) =
        Set.univ.pi fun _ : Fin (8 ^ r) ↦ ({(r + 1, 0)} : Set (ℕ × ℕ))ᶜ := by
      ext w; simp
    rw [heq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcompl_atom,
      ENNReal.ofReal_pow (by linarith)]
  have hmeas_ev : ν {w : Fin (8 ^ r) → ℕ × ℕ | ∃ k, w k = (r + 1, 0)} =
      ENNReal.ofReal (1 - (1 - q) ^ (8 ^ r)) := by
    have hc := prob_compl_eq_one_sub
      (s := {w : Fin (8 ^ r) → ℕ × ℕ | ∃ k, w k = (r + 1, 0)}ᶜ) MeasurableSet.of_discrete (μ := ν)
    have hpow_nn : 0 ≤ (1 - q) ^ (8 ^ r) := pow_nonneg (by linarith) _
    rw [compl_compl, hcompl_pi, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpow_nn] at hc
    exact hc
  rw [hmeas_ev]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_eq : ((8 ^ r : ℕ) : ℝ) * q = 49 / 512 := by
    simp only [q, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    calc (8 : ℝ) ^ r * (49 / 64 * ((1 / 8) ^ r * (1 / 8)))
        = ((8 : ℝ) ^ r * (1 / 8) ^ r) * (49 / 512) := by ring
      _ = (8 * (1 / 8 : ℝ)) ^ r * (49 / 512) := by rw [← mul_pow]
      _ = 49 / 512 := by norm_num
  have hge := one_sub_pow_ge_half_mul hq0 (n := 8 ^ r) (by linarith)
  linarith

/-- **Counterexample to Erratum 2 (`draft3.tex` line 710)**:
there exist a probability space `(Ω, P)`, a complete separable real scalar RKHS `M` on `ℝ` with
linear kernel `κ(x₁, x₂) = x₁ * x₂`, and an i.i.d. sequence `X : ℕ → Ω → ℝ` of symmetric random
variables (`iIndepFun X P` and `IdentDistrib (X i) (X 0) P P`) such that `E[κ(X_0, X_0)] < ∞`
holds while `E[κ(X_0, X_0)²] = ∞`, and
`√n • (empCenteredCovOp M (fun i : Fin n ↦ X i ω) - centeredCovOp M (X 0) P)` fails to be
tight (`¬ IsTightFamily P atTop ...`), refuting `‖Σ̂_XX - Σ_XX‖_OP = O_P(n^{-1/2})` without a
fourth-moment condition `E[κ(X, X)²] < ∞`. -/
theorem exists_lemma1_cov_not_sqrtN_tight_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M ℝ ℝ) (_ : TopologicalSpace.SeparableSpace M)
      (X : ℕ → Ω → ℝ),
      (∀ a b : ℝ, RKHS.kernel M a b 1 = a * b) ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      Integrable (fun ω ↦ RKHS.kernel M (X 0 ω) (X 0 ω) 1) P ∧
      ¬ Integrable (fun ω ↦ (RKHS.kernel M (X 0 ω) (X 0 ω) 1) ^ 2) P ∧
      ¬ IsTightFamily P atTop (fun (n : ℕ) ω ↦
        √(n : ℝ) • (empCenteredCovOp M (fun i : Fin n ↦ X i ω) -
          RKHS.centeredCovOp M (X 0) P)) := by
  let p_geom : unitInterval := ⟨7 / 8, by constructor <;> norm_num⟩
  have hp_val : (p_geom : ℝ) = 7 / 8 := rfl
  have hp_ne : p_geom ≠ 0 := by
    intro h; have hv : (p_geom : ℝ) = 0 := congrArg Subtype.val h; norm_num [p_geom] at hv
  let μ_base : Measure (ℕ × Bool) :=
    (geometricMeasure p_geom).prod (uniformOn (Set.univ : Set Bool))
  let P : Measure (ℕ → ℕ × Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ_base)
  let val : ℕ × Bool → ℝ := fun kb ↦ (if kb.2 then (1 : ℝ) else -1) * (2 : ℝ) ^ kb.1
  have hval_meas : Measurable val := measurable_of_countable val
  let X : ℕ → (ℕ → ℕ × Bool) → ℝ := fun i ω ↦ val (ω i)
  have hX_meas (i : ℕ) : Measurable (X i) := hval_meas.comp (measurable_pi_apply i)
  have hX_indep : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ_base) fun _ ↦ hval_meas
  have hX_ident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    { aemeasurable_fst := (hX_meas i).aemeasurable
      aemeasurable_snd := (hX_meas 0).aemeasurable
      map_eq := by
        change (P.map (val ∘ fun ω ↦ ω i)) = P.map (val ∘ fun ω ↦ ω 0)
        rw [← Measure.map_map hval_meas (measurable_pi_apply i),
          ← Measure.map_map hval_meas (measurable_pi_apply 0),
          Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  let k_mat : Matrix ℝ ℝ ℝ := Matrix.of fun a b ↦ a * b
  have hk_psd : k_mat.PosSemidef :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := id) fun a b ↦ by
      simp [k_mat, RCLike.inner_apply, mul_comm]
  obtain ⟨M, _, _, _, _, hMker⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae k_mat).out 1 4).mp hk_psd
  let e1 : M := RKHS.kerFun M 1 1
  have he1_norm : ‖e1‖ = 1 := by
    rw [RKHS.norm_kerFun_one, hMker]; simp [k_mat]
  have hker_linear (x : ℝ) : RKHS.kerFun M x 1 = x • e1 := RKHS.ext fun y ↦ by
    simp [e1, RKHS.kerFun_apply, hMker, k_mat, mul_comm]
  have he1_apply (x : ℝ) : e1 x = x := by
    rw [← RKHS.inner_kerFun_one_real M e1 x, hker_linear x, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he1_norm, one_pow, mul_one]
  have hsepM : TopologicalSpace.SeparableSpace M := by
    have hsurj : Function.Surjective (fun c : ℝ ↦ c • e1) := fun f ↦
      ⟨f 1, RKHS.ext fun x ↦ by
        rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, he1_apply,
          ← RKHS.inner_kerFun_one_real M f x, hker_linear x, real_inner_smul_right,
          RKHS.inner_kerFun_one_real M f 1, mul_comm]⟩
    exact hsurj.denseRange.separableSpace (continuous_id.smul continuous_const)
  have hval_sq (kb : ℕ × Bool) : (val kb) ^ 2 = (4 : ℝ) ^ kb.1 := by
    rcases kb with ⟨m, b⟩
    cases b <;> simp only [val, Bool.false_eq_true, ↓reduceIte, mul_pow, neg_one_sq, one_mul] <;>
      (rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num)
  have hgeom_prob (m : ℕ) : (1 - (p_geom : ℝ)) ^ m * (p_geom : ℝ) =
      (7 / 8 : ℝ) * (1 / 8 : ℝ) ^ m := by
    rw [hp_val]; ring
  have hval_sq_int_base : Integrable (fun kb ↦ (val kb) ^ 2) μ_base := by
    have hfun : (fun kb : ℕ × Bool ↦ (val kb) ^ 2) = fun kb ↦ (4 : ℝ) ^ kb.1 * 1 := by
      funext kb; rw [hval_sq, mul_one]
    rw [hfun]
    refine Integrable.mul_prod (f := fun m : ℕ ↦ (4 : ℝ) ^ m) (g := fun _ : Bool ↦ (1 : ℝ)) ?_
      (integrable_const 1)
    rw [integrable_geometricMeasure_iff hp_ne]
    have heq : (fun m : ℕ ↦ (1 - (p_geom : ℝ)) ^ m * (p_geom : ℝ) * ‖(4 : ℝ) ^ m‖) =
        fun m ↦ (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
      funext m
      rw [hgeom_prob, Real.norm_of_nonneg (by positivity), mul_assoc, ← mul_pow]
      norm_num
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval_lp2_base : MemLp val 2 μ_base := by
    rw [memLp_two_iff_integrable_sq_norm (measurable_of_countable val).aestronglyMeasurable]
    simpa using hval_sq_int_base
  have hX0_lp2 : MemLp (X 0) 2 P :=
    hval_lp2_base.comp_measurePreserving (measurePreserving_eval_infinitePi _ 0)
  have hdiag_int : Integrable (fun ω ↦ RKHS.kernel M (X 0 ω) (X 0 ω) 1) P := by
    have heq : (fun ω ↦ RKHS.kernel M (X 0 ω) (X 0 ω) 1) = fun ω ↦ (X 0 ω) ^ 2 := by
      funext ω; rw [hMker]; simp [k_mat, sq]
    rw [heq]
    exact hX0_lp2.integrable_sq
  have hnot_diag_sq : ¬ Integrable (fun ω ↦ (RKHS.kernel M (X 0 ω) (X 0 ω) 1) ^ 2) P := by
    intro hint_P
    have heq : (fun ω ↦ (RKHS.kernel M (X 0 ω) (X 0 ω) 1) ^ 2) =
        (fun kb : ℕ × Bool ↦ (val kb) ^ 4) ∘ fun ω ↦ ω 0 := by
      funext ω; simp only [Function.comp_apply, X, hMker, k_mat, Matrix.of_apply]; ring
    rw [heq] at hint_P
    have hmap0 : P.map (fun ω ↦ ω 0) = μ_base := (measurePreserving_eval_infinitePi _ 0).map_eq
    have hint : Integrable (fun kb : ℕ × Bool ↦ (val kb) ^ 4) μ_base := by
      rw [← hmap0]
      exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mpr hint_P
    have hfst : Integrable (fun m : ℕ ↦ ∫ b : Bool, (val (m, b)) ^ 4 ∂uniformOn Set.univ)
        (geometricMeasure p_geom) := hint.integral_prod_left
    have hinner (m : ℕ) : (∫ b : Bool, (val (m, b)) ^ 4 ∂uniformOn Set.univ) = (16 : ℝ) ^ m := by
      have hm4 (b : Bool) : (val (m, b)) ^ 4 = (16 : ℝ) ^ m := by
        calc (val (m, b)) ^ 4 = ((val (m, b)) ^ 2) ^ 2 := by ring
          _ = ((4 : ℝ) ^ m) ^ 2 := by rw [hval_sq]
          _ = (16 : ℝ) ^ m := by rw [← pow_mul, pow_mul']; norm_num
      simp_rw [hm4, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hinner] at hfst
    rw [integrable_geometricMeasure_iff hp_ne] at hfst
    have hterm (m : ℕ) : (1 - (p_geom : ℝ)) ^ m * (p_geom : ℝ) * ‖(16 : ℝ) ^ m‖ =
        (7 / 8 : ℝ) * (2 : ℝ) ^ m := by
      rw [hgeom_prob, Real.norm_of_nonneg (by positivity), mul_assoc, ← mul_pow]
      norm_num
    simp_rw [hterm] at hfst
    have ht := hfst.tendsto_atTop_zero
    have hge (m : ℕ) : (7 / 8 : ℝ) ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ m := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hge))
      (by norm_num)
  have hnot_tight : ¬ IsTightFamily P atTop (fun (n : ℕ) ω ↦
      √(n : ℝ) • (empCenteredCovOp M (fun i : Fin n ↦ X i ω) -
        RKHS.centeredCovOp M (X 0) P)) := by
    intro htight_cov
    have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
      have hmap0 : P.map (fun ω ↦ ω 0) = μ_base := (measurePreserving_eval_infinitePi _ 0).map_eq
      have hval_sm : AEStronglyMeasurable val (P.map (fun ω ↦ ω 0)) :=
        hmap0 ▸ (hval_lp2_base.integrable one_le_two).aestronglyMeasurable
      change ∫ ω, val (ω 0) ∂P = 0
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hval_sm, hmap0,
        integral_prod _ (hval_lp2_base.integrable one_le_two)]
      have hbool (m : ℕ) : ∫ b : Bool, val (m, b) ∂uniformOn Set.univ = 0 := by
        have hunif : (uniformOn (Set.univ : Set Bool) : Measure Bool) =
            ((2 : ℝ≥0∞)⁻¹) • Measure.count := by
          ext s _; rw [uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]; simp
        rw [hunif, integral_smul_measure, integral_count]
        simp [val]
      simp_rw [hbool, integral_zero]
    set v : ℝ := ∫ ω, (X 0 ω) ^ 2 ∂P
    have hcov_e1 : ⟪e1, RKHS.centeredCovOp M (X 0) P e1⟫_ℝ = v := by
      have hmeas_ker : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X 0 ω) 1) P := by
        simp_rw [hker_linear]
        exact (hX_meas 0).aestronglyMeasurable.smul_const e1
      rw [RKHS.inner_centeredCovOp M
        (RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas_ker hdiag_int)
        (RKHS.integrable_rankOne_kerFun_centered_self M hmeas_ker hdiag_int) e1 e1]
      simp_rw [he1_apply, hX0_mean, sub_zero, ← sq]
      rfl
    have hemp_e1 {n : ℕ} (hn : 0 < n) (ω : ℕ → ℕ × Bool) :
        ⟪e1, empCenteredCovOp M (fun i : Fin n ↦ X i ω) e1⟫_ℝ =
          (n : ℝ)⁻¹ * (∑ i : Fin n, (X i ω) ^ 2) - ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) ^ 2 := by
      rw [empCenteredCovOp_eq_uncentered_sub_rankOne M hn, sub_apply, inner_sub_right,
        smul_apply, real_inner_smul_right, sum_apply, inner_sum,
        InnerProductSpace.rankOne_apply, empFeatureMean_def]
      simp only [InnerProductSpace.rankOne_apply, hker_linear, real_inner_smul_left,
        real_inner_smul_right, sum_inner, inner_sum, real_inner_self_eq_norm_sq, he1_norm,
        one_pow, mul_one, ← sq]
    let d_cov : ℕ → (ℕ → ℕ × Bool) → ℝ := fun n ω ↦
      √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2 - v) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) ^ 2)
    have hd_tight : IsTightFamily P atTop d_cov := by
      refine htight_cov.of_norm_le_mul zero_le_one (eventually_atTop.mpr ⟨1, fun n hn ↦
        Eventually.of_forall fun ω ↦ ?_⟩)
      have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
      set A := empCenteredCovOp M (fun i : Fin n ↦ X i ω) - RKHS.centeredCovOp M (X 0) P
      have hinner_A : ⟪e1, A e1⟫_ℝ =
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2 - v) -
            ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) ^ 2 := by
        rw [sub_apply, inner_sub_right, hemp_e1 hn_pos ω, hcov_e1]; ring
      have habs_A : |⟪e1, A e1⟫_ℝ| ≤ ‖A‖ := by
        calc |⟪e1, A e1⟫_ℝ| ≤ ‖e1‖ * ‖A e1‖ := abs_real_inner_le_norm e1 (A e1)
          _ ≤ ‖e1‖ * (‖A‖ * ‖e1‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm e1) (norm_nonneg e1)
          _ = ‖A‖ := by rw [he1_norm, one_mul, mul_one]
      rw [one_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simpa only [d_cov, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)),
        ← hinner_A] using mul_le_mul_of_nonneg_left habs_A (Real.sqrt_nonneg (n : ℝ))
    let W : ℕ → (ℕ → ℕ × Bool) → ℝ := fun n ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω)
    have hW_tight : IsTightFamily P atTop W := by
      have hraw := isTightFamily_sqrt_mul_empiricalMean_sub
        (fun _ _ hij ↦ hX_indep.indepFun hij) hX_ident hX0_lp2
      refine hraw.congr' (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      simp [W, hX0_mean]
    let Q : ℕ → (ℕ → ℕ × Bool) → ℝ := fun n ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) ^ 2
    have hQ_tight : IsTightFamily P atTop Q := fun ε hε ↦ by
      obtain ⟨M₀, hM₀, hEv⟩ := hW_tight ε hε
      refine ⟨M₀ ^ 2, sq_nonneg M₀,
        (hEv.and (eventually_ge_atTop 1)).mono fun n ⟨hn_tight, hn1⟩ ↦ ?_⟩
      refine (measure_mono fun ω hω ↦ ?_).trans hn_tight
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1le : (1 : ℝ) ≤ √(n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn1)
      set s : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω
      have hQ_nonneg : 0 ≤ Q n ω := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg s)
      have hQ_le_W2 : ‖Q n ω‖ ≤ ‖W n ω‖ ^ 2 := by
        rw [Real.norm_of_nonneg hQ_nonneg, Real.norm_eq_abs, sq_abs]
        calc √(n : ℝ) * s ^ 2 = 1 * (√(n : ℝ) * s ^ 2) := (one_mul _).symm
          _ ≤ √(n : ℝ) * (√(n : ℝ) * s ^ 2) :=
              mul_le_mul_of_nonneg_right h1le hQ_nonneg
          _ = (W n ω) ^ 2 := by simp only [W]; ring
      nlinarith [norm_nonneg (W n ω)]
    let f : ℕ → (ℕ → ℕ × Bool) → ℝ :=
      fun n ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2 - v)
    have hf_tight : IsTightFamily P atTop f := by
      refine (hd_tight.add hQ_tight).congr'
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      dsimp only [d_cov, Q, f]; ring
    have hg_tight := isTightFamily_prod_diff hf_tight
    obtain ⟨M_bnd, hM_bnd, hEv_g⟩ := hg_tight (1 / 100) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv_g
    let r : ℕ := max N₀ (Nat.ceil (M_bnd ^ 2))
    let n : ℕ := 8 ^ r
    have hn_ge_N₀ : N₀ ≤ n := by
      have hr_lt : r < 8 ^ r := Nat.lt_pow_self (by norm_num : 1 < 8)
      exact (le_max_left _ _).trans hr_lt.le
    have hg_bound : (P.prod P) {p | M_bnd < ‖f n p.1 - f n p.2‖} ≤ ENNReal.ofReal (1 / 100) :=
      hN₀ n hn_ge_N₀
    let T : ℝ := 2 * (4 : ℝ) ^ r
    have hn_pos_real : (0 : ℝ) < n := by simp [n]
    have hM_lt_T : M_bnd < T * (√(n : ℝ) * (n : ℝ)⁻¹) := by
      have hsq_eq : (T * (√(n : ℝ) * (n : ℝ)⁻¹)) ^ 2 = 4 * (2 : ℝ) ^ r := by
        have hn_cast : (n : ℝ) = (8 : ℝ) ^ r := by simp [n]
        calc (T * (√(n : ℝ) * (n : ℝ)⁻¹)) ^ 2
            = T ^ 2 * (√(n : ℝ)) ^ 2 * ((n : ℝ)⁻¹) ^ 2 := by ring
          _ = (2 * (4 : ℝ) ^ r) ^ 2 * (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
              rw [Real.sq_sqrt hn_pos_real.le]
          _ = 4 * ((4 : ℝ) ^ r) ^ 2 * (n : ℝ)⁻¹ := by
              field_simp [hn_pos_real.ne']; ring
          _ = 4 * ((2 : ℝ) ^ r * (8 : ℝ) ^ r) * ((8 : ℝ) ^ r)⁻¹ := by
              rw [hn_cast, ← pow_mul, mul_comm r 2, pow_mul,
                show (4 : ℝ) ^ 2 = 2 * 8 by norm_num, mul_pow]
          _ = 4 * (2 : ℝ) ^ r := by
              have h8 : (8 : ℝ) ^ r ≠ 0 := by positivity
              field_simp [h8]
      have hr_lt_pow : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_two_pow_self
      have hceil_le : M_bnd ^ 2 ≤ (r : ℝ) :=
        (Nat.le_ceil (M_bnd ^ 2)).trans (Nat.cast_le.mpr (le_max_right _ _))
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hprod_nonneg : 0 ≤ T * (√(n : ℝ) * (n : ℝ)⁻¹) := by positivity
      nlinarith
    have hγ_eq : μ_base.map Prod.fst = geometricMeasure p_geom := by
      simpa [μ_base, Measure.fst] using
        Measure.fst_prod (μ := geometricMeasure p_geom) (ν := uniformOn (Set.univ : Set Bool))
    let ν := Measure.pi fun _ : Fin n ↦ (geometricMeasure p_geom).prod (geometricMeasure p_geom)
    have hmp : MeasurePreserving
        (fun (p : (ℕ → ℕ × Bool) × (ℕ → ℕ × Bool)) (i : Fin n) ↦ ((p.1 i).1, (p.2 i).1))
        (P.prod P) ν := by
      simpa only [P, hγ_eq] using pushforward_prod_infinitePi_fst μ_base n
    let d_fin : Fin n → (Fin n → ℕ × ℕ) → ℝ := fun i w ↦ (4 : ℝ) ^ (w i).1 - (4 : ℝ) ^ (w i).2
    have hsum_tail : ν {w | T < |∑ i : Fin n, d_fin i w|} ≤ ENNReal.ofReal (1 / 100) := by
      rw [← hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
      refine (measure_mono fun p hp ↦ ?_).trans hg_bound
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
      have hg_eq : f n p.1 - f n p.2 =
          (√(n : ℝ) * (n : ℝ)⁻¹) * ∑ i : Fin n, d_fin i (fun j ↦ ((p.1 j).1, (p.2 j).1)) := by
        have hterm (i : Fin n) : (X i p.1) ^ 2 - (X i p.2) ^ 2 =
            d_fin i (fun j ↦ ((p.1 j).1, (p.2 j).1)) := by
          simp only [X, hval_sq, d_fin]
        simp only [f, ← sub_mul, mul_comm √(n : ℝ), sub_sub_sub_cancel_right]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [hterm]
        ring
      rw [hg_eq, Real.norm_eq_abs, abs_mul,
        abs_of_pos (mul_pos (Real.sqrt_pos.mpr hn_pos_real) (inv_pos.mpr hn_pos_real))]
      calc M_bnd < T * (√(n : ℝ) * (n : ℝ)⁻¹) := hM_lt_T
        _ < (√(n : ℝ) * (n : ℝ)⁻¹) * |∑ i : Fin n, d_fin i (fun j ↦ ((p.1 j).1, (p.2 j).1))| := by
            nlinarith [mul_pos (Real.sqrt_pos.mpr hn_pos_real) (inv_pos.mpr hn_pos_real)]
    have hmax_le : ν {w | ∃ k : Fin n, T < |d_fin k w|} ≤ ENNReal.ofReal (2 / 100) := by
      calc ν {w | ∃ k : Fin n, T < |d_fin k w|}
          ≤ 2 * ν {w | T < |∑ i : Fin n, d_fin i w|} :=
            finite_symmetric_levy_ineq (geometricMeasure p_geom) n T
        _ ≤ 2 * ENNReal.ofReal (1 / 100) := mul_le_mul_right hsum_tail 2
        _ = ENNReal.ofReal (2 / 100) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    have hatom_sub : {w : Fin n → ℕ × ℕ | ∃ k : Fin n, w k = (r + 1, 0)} ⊆
        {w | ∃ k : Fin n, T < |d_fin k w|} := by
      rintro w ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [d_fin, hk, pow_zero, pow_succ']
      have h4r : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hpos : 0 ≤ 4 * (4 : ℝ) ^ r - 1 := by linarith
      rw [abs_of_nonneg hpos]
      dsimp only [T]
      linarith
    have hlow : ENNReal.ofReal (49 / 1024) ≤ ENNReal.ofReal (2 / 100) :=
      (measure_pi_exists_eq_pair_ge hp_val r).trans ((measure_mono hatom_sub).trans hmax_le)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2 / 100)).mp hlow
    norm_num at hreal
  exact ⟨ℕ → ℕ × Bool, inferInstance, P, inferInstance, M, inferInstance, inferInstance,
    inferInstance, inferInstance, hsepM, X, hMker, hX_meas, hX_indep, hX_ident, hdiag_int,
    hnot_diag_sq, hnot_tight⟩

end Erratum2

end Papers.arxiv_2310_07817
