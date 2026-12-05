module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.ArrivalObservables
public import Papers.arxiv_2307_03732.AuxiliaryFunctions

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Independence.Integration

/-!
# Vertex-Count Chernoff Bounds and Arrival-Time Concentration

Formalizes multiplicative Chernoff tail bounds for `vertexCount f t`, constant-step arrival-time
tail bounds, almost-sure positivity and two-sided concentration of `arrivalTimeNat f i` around
`expectedVertexInv f i` with quadratic-in-$\delta$ rate, and a fourth-moment disproof of the
linear-in-$\delta$ exponent in `arXiv:2307.03732v1`.

## Source correspondence & errata

Corresponds to `{edgesghat,large_cliques}.tex`
(`arXiv:2307.03732v1`): `\label{lemma:tauibound}`, `\label{eq:tauiconc}`, `\label{eq:taulower}`,
`\label{eq:num_vertices_chernoff}`, and `\label{eq:bounddeltatauk}`. In `edgesghat.tex`
(Lemma 7.1, lines 28–74), line 65 omits the square on the relative deviation in the Chernoff
bound, yielding a linear factor $\delta i$ rather than $\min(\delta^2, 1)\, i$; Section 3 refutes
the $\delta i$ rate on $f(s) = (\max(s, 0) + 1)^{-1/2}$ for $\delta \in (0, 1)$, and Section 2
proves the sharp repair.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology Asymptotics

/-! ### 1. Multiplicative Chernoff Bounds for `vertexCount` and Constant-Step Arrival Times -/

private noncomputable def vertexStepRV (f : ℝ → ℝ) (s : ℕ) (ω : PASample) : ℝ :=
  if s = 1 then 1 else if coinU s ω ≤ f (s : ℝ) then 1 else 0

private lemma measurable_vertexStepRV (f : ℝ → ℝ) (s : ℕ) : Measurable (vertexStepRV f s) :=
  Measurable.ite (by by_cases hs : s = 1 <;> simp [hs]) measurable_const <|
    Measurable.ite ((measurable_coinU s) measurableSet_Iic) measurable_const measurable_const

private lemma iIndepFun_vertexStepRV (f : ℝ → ℝ) : iIndepFun (vertexStepRV f) paMeasure :=
  iIndepFun_paMeasure_step.comp
    (fun s (x : StepSample) ↦ if s = 1 then 1 else if x 0 ≤ f (s : ℝ) then 1 else 0) fun s ↦
      Measurable.ite (by by_cases hs : s = 1 <;> simp [hs]) measurable_const <|
        Measurable.ite ((measurable_pi_apply 0) measurableSet_Iic) measurable_const measurable_const

private lemma vertexStepRV_mem_Icc (f : ℝ → ℝ) (s : ℕ) (ω : PASample) :
    vertexStepRV f s ω ∈ Icc (0 : ℝ) 1 := by dsimp only [vertexStepRV]; split_ifs <;> norm_num

private lemma Icc_one_eq_insert {t : ℕ} (ht : 1 ≤ t) : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) :=
  Finset.ext fun _ ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_vertexStepRV_eq (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : PASample) :
    ∑ s ∈ Finset.Icc 1 t, vertexStepRV f s ω = (vertexCount f t ω : ℝ) := by
  rw [Icc_one_eq_insert ht, Finset.sum_insert (by simp),
    show vertexStepRV f 1 ω = 1 by simp [vertexStepRV], vertexCount_eq_one_add_sum,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun s hs ↦ by
    have := (Finset.mem_Icc.mp hs).1; dsimp only [vertexStepRV]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; split_ifs <;> simp)

private lemma integral_vertexStepRV {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {s : ℕ} (hs : 2 ≤ s) :
    ∫ ω, vertexStepRV f s ω ∂paMeasure = f (s : ℝ) := by
  rw [show vertexStepRV f s = {ω : PASample | coinU s ω ≤ f (s : ℝ)}.indicator 1 from funext
      fun ω ↦ by by_cases h : coinU s ω ≤ f (s : ℝ) <;>
        simp [vertexStepRV, show s ≠ 1 by omega, h],
    integral_indicator_one (s := {ω : PASample | coinU s ω ≤ f (s : ℝ)})
      (measurable_coinU s measurableSet_Iic),
    paMeasure_real_coinU_le (hf (s : ℝ) (by exact_mod_cast Nat.zero_lt_two.trans_le hs))]

private lemma sum_integral_vertexStepRV {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {t : ℕ} (ht : 1 ≤ t) :
    (∑ s ∈ Finset.Icc 1 t, ∫ ω, vertexStepRV f s ω ∂paMeasure) = expectedVertexSum f (t : ℝ) := by
  rw [Icc_one_eq_insert ht, Finset.sum_insert (by simp), expectedVertexSum_natCast f ht,
    show vertexStepRV f 1 = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [vertexStepRV],
    integral_const, probReal_univ, one_smul]
  exact congrArg (1 + ·)
    (Finset.sum_congr rfl fun s hs ↦ integral_vertexStepRV hf (Finset.mem_Icc.mp hs).1)

private lemma expectedVertexSum_le_natCast {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {n : ℕ}
    (hn : 1 ≤ n) : expectedVertexSum f (n : ℝ) ≤ n := by
  rw [expectedVertexSum_natCast f hn]
  have hle := Finset.sum_le_sum fun s (hs : s ∈ Finset.Icc 2 n) ↦
    hf.le_one (Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1))
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    show n + 1 - 2 = n - 1 by omega, Nat.cast_sub hn, Nat.cast_one] at hle; linarith

private lemma vertexCount_lt_of_lt_arrivalTimeNat {f : ℝ → ℝ} {i n : ℕ} (hi : 1 ≤ i)
    (hn : 1 ≤ n) {ω : PASample} (h : n < arrivalTimeNat f i ω) : vertexCount f n ω < i := by
  by_contra hle; have := ((arrivalTimeNat_le_iff f hi hn ω).mpr (not_lt.mp hle)).2; omega

/-- Upper-tail multiplicative Chernoff bound for `vertexCount f t` (`1 ≤ t`, `0 ≤ η`). -/
theorem paMeasure_real_vertexCount_ge_one_add_mul_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {t : ℕ}
    (ht : 1 ≤ t) {η : ℝ} (hη : 0 ≤ η) :
    paMeasure.real {ω | (1 + η) * expectedVertexSum f (t : ℝ) ≤ (vertexCount f t ω : ℝ)} ≤
      Real.exp (-expectedVertexSum f (t : ℝ) * η ^ 2 / (2 + 2 * η / 3)) := by
  simpa only [sum_integral_vertexStepRV hf ht, sum_vertexStepRV_eq f ht] using
    (iIndepFun_vertexStepRV f).measureReal_sum_ge_one_add_mul_le_exp (s := Finset.Icc 1 t)
      (fun s _ ↦ (measurable_vertexStepRV f s).aemeasurable)
      (fun s _ ↦ Eventually.of_forall (vertexStepRV_mem_Icc f s)) hη

/-- Lower-tail multiplicative Chernoff bound for `vertexCount f t` (`1 ≤ t`, `0 ≤ η`). -/
theorem paMeasure_real_vertexCount_le_one_sub_mul_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {t : ℕ}
    (ht : 1 ≤ t) {η : ℝ} (hη : 0 ≤ η) :
    paMeasure.real {ω | (vertexCount f t ω : ℝ) ≤ (1 - η) * expectedVertexSum f (t : ℝ)} ≤
      Real.exp (-expectedVertexSum f (t : ℝ) * η ^ 2 / 2) := by
  simpa only [sum_integral_vertexStepRV hf ht, sum_vertexStepRV_eq f ht] using
    (iIndepFun_vertexStepRV f).measureReal_sum_le_one_sub_mul_le_exp (s := Finset.Icc 1 t)
      (fun s _ ↦ (measurable_vertexStepRV f s).aemeasurable)
      (fun s _ ↦ Eventually.of_forall (vertexStepRV_mem_Icc f s)) hη

/-- Doubling upper-tail Chernoff bound `ℙ(|G_t(f)| > 2 F(t)) ≤ exp(-F(t) / 3)` for `1 ≤ t`. -/
theorem paMeasure_real_vertexCount_gt_two_mul_expectedVertexSum {f : ℝ → ℝ} (hf : IsEdgeStepFun f)
    {t : ℕ} (ht : 1 ≤ t) :
    paMeasure.real {ω | 2 * expectedVertexSum f (t : ℝ) < (vertexCount f t ω : ℝ)} ≤
      Real.exp (-expectedVertexSum f (t : ℝ) / 3) := by
  have hF_nn : 0 ≤ expectedVertexSum f (t : ℝ) := zero_le_one.trans
    (expectedVertexSum_one f ▸ hf.monotone_expectedVertexSum (by exact_mod_cast ht : (1 : ℝ) ≤ t))
  exact (measureReal_mono fun _ hω ↦ by simp only [mem_ofPred_eq] at hω ⊢; linarith).trans
    ((paMeasure_real_vertexCount_ge_one_add_mul_le hf ht zero_le_one).trans
      (Real.exp_le_exp.mpr (by norm_num; linarith)))

/-- Polynomial bounds on `expectedVertexSum f (t : ℝ)` for `IsRVEdgeStep f γ` (`γ < 1`). -/
theorem IsRVEdgeStep.exists_expectedVertexSum_rpow_bounds {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      c * (t : ℝ) ^ (1 - γ - ε) ≤ expectedVertexSum f (t : ℝ) ∧
        expectedVertexSum f (t : ℝ) ≤ C * (t : ℝ) ^ (1 - γ + ε) := by
  let β := 1 - γ
  have hL := Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
    (hf.isRegularlyVarying_expectedVertexSum hγ1)
  have hLm : Measurable (fun x : ℝ ↦ x ^ (-β) * expectedVertexSum f x) :=
    (measurable_id.pow_const (-β)).mul (measurable_expectedVertexSum f)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and
    (((hL.tendsto_rpow_mul_atTop hLm hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp <| (eventually_ge_atTop 1).and
    (((hL.tendsto_rpow_neg_mul_nhds_zero hLm hε).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds zero_lt_one))
  have hT₁p : (0 : ℝ) < T₁ := by exact_mod_cast (hT₁ T₁ le_rfl).1
  refine ⟨min 1 ((T₁ : ℝ) ^ (-(β - ε))), lt_min zero_lt_one (Real.rpow_pos_of_pos hT₁p _),
    max 1 (T₂ : ℝ), by positivity, fun t ht ↦ ?_⟩
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨?_, ?_⟩
  · rcases le_or_gt t T₁ with hle | hgt
    · refine le_trans ?_ (expectedVertexSum_one f ▸
        hf.1.1.monotone_expectedVertexSum (by exact_mod_cast ht : (1 : ℝ) ≤ t))
      by_cases hexp : β - ε ≤ 0
      · exact (mul_le_of_le_one_left (Real.rpow_nonneg htp.le _) (min_le_left _ _)).trans
          (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ht) hexp)
      · exact (mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow htp.le (Nat.cast_le.mpr hle)
          (not_le.mp hexp).le) (Real.rpow_nonneg htp.le _) (by positivity)).trans_eq
          (by rw [← Real.rpow_add hT₁p, neg_add_cancel, Real.rpow_zero])
    · have hm := mul_le_mul_of_nonneg_left (hT₁ t hgt.le).2 (Real.rpow_nonneg htp.le (β - ε))
      rw [Function.comp_apply, mul_one, ← mul_assoc, ← mul_assoc, ← Real.rpow_add htp,
        ← Real.rpow_add htp, show β - ε + ε + -β = 0 by ring, Real.rpow_zero, one_mul] at hm
      exact (mul_le_of_le_one_left (Real.rpow_nonneg htp.le _) (min_le_left _ _)).trans hm
  · rcases le_or_gt t T₂ with hle | hgt
    · refine (expectedVertexSum_le_natCast hf.1.1 ht).trans ((Nat.cast_le.mpr hle).trans ?_)
      simpa using mul_le_mul (le_max_right 1 (T₂ : ℝ)) (Real.one_le_rpow (by exact_mod_cast ht)
        (by linarith [sub_pos.mpr hγ1] : 0 ≤ β + ε)) zero_le_one (by positivity)
    · have hm := mul_le_mul_of_nonneg_left (hT₂ t hgt.le).2.le (Real.rpow_nonneg htp.le (β + ε))
      rw [Function.comp_apply, mul_one, ← mul_assoc, ← mul_assoc, ← Real.rpow_add htp,
        ← Real.rpow_add htp, show β + ε + -ε + -β = 0 by ring, Real.rpow_zero, one_mul] at hm
      exact hm.trans (le_mul_of_one_le_left (Real.rpow_nonneg htp.le _) (le_max_left _ _))

/-- Polynomial Chernoff bound `ℙ(|G_t(f)| > C t^{1 - γ + ε}) ≤ exp(-c t^{(1 - γ) / 2})`. -/
theorem exists_paMeasure_real_vertexCount_gt_rpow_le {f : ℝ → ℝ} {γ : ℝ}
    (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ c > 0, ∀ t : ℕ, 1 ≤ t →
      paMeasure.real {ω | C * (t : ℝ) ^ (1 - γ + ε) < (vertexCount f t ω : ℝ)} ≤
        Real.exp (-c * (t : ℝ) ^ ((1 - γ) / 2)) := by
  obtain ⟨_, _, C₀, _, hup⟩ := hf.exists_expectedVertexSum_rpow_bounds hγ1 hε
  obtain ⟨c₀, _, _, _, hlow⟩ :=
    hf.exists_expectedVertexSum_rpow_bounds hγ1 (half_pos (sub_pos.mpr hγ1))
  refine ⟨2 * C₀, by positivity, c₀ / 3, by positivity, fun t ht ↦ ?_⟩
  have hF := (hlow t ht).1; rw [show 1 - γ - (1 - γ) / 2 = (1 - γ) / 2 by ring] at hF
  exact (measureReal_mono fun _ hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢; linarith [(hup t ht).2]).trans
    ((paMeasure_real_vertexCount_gt_two_mul_expectedVertexSum hf.1.1 ht).trans
      (Real.exp_le_exp.mpr (by linarith)))

/-- Exact closed form `expectedVertexSum (fun _ ↦ p) n = 1 + p * (n - 1)` for `1 ≤ n`. -/
theorem expectedVertexSum_const (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    expectedVertexSum (fun _ ↦ p) (n : ℝ) = 1 + p * ((n : ℝ) - 1) := by
  rw [expectedVertexSum_natCast _ hn]; simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show n + 1 - 2 = n - 1 by omega, Nat.cast_sub hn, Nat.cast_one, mul_comm]

/-- Constant-step arrival-time upper tail `ℙ(τ_k(p) > n) ≤ exp(-p n / 8)` for `p ∈ (0, 1)`,
`1 ≤ k`, `1 ≤ n`, and `2 k ≤ p n`. -/
theorem paMeasure_real_arrivalTimeNat_const_gt_le_exp_mul {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hkn : 2 * (k : ℝ) ≤ p * (n : ℝ)) :
    paMeasure.real {ω | n < arrivalTimeNat (fun _ ↦ p) k ω} ≤ Real.exp (-p * (n : ℝ) / 8) := by
  have hF_ge : p * (n : ℝ) ≤ expectedVertexSum (fun _ ↦ p) (n : ℝ) := by
    rw [expectedVertexSum_const p hn]; linarith [hp.2]
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    ((paMeasure_real_vertexCount_le_one_sub_mul_le (isEdgeStepFun_const ⟨hp.1.le, hp.2.le⟩) hn
      (η := 1 / 2) (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith)))
  simp only [mem_ofPred_eq] at hω ⊢
  linarith [(Nat.cast_le.mpr (vertexCount_lt_of_lt_arrivalTimeNat hk hn hω).le :
    (vertexCount _ n ω : ℝ) ≤ k)]

/-- Constant-step arrival-time upper tail `ℙ(τ_k(p) > ⌈(2 / p) k⌉₊) ≤ exp(-k / 4)`. -/
theorem paMeasure_real_arrivalTimeNat_const_gt_ceil_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    paMeasure.real {ω | ⌈(2 / p) * (k : ℝ)⌉₊ < arrivalTimeNat (fun _ ↦ p) k ω} ≤
      Real.exp (-(k : ℝ) / 4) := by
  have hn1 : 1 ≤ ⌈(2 / p) * (k : ℝ)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := hp.1; positivity)).ne'
  have hkn : 2 * (k : ℝ) ≤ p * (⌈(2 / p) * (k : ℝ)⌉₊ : ℝ) :=
    (show 2 * (k : ℝ) = p * (2 / p * (k : ℝ)) by field_simp [hp.1.ne']).trans_le
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hp.1.le)
  exact (paMeasure_real_arrivalTimeNat_const_gt_le_exp_mul hp hk hn1 hkn).trans
    (Real.exp_le_exp.mpr (by linarith))

/-! ### 2. Almost-Sure Finiteness and Concentration of Arrival Stopping Times -/

/-- Borel measurability of `arrivalTimeNat f i` on `PASample` for every `f` and `i`. -/
theorem measurable_arrivalTimeNat (f : ℝ → ℝ) (i : ℕ) : Measurable (arrivalTimeNat f i) := by
  have hs (k : ℕ) : MeasurableSet {ω : PASample | arrivalTimeNat f i ω = k + 1} :=
    paFiltration.le (k + 1) _ (measurableSet_arrivalTimeNat_eq f i (Nat.succ_pos k))
  intro S _; rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion (Set.to_countable S) fun n _ ↦ ?_
  rcases n with _ | k
  · rw [show arrivalTimeNat f i ⁻¹' {0} = (⋃ k, {ω | arrivalTimeNat f i ω = k + 1})ᶜ by
      ext ω; cases h : arrivalTimeNat f i ω <;> simp [h]]; exact (MeasurableSet.iUnion hs).compl
  · exact hs k

private lemma measurableSet_arrivalTimeNat_Icc (f : ℝ → ℝ) (i : ℕ) (a b : ℝ) :
    MeasurableSet {ω : PASample |
      a ≤ (arrivalTimeNat f i ω : ℝ) ∧ (arrivalTimeNat f i ω : ℝ) ≤ b} :=
  ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_arrivalTimeNat f i))
    measurableSet_Icc

/-- If `IsEdgeStepFun f` and `expectedVertexSum f` diverges, `{ω | arrivalTimeNat f i ω = 0}`
is `paMeasure`-null for every `1 ≤ i`. -/
theorem paMeasure_arrivalTimeNat_eq_zero_of_tendsto_expectedVertexSum {f : ℝ → ℝ}
    (hf : IsEdgeStepFun f) (htop : Tendsto (expectedVertexSum f) atTop atTop) {i : ℕ}
    (hi : 1 ≤ i) : paMeasure {ω | arrivalTimeNat f i ω = 0} = 0 := by
  let A := {ω : PASample | arrivalTimeNat f i ω = 0}
  have hFn := htop.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ t : ℕ in atTop,
      paMeasure.real A ≤ Real.exp (-expectedVertexSum f (t : ℝ) / 8) := by
    filter_upwards [eventually_ge_atTop 1, hFn.eventually_ge_atTop (2 * (i : ℝ))] with t ht hFt
    dsimp only [Function.comp_apply] at hFt
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((paMeasure_real_vertexCount_le_one_sub_mul_le hf ht (η := 1 / 2) (by norm_num)).trans
        (Real.exp_le_exp.mpr (by linarith)))
    simp only [A, mem_ofPred_eq] at hω ⊢
    have hnot : ¬ i ≤ vertexCount f t ω := fun hle ↦ by
      have := ((arrivalTimeNat_le_iff f hi ht ω).mpr hle).1; omega
    linarith [(Nat.cast_le.mpr (Nat.le_of_lt (not_le.mp hnot)) : (vertexCount _ t ω : ℝ) ≤ i)]
  have h0 : paMeasure.real A = 0 := le_antisymm (ge_of_tendsto (Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hFn).atBot_div_const (by norm_num))) hbound) measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (measure_ne_top paMeasure A)

private lemma ae_one_le_of_eq_zero {f : ℝ → ℝ} {i : ℕ}
    (h : paMeasure {ω | arrivalTimeNat f i ω = 0} = 0) :
    ∀ᵐ ω ∂paMeasure, 1 ≤ arrivalTimeNat f i ω := by
  rw [ae_iff]; convert h using 2; ext ω; simp only [mem_ofPred_eq]; omega

/-- Under `p ∈ (0, 1)`, `{ω | arrivalTimeNat (fun _ ↦ p) i ω = 0}` is null for `1 ≤ i`. -/
theorem paMeasure_arrivalTimeNat_const_eq_zero {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {i : ℕ}
    (hi : 1 ≤ i) : paMeasure {ω | arrivalTimeNat (fun _ ↦ p) i ω = 0} = 0 := by
  refine paMeasure_arrivalTimeNat_eq_zero_of_tendsto_expectedVertexSum
    (isEdgeStepFun_const ⟨hp.1.le, hp.2.le⟩) (tendsto_atTop_atTop.mpr fun M ↦
      ⟨max 2 ((max M 0 + 2) / p), fun r hr ↦ ?_⟩) hi
  have hr1 : 1 ≤ r := by linarith [(le_max_left 2 ((max M 0 + 2) / p)).trans hr]
  have hpr : max M 0 + 2 ≤ r * p := (div_le_iff₀ hp.1).mp ((le_max_right _ _).trans hr)
  rw [expectedVertexSum_eq_floor _ hr1,
    expectedVertexSum_const p (Nat.le_floor (by exact_mod_cast hr1))]
  nlinarith [Nat.lt_floor_add_one r, hp.1, hp.2, le_max_left M 0]

/-- Almost surely under `paMeasure`, `1 ≤ arrivalTimeNat (fun _ ↦ p) i ω` (`p ∈ (0, 1)`). -/
theorem ae_one_le_arrivalTimeNat_const {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ ω ∂paMeasure, 1 ≤ arrivalTimeNat (fun _ ↦ p) i ω :=
  ae_one_le_of_eq_zero (paMeasure_arrivalTimeNat_const_eq_zero hp hi)

/-- For `IsRVEdgeStep f γ` (`γ < 1`) and `1 ≤ i`, `{ω | arrivalTimeNat f i ω = 0}` is null. -/
theorem paMeasure_arrivalTimeNat_eq_zero {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) {i : ℕ} (hi : 1 ≤ i) : paMeasure {ω | arrivalTimeNat f i ω = 0} = 0 :=
  paMeasure_arrivalTimeNat_eq_zero_of_tendsto_expectedVertexSum hf.1.1
    (((Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (hf.isRegularlyVarying_expectedVertexSum hγ1)).tendsto_rpow_mul_atTop
      ((measurable_id.pow_const (-(1 - γ))).mul (measurable_expectedVertexSum f))
      (sub_pos.mpr hγ1)).congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ by
        rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]) hi

/-- For `IsRVEdgeStep f γ` (`γ < 1`) and `1 ≤ i`, `1 ≤ arrivalTimeNat f i ω` holds a.e. -/
theorem ae_one_le_arrivalTimeNat {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1)
    {i : ℕ} (hi : 1 ≤ i) : ∀ᵐ ω ∂paMeasure, 1 ≤ arrivalTimeNat f i ω :=
  ae_one_le_of_eq_zero (paMeasure_arrivalTimeNat_eq_zero hf hγ1 hi)

private lemma expectedVertexSum_sub_eq (f : ℝ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    expectedVertexSum f (b : ℝ) - expectedVertexSum f (a : ℝ) =
      ∑ s ∈ Finset.Icc (a + 1) b, f (s : ℝ) := by
  rw [expectedVertexSum_natCast f (ha.trans hab), expectedVertexSum_natCast f ha,
    show Finset.Icc 2 b = Finset.Icc 2 a ∪ Finset.Icc (a + 1) b by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      have := (Finset.mem_Icc.mp hs₁).2; have := (Finset.mem_Icc.mp hs₂).1; omega)]; ring

private lemma expectedVertexSum_double_le {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    {N : ℕ} (hN1 : 1 ≤ N) :
    expectedVertexSum f ((2 * N : ℕ) : ℝ) ≤ 2 * expectedVertexSum f (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hs1 : ∑ s ∈ Finset.Icc (N + 1) (2 * N), f (s : ℝ) ≤
      ∑ _s ∈ Finset.Icc (N + 1) (2 * N), f (N : ℝ) := Finset.sum_le_sum fun s hs ↦ hf.1.2.1
    (mem_Ioi.mpr hN_pos) (mem_Ioi.mpr (Nat.cast_pos.mpr ((Nat.succ_pos N).trans_le
      (Finset.mem_Icc.mp hs).1))) (Nat.cast_le.mpr (Nat.le_of_succ_le (Finset.mem_Icc.mp hs).1))
  have hs2 : ∑ _s ∈ Finset.Icc 2 N, f (N : ℝ) ≤ ∑ s ∈ Finset.Icc 2 N, f (s : ℝ) :=
    Finset.sum_le_sum fun s hs ↦ hf.1.2.1
      (mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1)))
      (mem_Ioi.mpr hN_pos) (Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2)
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show 2 * N + 1 - (N + 1) = N by omega,
    show N + 1 - 2 = N - 1 by omega, Nat.cast_sub hN1, Nat.cast_one] at hs1 hs2
  linarith [hf.1.1.le_one hN_pos, expectedVertexSum_sub_eq f hN1 (by omega : N ≤ 2 * N),
    expectedVertexSum_natCast f hN1]

private noncomputable def rateConst (i₀ : ℕ) (K c : ℝ) : ℝ :=
  min (min 1 c) (min (1 / (max (i₀ : ℝ) K + 1)) (Real.exp (-1)))

private lemma rateConst_pos (i₀ : ℕ) {K c : ℝ} (hc : 0 < c) : 0 < rateConst i₀ K c :=
  have : 0 ≤ max (i₀ : ℝ) K := le_trans (Nat.cast_nonneg i₀) (le_max_left _ _)
  lt_min (lt_min zero_lt_one hc) (lt_min (by positivity) (Real.exp_pos _))

private lemma one_le_rateConst_bound {γ δ K c : ℝ} {i i₀ N : ℕ} (hc : 0 < c) (hγ0 : 0 < 1 - γ)
    (hγ1 : 1 - γ ≤ 1) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hiN : i ≤ N) (hsmall : i < i₀ ∨ δ * (N : ℝ) < K) :
    1 ≤ (rateConst i₀ K c)⁻¹ * Real.exp (-rateConst i₀ K c * (1 - γ) * δ ^ 2 * (i : ℝ)) := by
  let C := rateConst i₀ K c; have hC : 0 < C := rateConst_pos i₀ hc
  have hB : 0 ≤ max (i₀ : ℝ) K := le_trans (Nat.cast_nonneg i₀) (le_max_left _ _)
  have hXB : (1 - γ) * δ ^ 2 * (i : ℝ) ≤ max (i₀ : ℝ) K := by
    have hfac : (1 - γ) * δ ^ 2 * (i : ℝ) ≤ δ ^ 2 * (i : ℝ) :=
      by linarith [mul_le_of_le_one_left (mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg i)) hγ1]
    rcases hsmall with hi_lt | hδN_lt
    · exact hfac.trans ((mul_le_of_le_one_left (Nat.cast_nonneg i)
        (by nlinarith [hδ.1, hδ.2])).trans ((Nat.cast_le.mpr hi_lt.le).trans (le_max_left _ _)))
    · exact hfac.trans (((mul_le_mul (by nlinarith [hδ.1, hδ.2] : δ ^ 2 ≤ δ)
        (Nat.cast_le.mpr hiN) (Nat.cast_nonneg i) hδ.1.le).trans hδN_lt.le).trans
        (le_max_right _ _))
  have hCX : C * ((1 - γ) * δ ^ 2 * (i : ℝ)) ≤ 1 :=
    (mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) hXB
      (mul_nonneg (mul_nonneg hγ0.le (sq_nonneg δ)) (Nat.cast_nonneg i)) (by positivity)).trans
      (by rw [one_div_mul_eq_div]; exact (div_le_one (by linarith)).mpr (by linarith))
  simpa only [C, mul_assoc] using (inv_mul_cancel₀ hC.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (((min_le_right _ _).trans (min_le_right _ _)).trans
      (Real.exp_le_exp.mpr (by linarith))) (inv_nonneg.mpr hC.le))

private lemma exp_le_rateConst_bound (i₀ : ℕ) (K : ℝ) {c R X : ℝ} (hc : 0 < c) (hX : 0 ≤ X)
    (hR : c * X ≤ R) :
    Real.exp (-R) ≤ (rateConst i₀ K c)⁻¹ * Real.exp (-rateConst i₀ K c * X) := by
  let C := rateConst i₀ K c; have hC : 0 < C := rateConst_pos i₀ hc
  have hCc : C ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  exact (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hCc hX])).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le
      ((one_le_inv₀ hC).mpr ((min_le_left _ _).trans (min_le_left _ _))))

private lemma le_expectedVertexInvNat {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1)
    (i : ℕ) : i ≤ expectedVertexInvNat f i :=
  Nat.cast_le.mp <| (hf.expectedVertexInv_natCast hγ1 i ▸
    hf.le_expectedVertexSum_expectedVertexInv hγ1 (i : ℝ)).trans
    (expectedVertexSum_le_natCast hf.1.1 (hf.one_le_expectedVertexInvNat hγ1 i))

/-- Lower-tail arrival-time concentration: `IsRVEdgeStep f γ` (`γ < 1`), `1 ≤ i`, `δ > 0`,
`ℙ(τ_i ≤ (1 - δ) F^{-1}(i)) ≤ C_f⁻¹ exp(-C_f (1 - γ) δ^2 i)`. -/
theorem exists_arrivalTimeNat_le_bound {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    ∃ C_f > 0, ∀ i : ℕ, 1 ≤ i → ∀ δ : ℝ, 0 < δ →
      paMeasure.real {ω | (arrivalTimeNat f i ω : ℝ) ≤ (1 - δ) * expectedVertexInv f (i : ℝ)} ≤
        C_f⁻¹ * Real.exp (-C_f * (1 - γ) * δ ^ 2 * (i : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨c_f, hc_f, i₀, hdiff⟩ := hf.exists_expectedVertexSum_diff_bounds hγ1
  let c_low := c_f ^ 2 * (1 - γ) / 2; have hc_low : 0 < c_low := by positivity
  have hC_pos : 0 < rateConst i₀ 2 c_low := rateConst_pos i₀ hc_low
  refine ⟨rateConst i₀ 2 c_low, hC_pos, fun i hi δ hδ ↦ ?_⟩
  set N := expectedVertexInvNat f i; have hN_eq := hf.expectedVertexInv_natCast hγ1 i; rw [hN_eq]
  let S_pos := {ω : PASample |
    1 ≤ arrivalTimeNat f i ω ∧ (arrivalTimeNat f i ω : ℝ) ≤ (1 - δ) * (N : ℝ)}
  have h0 : paMeasure.real {ω : PASample | arrivalTimeNat f i ω = 0} = 0 := by
    rw [measureReal_def, paMeasure_arrivalTimeNat_eq_zero hf hγ1 hi, ENNReal.toReal_zero]
  have hred : paMeasure.real {ω | (arrivalTimeNat f i ω : ℝ) ≤ (1 - δ) * (N : ℝ)} ≤
      paMeasure.real S_pos :=
    (measureReal_mono fun ω hω ↦ (Nat.eq_zero_or_pos (arrivalTimeNat f i ω)).elim Or.inl
      fun hpos ↦ Or.inr ⟨hpos, hω⟩).trans
      ((measureReal_union_le {ω : PASample | arrivalTimeNat f i ω = 0} S_pos).trans_eq
        (by rw [h0, zero_add]))
  by_cases hlt1 : (1 - δ) * (N : ℝ) < 1
  · have : S_pos = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨h1, hle⟩ ↦ by
      linarith [show (1 : ℝ) ≤ arrivalTimeNat f i ω by exact_mod_cast h1]
    rw [this, measureReal_empty] at hred
    exact hred.trans (mul_nonneg (inv_nonneg.mpr hC_pos.le) (Real.exp_pos _).le)
  · have hge1 : 1 ≤ (1 - δ) * (N : ℝ) := not_lt.mp hlt1
    have hδ1 : δ < 1 := not_le.mp fun hge ↦
      by nlinarith [show (0 : ℝ) < N by exact_mod_cast hf.one_le_expectedVertexInvNat hγ1 i]
    by_cases hsmall : i < i₀ ∨ δ * (N : ℝ) < 2
    · exact hred.trans (measureReal_le_one.trans (one_le_rateConst_bound hc_low h1γ
        (by linarith [hf.index_nonneg]) ⟨hδ, hδ1⟩ (le_expectedVertexInvNat hf hγ1 i) hsmall))
    · push Not at hsmall; obtain ⟨hi₀, hδN⟩ := hsmall
      let m := ⌊(1 - δ) * (N : ℝ)⌋₊; have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hge1)
      have hgap := (hdiff i hi₀ δ ⟨hδ, hδ1⟩ (hN_eq.symm ▸ hδN)).1
      rw [hN_eq, expectedVertexSum_eq_floor f hge1] at hgap; set μ := expectedVertexSum f (m : ℝ)
      have hμ_pos : 0 < μ := zero_lt_one.trans_le (expectedVertexSum_one f ▸
        hf.1.1.monotone_expectedVertexSum (by exact_mod_cast hm1 : (1 : ℝ) ≤ m))
      have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
      have hsub_nn : 0 ≤ (i : ℝ) - μ :=
        by linarith [hgap, show 0 ≤ c_f * (1 - γ) * δ * (i : ℝ) by positivity]
      let η := ((i : ℝ) - μ) / μ
      have hrate : c_low * ((1 - γ) * δ ^ 2 * (i : ℝ)) ≤ μ * η ^ 2 / (2 + 2 * η / 3) := by
        have hden : 0 < 2 * μ + 2 * ((i : ℝ) - μ) / 3 := by linarith
        have h23 : 2 + 2 * η / 3 ≠ 0 := by have : 0 ≤ η := div_nonneg hsub_nn hμ_pos.le; linarith
        rw [show μ * η ^ 2 / (2 + 2 * η / 3) = ((i : ℝ) - μ) ^ 2 / (2 * μ + 2 * ((i : ℝ) - μ) / 3)
          by dsimp only [η]; field_simp [hμ_pos.ne', hden.ne', h23]]
        exact ((show c_low * ((1 - γ) * δ ^ 2 * (i : ℝ)) =
            (c_f * (1 - γ) * δ * (i : ℝ)) ^ 2 / (2 * (i : ℝ)) by
          dsimp only [c_low]; field_simp [hi_pos.ne']).trans_le (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hgap 2) (by positivity))).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith))
      refine hred.trans ((measureReal_mono (s₁ := S_pos) fun ω ⟨h1, hle⟩ ↦ ?_).trans
        ((paMeasure_real_vertexCount_ge_one_add_mul_le hf.1.1 hm1
          (div_nonneg hsub_nn hμ_pos.le)).trans ?_))
      · have hvc := Nat.cast_le (α := ℝ).mpr
          ((arrivalTimeNat_le_iff f hi hm1 ω).mp ⟨h1, (Nat.le_floor_iff (by linarith)).mpr hle⟩)
        simp only [mem_ofPred_eq]
        linarith [show (1 + η) * μ = (i : ℝ) by dsimp only [η]; field_simp [hμ_pos.ne']; ring]
      · rw [show -μ * η ^ 2 / (2 + 2 * η / 3) = -(μ * η ^ 2 / (2 + 2 * η / 3)) by ring,
          show -rateConst i₀ 2 c_low * (1 - γ) * δ ^ 2 * (i : ℝ) =
            -rateConst i₀ 2 c_low * ((1 - γ) * δ ^ 2 * (i : ℝ)) by ring]
        exact exp_le_rateConst_bound i₀ 2 hc_low (by positivity) hrate

/-- Upper-tail arrival-time concentration: `IsRVEdgeStep f γ` (`γ < 1`), `1 ≤ i`, `δ > 0`,
`ℙ((1 + δ) F^{-1}(i) ≤ τ_i) ≤ C_f⁻¹ exp(-C_f (1 - γ) min(δ^2, 1) i)`. -/
theorem exists_arrivalTimeNat_ge_bound {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ) (hγ1 : γ < 1) :
    ∃ C_f > 0, ∀ i : ℕ, 1 ≤ i → ∀ δ : ℝ, 0 < δ →
      paMeasure.real {ω | (1 + δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ)} ≤
        C_f⁻¹ * Real.exp (-C_f * (1 - γ) * min (δ ^ 2) 1 * (i : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨c_f, hc_f, i₀, hdiff⟩ := hf.exists_expectedVertexSum_diff_bounds hγ1
  let c_up := c_f ^ 2 * (1 - γ) / 32; have hc_up : 0 < c_up := by positivity
  let C₀ := rateConst i₀ 4 c_up; have hC₀_pos : 0 < C₀ := rateConst_pos i₀ hc_up
  have hIoo (i : ℕ) (hi : 1 ≤ i) (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
      paMeasure.real {ω | (1 + δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ)} ≤
        C₀⁻¹ * Real.exp (-C₀ * (1 - γ) * δ ^ 2 * (i : ℝ)) := by
    set N := expectedVertexInvNat f i; have hN_eq := hf.expectedVertexInv_natCast hγ1 i; rw [hN_eq]
    by_cases hsmall : i < i₀ ∨ δ * (N : ℝ) < 4
    · exact measureReal_le_one.trans (one_le_rateConst_bound hc_up h1γ
        (by linarith [hf.index_nonneg]) hδ (le_expectedVertexInvNat hf hγ1 i) hsmall)
    · push Not at hsmall; obtain ⟨hi₀, hδN⟩ := hsmall
      have hN1 : 1 ≤ N := hf.one_le_expectedVertexInvNat hγ1 i
      let K := ⌈(1 + δ) * (N : ℝ)⌉₊; let M := K - 1
      have hK2 : 2 ≤ K := Nat.lt_ceil.mpr (by
        have hN1r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1; rw [Nat.cast_one]; nlinarith [hδ.1])
      have hM1 : 1 ≤ M := by omega
      have hM_ge_ceil : ⌈(1 + δ / 2) * (N : ℝ)⌉₊ ≤ M := Nat.ceil_le.mpr <| by
        have hKM : (K : ℝ) = (M : ℝ) + 1 := by
          dsimp only [M]; rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
        linarith [Nat.le_ceil ((1 + δ) * (N : ℝ))]
      have hM_le_2N : M ≤ 2 * N :=
        (Nat.sub_le K 1).trans (Nat.ceil_le.mpr (by push_cast; nlinarith [hδ.2]))
      have hgap_half := (hdiff i hi₀ (δ / 2) ⟨half_pos hδ.1, by linarith [hδ.2]⟩
        (by rw [hN_eq]; linarith)).2
      rw [hN_eq] at hgap_half; set μ := expectedVertexSum f (M : ℝ)
      have hgap : c_f / 2 * (1 - γ) * δ * (i : ℝ) ≤ μ - (i : ℝ) := by
        linarith [hf.1.1.monotone_expectedVertexSum (Nat.cast_le.mpr hM_ge_ceil),
          show c_f * (1 - γ) * (δ / 2) * (i : ℝ) = c_f / 2 * (1 - γ) * δ * (i : ℝ) by ring]
      have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
      have hsub_nn : 0 ≤ μ - (i : ℝ) :=
        by linarith [hgap, show 0 ≤ c_f / 2 * (1 - γ) * δ * (i : ℝ) by have := hδ.1; positivity]
      have hμ_pos : 0 < μ := by linarith
      have hμ_le_4i : μ ≤ 4 * (i : ℝ) := by
        have hup := hN_eq ▸ hf.expectedVertexSum_expectedVertexInv_le_add_one hγ1
          (by exact_mod_cast hi : (1 : ℝ) ≤ i)
        linarith [hf.1.1.monotone_expectedVertexSum (Nat.cast_le.mpr hM_le_2N),
          expectedVertexSum_double_le hf hN1, show (1 : ℝ) ≤ i by exact_mod_cast hi]
      let η := (μ - (i : ℝ)) / μ
      have hrate : c_up * ((1 - γ) * δ ^ 2 * (i : ℝ)) ≤ μ * η ^ 2 / 2 := by
        rw [show μ * η ^ 2 / 2 = (μ - (i : ℝ)) ^ 2 / (2 * μ) by
          dsimp only [η]; field_simp [hμ_pos.ne']]
        exact ((show c_up * ((1 - γ) * δ ^ 2 * (i : ℝ)) =
            (c_f / 2 * (1 - γ) * δ * (i : ℝ)) ^ 2 / (8 * (i : ℝ)) by
          dsimp only [c_up]; field_simp [hi_pos.ne']; ring).trans_le (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by have := hδ.1; positivity) hgap 2) (by positivity))).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
      refine (measureReal_mono fun ω hω ↦ ?_).trans
        ((paMeasure_real_vertexCount_le_one_sub_mul_le hf.1.1 hM1
          (div_nonneg hsub_nn hμ_pos.le)).trans ?_)
      · simp only [mem_ofPred_eq] at hω ⊢
        have hK_le : K ≤ arrivalTimeNat f i ω := Nat.ceil_le.mpr hω
        have hvc := vertexCount_lt_of_lt_arrivalTimeNat hi hM1 (by omega : M < arrivalTimeNat f i ω)
        linarith [show (1 - η) * μ = (i : ℝ) by dsimp only [η]; field_simp [hμ_pos.ne']; ring,
          (Nat.cast_le.mpr hvc.le : (vertexCount f M ω : ℝ) ≤ i)]
      · rw [show -μ * η ^ 2 / 2 = -(μ * η ^ 2 / 2) by ring,
          show -C₀ * (1 - γ) * δ ^ 2 * (i : ℝ) = -C₀ * ((1 - γ) * δ ^ 2 * (i : ℝ)) by ring]
        exact exp_le_rateConst_bound i₀ 4 hc_up (by have := hδ.1; positivity) hrate
  have hinv4 : C₀⁻¹ ≤ (C₀ / 4)⁻¹ := by
    rw [inv_div, ← one_div]; exact div_le_div_of_nonneg_right (by norm_num) hC₀_pos.le
  refine ⟨C₀ / 4, by positivity, fun i hi δ hδ ↦ ?_⟩
  rcases lt_or_ge δ (1 / 2) with hlt | hge
  · rw [min_eq_left (by nlinarith : δ ^ 2 ≤ 1)]
    exact (hIoo i hi δ ⟨hδ, by linarith⟩).trans (mul_le_mul hinv4 (Real.exp_le_exp.mpr
      (by nlinarith [show 0 ≤ (1 - γ) * δ ^ 2 * (i : ℝ) by positivity]))
      (Real.exp_pos _).le (by positivity))
  · have hinv_nn : 0 ≤ expectedVertexInv f (i : ℝ) :=
      hf.expectedVertexInv_natCast hγ1 i ▸ Nat.cast_nonneg _
    exact (measureReal_mono fun _ hω ↦ (by simp only [mem_ofPred_eq] at hω ⊢; nlinarith :
        (1 + 1 / 2) * expectedVertexInv f (i : ℝ) ≤ _)).trans
      ((hIoo i hi (1 / 2) ⟨by norm_num, by norm_num⟩).trans (mul_le_mul hinv4 (Real.exp_le_exp.mpr
        (by nlinarith [min_le_right (δ ^ 2) 1, show 0 ≤ C₀ * (1 - γ) * (i : ℝ) by positivity]))
        (Real.exp_pos _).le (by positivity)))

/-- Two-sided arrival-time concentration: `IsRVEdgeStep f γ` (`γ < 1`), `1 ≤ i`, `δ > 0`,
`ℙ((1 - δ) F^{-1}(i) ≤ τ_i ≤ (1 + δ) F^{-1}(i)) ≥ 1 - C_f⁻¹ exp(-C_f (1 - γ) min(δ^2, 1) i)`. -/
theorem exists_arrivalTimeNat_concentration {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) :
    ∃ C_f > 0, ∀ i : ℕ, 1 ≤ i → ∀ δ : ℝ, 0 < δ →
      1 - C_f⁻¹ * Real.exp (-C_f * (1 - γ) * min (δ ^ 2) 1 * (i : ℝ)) ≤
        paMeasure.real {ω |
          (1 - δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ) ∧
            (arrivalTimeNat f i ω : ℝ) ≤ (1 + δ) * expectedVertexInv f (i : ℝ)} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨C₁, hC₁, hlow⟩ := exists_arrivalTimeNat_le_bound hf hγ1
  obtain ⟨C₂, hC₂, hhigh⟩ := exists_arrivalTimeNat_ge_bound hf hγ1
  let c₀ := min C₁ C₂; have hc₀ : 0 < c₀ := lt_min hC₁ hC₂; let C_f := c₀ / 2
  refine ⟨C_f, half_pos hc₀, fun i hi δ hδ ↦ ?_⟩
  let E := {ω : PASample | (1 - δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ) ∧
    (arrivalTimeNat f i ω : ℝ) ≤ (1 + δ) * expectedVertexInv f (i : ℝ)}
  let X := (1 - γ) * min (δ ^ 2) 1 * (i : ℝ)
  have hX_nn : 0 ≤ X := by have := le_min (sq_nonneg δ) zero_le_one; positivity
  have hX_le : X ≤ (1 - γ) * δ ^ 2 * (i : ℝ) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left _ _) h1γ.le) (Nat.cast_nonneg i)
  have hlow' := (hlow i hi δ hδ).trans <| mul_le_mul (inv_anti₀ hc₀ (min_le_left _ _))
    (Real.exp_le_exp.mpr (show -C₁ * (1 - γ) * δ ^ 2 * (i : ℝ) ≤ -C_f * X by
      have := mul_le_mul ((half_lt_self hc₀).le.trans (min_le_left _ _)) hX_le hX_nn hC₁.le
      dsimp only [C_f, X] at *; linarith)) (Real.exp_pos _).le (inv_nonneg.mpr hc₀.le)
  have hhigh' := (hhigh i hi δ hδ).trans <| mul_le_mul (inv_anti₀ hc₀ (min_le_right _ _))
    (Real.exp_le_exp.mpr (show -C₂ * (1 - γ) * min (δ ^ 2) 1 * (i : ℝ) ≤ -C_f * X by
      have := mul_le_mul_of_nonneg_right ((half_lt_self hc₀).le.trans (min_le_right _ _)) hX_nn
      dsimp only [C_f, X] at *; linarith)) (Real.exp_pos _).le (inv_nonneg.mpr hc₀.le)
  have hEc : paMeasure.real Eᶜ ≤ C_f⁻¹ * Real.exp (-C_f * X) := by
    refine (measureReal_mono (s₁ := Eᶜ) fun ω hω ↦ ?_).trans ((measureReal_union_le
      {ω | (arrivalTimeNat f i ω : ℝ) ≤ (1 - δ) * expectedVertexInv f (i : ℝ)}
      {ω | (1 + δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ)}).trans ?_)
    · simp only [E, mem_compl_iff, mem_ofPred_eq, mem_union] at hω ⊢
      by_cases h1 : (1 - δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ)
      exacts [Or.inr (le_of_not_ge fun h2 ↦ hω ⟨h1, h2⟩), Or.inl (le_of_not_ge h1)]
    · rw [← show 2 * c₀⁻¹ = C_f⁻¹ by dsimp only [C_f]; rw [inv_div]; ring]; linarith
  have hc := measureReal_compl (μ := paMeasure) (measurableSet_arrivalTimeNat_Icc f i _ _ :
    MeasurableSet E)
  rw [probReal_univ] at hc
  rw [show -C_f * (1 - γ) * min (δ ^ 2) 1 * (i : ℝ) = -C_f * X by dsimp only [X]; ring]; linarith

/-- Specialization of `exists_arrivalTimeNat_concentration` to `δ ∈ (0, 1)`. -/
theorem exists_arrivalTimeNat_concentration_Ioo {f : ℝ → ℝ} {γ : ℝ} (hf : IsRVEdgeStep f γ)
    (hγ1 : γ < 1) :
    ∃ C_f > 0, ∀ i : ℕ, 1 ≤ i → ∀ δ ∈ Ioo (0 : ℝ) 1,
      1 - C_f⁻¹ * Real.exp (-C_f * (1 - γ) * δ ^ 2 * (i : ℝ)) ≤
        paMeasure.real {ω |
          (1 - δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ) ∧
            (arrivalTimeNat f i ω : ℝ) ≤ (1 + δ) * expectedVertexInv f (i : ℝ)} := by
  obtain ⟨C_f, hC_f, hconc⟩ := exists_arrivalTimeNat_concentration hf hγ1
  exact ⟨C_f, hC_f, fun i hi δ hδ ↦ by
    simpa [min_eq_left (by nlinarith [hδ.1, hδ.2] : δ ^ 2 ≤ 1)] using hconc i hi δ hδ.1⟩

/-! ### 3. Fourth-Moment Disproof of Linear-in-$\delta$ Arrival Concentration -/

private lemma integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ ω, |g ω| ≤ M) :
    Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable M
  (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM ω))

private lemma integral_sum3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ ω, f₁ ω + f₂ ω + f₃ ω ∂μ) = (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + ∫ ω, f₃ ω ∂μ :=
  (integral_add (h₁.add h₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ) h₃).trans
    (congrArg (· + _) (integral_add h₁ h₂))

private lemma fourth_moment_and_paley_zygmund {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (h_indep : iIndepFun Y μ)
    (h_meas : ∀ s, Measurable (Y s)) (h_bdd : ∀ s ω, |Y s ω| ≤ 1)
    (h_zero : ∀ s, ∫ ω, Y s ω ∂μ = 0) (I : Finset ℕ) (hV1 : 1 ≤ ∑ s ∈ I, ∫ ω, (Y s ω) ^ 2 ∂μ) :
    (1 / 16 : ℝ) ≤ μ.real {ω |
      Real.sqrt ((∑ s ∈ I, ∫ ω', (Y s ω') ^ 2 ∂μ) / 2) < |∑ s ∈ I, Y s ω|} := by
  classical
  have hSk (K : Finset ℕ) (k : ℕ) ω : |(∑ s ∈ K, Y s ω) ^ k| ≤ ((K.card : ℝ) + 1) ^ k := by
    have hle : ∑ s ∈ K, |Y s ω| ≤ ∑ _s ∈ K, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ h_bdd s ω
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Finset.abs_sum_le_sum_abs _ K).trans (hle.trans (by linarith))) k
  have hYm (j m : ℕ) ω : |(Y j ω) ^ m| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h_bdd j ω)
  have hint (K : Finset ℕ) k : Integrable (fun ω ↦ (∑ s ∈ K, Y s ω) ^ k) μ :=
    integrable_of_bound ((Finset.measurable_sum K fun s _ ↦ h_meas s).pow_const k) _ (hSk K k)
  have hmom : ∀ J : Finset ℕ,
      (∫ ω, (∑ s ∈ J, Y s ω) ^ 2 ∂μ = ∑ s ∈ J, ∫ ω, (Y s ω) ^ 2 ∂μ) ∧
      (∫ ω, (∑ s ∈ J, Y s ω) ^ 4 ∂μ ≤
        (∑ s ∈ J, ∫ ω, (Y s ω) ^ 2 ∂μ) + 3 * (∑ s ∈ J, ∫ ω, (Y s ω) ^ 2 ∂μ) ^ 2) := by
    intro J; induction J using Finset.induction_on with
    | empty => simp
    | insert j t hjt ih =>
      obtain ⟨ih2, ih4⟩ := ih; let S : Ω → ℝ := fun ω ↦ ∑ s ∈ t, Y s ω
      let Vt := ∑ s ∈ t, ∫ ω, (Y s ω) ^ 2 ∂μ; let vj := ∫ ω, (Y j ω) ^ 2 ∂μ
      have ih1 : ∫ ω, S ω ∂μ = 0 := by
        rw [integral_finsetSum t fun s _ ↦ integrable_of_bound (h_meas s) 1 (h_bdd s)]
        simp [h_zero]
      have hS_meas : Measurable S := Finset.measurable_sum t fun s _ ↦ h_meas s
      have hintY m : Integrable (fun ω ↦ (Y j ω) ^ m) μ :=
        integrable_of_bound ((h_meas j).pow_const m) 1 (hYm j m)
      have hintP (c : ℝ) k m : Integrable (fun ω ↦ c * ((S ω) ^ k * (Y j ω) ^ m)) μ :=
        (integrable_of_bound ((hS_meas.pow_const k).mul ((h_meas j).pow_const m))
          (((t.card : ℝ) + 1) ^ k * 1) fun ω ↦ by
            dsimp only [Pi.mul_apply]; rw [abs_mul]
            exact mul_le_mul (hSk t k ω) (hYm j m ω) (abs_nonneg _) (by positivity)).const_mul c
      have hSY : IndepFun S (Y j) μ := by
        have hcomp := (h_indep.indepFun_finset t {j} (Finset.disjoint_singleton_right.mpr hjt)
          h_meas).comp (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
          (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
        exact (funext fun ω ↦ Finset.sum_coe_sort t (fun s ↦ Y s ω) :
          ((fun g : t → ℝ ↦ ∑ i : t, g i) ∘ fun ω (i : t) ↦ Y i ω) = S) ▸ hcomp
      have hmul k m :
          ∫ ω, (S ω) ^ k * (Y j ω) ^ m ∂μ = (∫ ω, (S ω) ^ k ∂μ) * ∫ ω, (Y j ω) ^ m ∂μ :=
        ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
          (hSY.comp (measurable_id.pow_const k) (measurable_id.pow_const m))
          (hS_meas.pow_const k).aestronglyMeasurable ((h_meas j).pow_const m).aestronglyMeasurable
      simp_rw [show ∀ ω, ∑ s ∈ insert j t, Y s ω = S ω + Y j ω from
          fun _ ↦ by rw [Finset.sum_insert hjt, add_comm],
        show (∑ s ∈ insert j t, ∫ ω, (Y s ω) ^ 2 ∂μ) = Vt + vj by
          rw [Finset.sum_insert hjt, add_comm]]
      refine ⟨?_, ?_⟩
      · rw [show (fun ω ↦ (S ω + Y j ω) ^ 2) = fun ω ↦ (S ω) ^ 2 + 2 * ((S ω) ^ 1 * (Y j ω) ^ 1) +
            (Y j ω) ^ 2 from funext fun _ ↦ by ring,
          integral_sum3 (hint t 2) (hintP 2 1 1) (hintY 2), integral_const_mul, hmul 1 1]
        simp only [pow_one, ih1, h_zero j, mul_zero, add_zero]; exact congrArg₂ (· + ·) ih2 rfl
      · have h123 : Integrable (fun ω ↦
            (S ω) ^ 4 + 4 * ((S ω) ^ 3 * (Y j ω) ^ 1) + 6 * ((S ω) ^ 2 * (Y j ω) ^ 2)) μ :=
          ((hint t 4).add (hintP 4 3 1)).add (hintP 6 2 2)
        have h1234 : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * (Y j ω) ^ 1) +
            6 * ((S ω) ^ 2 * (Y j ω) ^ 2) + 4 * ((S ω) ^ 1 * (Y j ω) ^ 3)) μ :=
          h123.add (hintP 4 1 3)
        rw [show (fun ω ↦ (S ω + Y j ω) ^ 4) = fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * (Y j ω) ^ 1) +
            6 * ((S ω) ^ 2 * (Y j ω) ^ 2) + 4 * ((S ω) ^ 1 * (Y j ω) ^ 3) + (Y j ω) ^ 4 from
              funext fun _ ↦ by ring,
          integral_add h1234 (hintY 4), integral_add h123 (hintP 4 1 3),
          integral_sum3 (hint t 4) (hintP 4 3 1) (hintP 6 2 2), integral_const_mul,
          integral_const_mul, integral_const_mul, hmul 3 1, hmul 2 2, hmul 1 3]
        simp only [pow_one, ih1, h_zero j, mul_zero, add_zero]
        have hy4 : ∫ ω, (Y j ω) ^ 4 ∂μ ≤ vj := integral_mono (hintY 4) (hintY 2) fun ω ↦ by
          nlinarith [le_trans (le_abs_self _) (hYm j 2 ω), sq_nonneg (Y j ω)]
        rw [ih2]; nlinarith [ih4, hy4, sq_nonneg vj]
  obtain ⟨h2, h4⟩ := hmom I
  set V := ∑ s ∈ I, ∫ ω, (Y s ω) ^ 2 ∂μ; have hV_pos : 0 < V := zero_lt_one.trans_le hV1
  let S : Ω → ℝ := fun ω ↦ ∑ s ∈ I, Y s ω; let E := {ω : Ω | V / 2 < (S ω) ^ 2}
  have hE_meas : MeasurableSet E :=
    ((Finset.measurable_sum I fun s _ ↦ h_meas s).pow_const 2) measurableSet_Ioi
  have hint_ind : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hE_meas
  have hint_ineq : ∫ ω, 16 * V * (S ω) ^ 2 ∂μ ≤
      ∫ ω, 8 * V ^ 2 + (S ω) ^ 4 + 64 * V ^ 2 * E.indicator 1 ω ∂μ :=
    integral_mono ((hint I 2).const_mul (16 * V))
      (((integrable_const (8 * V ^ 2)).add (hint I 4)).add (hint_ind.const_mul (64 * V ^ 2)))
      fun ω ↦ by
        by_cases hω : ω ∈ E
        · rw [indicator_of_mem hω, Pi.one_apply, mul_one]
          nlinarith [sq_nonneg ((S ω) ^ 2 - 8 * V)]
        · rw [indicator_of_notMem hω, mul_zero, add_zero]
          simp only [E, mem_ofPred_eq, not_lt] at hω; nlinarith [sq_nonneg ((S ω) ^ 2)]
  rw [integral_const_mul, h2, integral_sum3 (integrable_const _) (hint I 4) (hint_ind.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_one hE_meas] at hint_ineq
  have hsq_pos : 0 < V ^ 2 := sq_pos_of_pos hV_pos
  exact (by nlinarith [h4, hV1] : (1 / 16 : ℝ) ≤ μ.real E).trans (measureReal_mono fun ω hω ↦ by
    simp only [E, mem_ofPred_eq] at hω ⊢
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (by positivity) hω)

/-- Fourth-moment counterexample on `δ ∈ (0, 1)`: for `f(s) = (max s 0 + 1) ^ (-1 / 2)`, no
`C_f > 0` satisfies a linear-in-`δ` concentration inequality across all `1 ≤ i`, `δ ∈ (0, 1)`. -/
theorem not_exists_arrivalTime_linear_delta_bound_Ioo :
    let f : ℝ → ℝ := fun s ↦ (max s 0 + 1) ^ (-(1 / 2 : ℝ))
    IsRVEdgeStep f (1 / 2) ∧
      ¬ ∃ C_f > 0, ∀ i : ℕ, 1 ≤ i → ∀ δ ∈ Ioo (0 : ℝ) 1,
        1 - C_f⁻¹ * Real.exp (-C_f * (1 - 1 / 2) * δ * (i : ℝ)) ≤
          paMeasure.real {ω |
            (1 - δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ) ∧
              (arrivalTimeNat f i ω : ℝ) ≤ (1 + δ) * expectedVertexInv f (i : ℝ)} := by
  dsimp only; set f : ℝ → ℝ := fun s ↦ (max s 0 + 1) ^ (-(1 / 2 : ℝ))
  have hf : IsRVEdgeStep f (1 / 2) := isRVEdgeStep_shifted_rpow (by norm_num) le_rfl
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hf_sqrt x (hx : 0 ≤ x) : f x = (Real.sqrt (x + 1))⁻¹ := by
    dsimp only [f]; rw [max_eq_left hx, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
  refine ⟨hf, fun ⟨C_f, hC_f, hlin⟩ ↦ ?_⟩
  let A := 128 / C_f ^ 2; let K := 64 * (8 * A + 2) + 1; let M := ⌈K⌉₊
  let i := max 16 (max (4 * ⌈A⌉₊) (64 * M ^ 4))
  have hA_pos : 0 < A := by positivity
  have hK_pos : 0 < K := by positivity
  have hi16 : 16 ≤ i := le_max_left _ _; have hi1 : 1 ≤ i := by omega
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi1
  have hi_4A : 4 * A ≤ (i : ℝ) := (mul_le_mul_of_nonneg_left (Nat.le_ceil A) (by norm_num)).trans
    (by exact_mod_cast (le_max_left (4 * ⌈A⌉₊) (64 * M ^ 4)).trans (le_max_right 16 _))
  let δ := A / (i : ℝ); have hδ_pos : 0 < δ := div_pos hA_pos hi_pos
  have hδ_q : δ ≤ 1 / 4 := (div_le_div_iff₀ hi_pos (by norm_num)).mpr (by linarith)
  set n₀ := expectedVertexInvNat f i; have hn₀_eq := hf.expectedVertexInv_natCast hγ1 i
  have hi_le_n₀ : i ≤ n₀ := le_expectedVertexInvNat hf hγ1 i
  have hn₀_16 : 16 ≤ n₀ := hi16.trans hi_le_n₀; have hn₀_1 : 1 ≤ n₀ := by omega
  have h16 : (16 : ℝ) ≤ n₀ := by exact_mod_cast hn₀_16
  have hprev_lt : expectedVertexSum f ((n₀ - 1 : ℕ) : ℝ) < (i : ℝ) := by
    by_contra hge; exact Nat.notMem_of_lt_sInf (by omega : n₀ - 1 < n₀) ⟨by omega, not_lt.mp hge⟩
  have hsqrt_n₀_le : Real.sqrt (n₀ : ℝ) ≤ 2 * (i : ℝ) := by
    rw [expectedVertexSum_natCast f (by omega : 1 ≤ n₀ - 1)] at hprev_lt
    have hsum : ∑ _s ∈ Finset.Icc 2 (n₀ - 1), (Real.sqrt (n₀ : ℝ))⁻¹ ≤
        ∑ s ∈ Finset.Icc 2 (n₀ - 1), f (s : ℝ) := Finset.sum_le_sum fun s hs ↦ by
      rw [hf_sqrt (s : ℝ) (Nat.cast_nonneg s)]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt
        (by linarith [Nat.cast_le (α := ℝ).mpr (Finset.mem_Icc.mp hs).2,
          show ((n₀ - 1 : ℕ) : ℝ) + 1 = n₀ by rw [Nat.cast_sub hn₀_1, Nat.cast_one]; ring]))
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n₀ - 1 + 1 - 2 = n₀ - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ n₀), Nat.cast_ofNat] at hsum
    have hsq_pos : 0 < Real.sqrt (n₀ : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hlt : ((n₀ : ℝ) / 2) * (Real.sqrt (n₀ : ℝ))⁻¹ < i :=
      ((mul_le_mul_of_nonneg_right (by linarith : (n₀ : ℝ) / 2 ≤ n₀ - 2)
        (inv_nonneg.mpr hsq_pos.le)).trans hsum).trans_lt (by linarith)
    have hmul := mul_lt_mul_of_pos_right hlt hsq_pos; field_simp [hsq_pos.ne'] at hmul
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n₀)]
  set V := ∑ s ∈ Finset.Icc 2 n₀, f (s : ℝ) * (1 - f (s : ℝ))
  have hV_ge : Real.sqrt ((n₀ : ℝ) + 1) / 4 ≤ V := by
    have hsub : ∑ s ∈ Finset.Icc 3 n₀, f (s : ℝ) * (1 - f (s : ℝ)) ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
        fun s hs _ ↦ have hsp : (0 : ℝ) < s :=
          Nat.cast_pos.mpr (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1)
        mul_nonneg (hf.1.1.nonneg hsp) (sub_nonneg.mpr (hf.1.1.le_one hsp))
    have hsum : ∑ _s ∈ Finset.Icc 3 n₀, (Real.sqrt ((n₀ : ℝ) + 1))⁻¹ * (1 / 2) ≤
        ∑ s ∈ Finset.Icc 3 n₀, f (s : ℝ) * (1 - f (s : ℝ)) := Finset.sum_le_sum fun s hs ↦ by
      have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      have hsn : (s : ℝ) ≤ n₀ := Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2
      rw [hf_sqrt (s : ℝ) (by linarith)]
      exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_le_sqrt (by linarith)))
        (by linarith [one_div (2 : ℝ) ▸ inv_anti₀ two_pos (Real.le_sqrt_of_sq_le (by linarith) :
          2 ≤ Real.sqrt ((s : ℝ) + 1))]) (by norm_num) (by positivity)
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n₀ + 1 - 3 = n₀ - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ n₀), Nat.cast_ofNat] at hsum
    have hsq_pos : 0 < Real.sqrt ((n₀ : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_right
      (by linarith : ((n₀ : ℝ) + 1) / 2 ≤ n₀ - 2) (by positivity)).trans hsum).trans hsub)
      (by positivity : 0 ≤ 4 * Real.sqrt ((n₀ : ℝ) + 1))
    field_simp [hsq_pos.ne'] at hmul
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n₀ : ℝ) + 1)]
  have hsqrt_8M2 : 8 * (M : ℝ) ^ 2 ≤ Real.sqrt ((n₀ : ℝ) + 1) := Real.le_sqrt_of_sq_le <| by
    have hcast : 64 * (M : ℝ) ^ 4 ≤ (n₀ : ℝ) := by exact_mod_cast
      ((le_max_right (4 * ⌈A⌉₊) (64 * M ^ 4)).trans (le_max_right 16 _)).trans hi_le_n₀
    linarith [show (8 * (M : ℝ) ^ 2) ^ 2 = 64 * (M : ℝ) ^ 4 by ring]
  have hV_ge_2K2 : 2 * K ^ 2 ≤ V :=
    by linarith [pow_le_pow_left₀ hK_pos.le (Nat.le_ceil K : K ≤ (M : ℝ)) 2]
  have hpz : (1 / 16 : ℝ) ≤ paMeasure.real
      {ω | Real.sqrt (V / 2) < |(vertexCount f n₀ ω : ℝ) - expectedVertexSum f (n₀ : ℝ)|} := by
    have hintX s : Integrable (vertexStepRV f s) paMeasure :=
      integrable_of_bound (measurable_vertexStepRV f s) 1 fun ω ↦ by
        rw [abs_of_nonneg (vertexStepRV_mem_Icc f s ω).1]; exact (vertexStepRV_mem_Icc f s ω).2
    let μs : ℕ → ℝ := fun s ↦ ∫ ω, vertexStepRV f s ω ∂paMeasure
    let Y : ℕ → PASample → ℝ := fun s ω ↦ vertexStepRV f s ω - μs s
    have hV_eq : (∑ s ∈ Finset.Icc 2 n₀, ∫ ω, (Y s ω) ^ 2 ∂paMeasure) = V :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
        rw [show (fun ω ↦ (Y s ω) ^ 2) = fun ω ↦ (1 - 2 * f (s : ℝ)) * vertexStepRV f s ω +
              f (s : ℝ) ^ 2 from funext fun ω ↦ by
            dsimp only [Y]; rw [show μs s = f (s : ℝ) from integral_vertexStepRV hf.1.1 hs2]
            have : (vertexStepRV f s ω) ^ 2 = vertexStepRV f s ω := by
              dsimp only [vertexStepRV]; split_ifs <;> norm_num
            linear_combination this,
          integral_add ((hintX s).const_mul _) (integrable_const _), integral_const_mul,
          integral_vertexStepRV hf.1.1 hs2, integral_const, probReal_univ, one_smul]; ring
    have hsum_eq ω : ∑ s ∈ Finset.Icc 2 n₀, Y s ω =
        (vertexCount f n₀ ω : ℝ) - expectedVertexSum f (n₀ : ℝ) := by
      have hall : ∑ s ∈ Finset.Icc 1 n₀, Y s ω =
          (vertexCount f n₀ ω : ℝ) - expectedVertexSum f (n₀ : ℝ) := by
        dsimp only [Y]; rw [Finset.sum_sub_distrib, sum_vertexStepRV_eq f hn₀_1 ω,
          sum_integral_vertexStepRV hf.1.1 hn₀_1]
      have hY1 : Y 1 ω = 0 := by
        dsimp only [Y, μs]
        rw [show vertexStepRV f 1 = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [vertexStepRV],
          integral_const, probReal_univ, one_smul, sub_self]
      rwa [Icc_one_eq_insert hn₀_1, Finset.sum_insert (by simp), hY1, zero_add] at hall
    have h_indepY : iIndepFun Y paMeasure := (iIndepFun_vertexStepRV f).comp
      (fun s x ↦ x - μs s) fun _ ↦ measurable_id.sub measurable_const
    simpa only [hV_eq, hsum_eq] using fourth_moment_and_paley_zygmund h_indepY
      (fun s ↦ (measurable_vertexStepRV f s).sub measurable_const)
      (fun s ω ↦ by
        have hM0 : 0 ≤ μs s := integral_nonneg fun ω' ↦ (vertexStepRV_mem_Icc f s ω').1
        have hM1 : μs s ≤ 1 := by
          simpa using integral_mono (hintX s) (integrable_const 1) fun ω' ↦
            (vertexStepRV_mem_Icc f s ω').2
        obtain ⟨hX0, hX1⟩ := vertexStepRV_mem_Icc f s ω
        dsimp only [Y]; rw [abs_le]; constructor <;> linarith)
      (fun s ↦ by dsimp only [Y]; rw [integral_sub (hintX s) (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self])
      (Finset.Icc 2 n₀) (by nlinarith [show 1 ≤ K from by dsimp only [K]; linarith])
  let m_low := ⌈(1 - δ) * (n₀ : ℝ)⌉₊ - 1; let m_high := ⌊(1 + δ) * (n₀ : ℝ)⌋₊
  have hceil_12 : 12 ≤ ⌈(1 - δ) * (n₀ : ℝ)⌉₊ := by
    exact_mod_cast ((by nlinarith [hδ_q] : (12 : ℝ) ≤ (1 - δ) * (n₀ : ℝ)).trans (Nat.le_ceil _))
  have hm_low1 : 1 ≤ m_low := by omega
  have hm_low_le_n₀ : m_low ≤ n₀ :=
    (Nat.sub_le _ 1).trans (Nat.ceil_le.mpr (by nlinarith [hδ_pos]))
  have hn₀_le_m_high : n₀ ≤ m_high := Nat.le_floor (by nlinarith [hδ_pos])
  have hvc_int t : Integrable (fun ω ↦ (vertexCount f t ω : ℝ)) paMeasure :=
    integrable_of_bound ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_vertexCount_paFiltration f t).mono (paFiltration.le t) le_rfl))
      ((max 1 t : ℕ) : ℝ) fun ω ↦
        (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr (vertexCount_le_max f t ω))
  let D : PASample → ℝ := fun ω ↦ (vertexCount f m_high ω : ℝ) - (vertexCount f m_low ω : ℝ)
  have hED_le : ∫ ω, D ω ∂paMeasure ≤ 8 * A + 2 := by
    dsimp only [D]
    rw [integral_sub (hvc_int m_high) (hvc_int m_low),
      integral_vertexCount_eq_expectedVertexSum hf.1.1 (hn₀_1.trans hn₀_le_m_high),
      integral_vertexCount_eq_expectedVertexSum hf.1.1 hm_low1,
      expectedVertexSum_sub_eq f hm_low1 (hm_low_le_n₀.trans hn₀_le_m_high)]
    have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀_1
    have hsq_pos : 0 < Real.sqrt (n₀ : ℝ) := Real.sqrt_pos.mpr hn₀_pos
    have hsum : ∑ s ∈ Finset.Icc (m_low + 1) m_high, f (s : ℝ) ≤
        ∑ _s ∈ Finset.Icc (m_low + 1) m_high, (2 / Real.sqrt (n₀ : ℝ)) :=
      Finset.sum_le_sum fun s hs ↦ by
        rw [hf_sqrt (s : ℝ) (Nat.cast_nonneg s),
          show 2 / Real.sqrt (n₀ : ℝ) = (Real.sqrt (n₀ : ℝ) / 2)⁻¹ by field_simp [hsq_pos.ne']]
        have hs_ge : (1 - δ) * (n₀ : ℝ) ≤ (s : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
          (Nat.sub_add_cancel (by omega : 1 ≤ ⌈(1 - δ) * (n₀ : ℝ)⌉₊) ▸ (Finset.mem_Icc.mp hs).1))
        exact inv_anti₀ (half_pos hsq_pos) (Real.le_sqrt_of_sq_le
          (by rw [div_pow, Real.sq_sqrt hn₀_pos.le]; nlinarith [hδ_q]))
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show m_high + 1 - (m_low + 1) = m_high - m_low by omega] at hsum
    have hcnt : ((m_high - m_low : ℕ) : ℝ) ≤ 2 * δ * (n₀ : ℝ) + 1 := by
      rw [Nat.cast_sub (hm_low_le_n₀.trans hn₀_le_m_high)]
      have hm_add : ((m_low : ℝ) + 1) = (⌈(1 - δ) * (n₀ : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ ⌈(1 - δ) * (n₀ : ℝ)⌉₊)
      linarith [Nat.floor_le (by positivity : 0 ≤ (1 + δ) * (n₀ : ℝ)),
        hm_add.symm ▸ Nat.le_ceil ((1 - δ) * (n₀ : ℝ))]
    have h2 : 4 * δ * Real.sqrt (n₀ : ℝ) ≤ 8 * A := (mul_le_mul_of_nonneg_left hsqrt_n₀_le
      (by positivity)).trans_eq (by dsimp only [δ]; field_simp [hi_pos.ne']; ring)
    have h3 : 2 / Real.sqrt (n₀ : ℝ) ≤ 2 := div_le_self (by norm_num)
      (Real.le_sqrt_of_sq_le (by exact_mod_cast hn₀_1 : (1 : ℝ) ^ 2 ≤ n₀))
    have hexp : (2 * δ * (n₀ : ℝ) + 1) * (2 / Real.sqrt (n₀ : ℝ)) =
        4 * δ * Real.sqrt (n₀ : ℝ) + 2 / Real.sqrt (n₀ : ℝ) := by
      have hsq := Real.sq_sqrt hn₀_pos.le; field_simp [hsq_pos.ne']; rw [hsq]; ring
    linarith [mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ 2 / Real.sqrt (n₀ : ℝ)), hexp]
  let E_markov := {ω : PASample | 64 * (8 * A + 2) ≤ D ω}
  have hmarkov : paMeasure.real E_markov ≤ 1 / 64 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sub_nonneg.mpr
      (Nat.cast_le.mpr (vertexCount_mono f (hm_low_le_n₀.trans hn₀_le_m_high) ω)))
      ((hvc_int m_high).sub (hvc_int m_low)) (64 * (8 * A + 2))
    exact ((le_div_iff₀' (by positivity : 0 < 64 * (8 * A + 2))).mpr (hm.trans hED_le)).trans_eq
      (by field_simp [(by positivity : 0 < 8 * A + 2).ne'])
  let E₁ := {ω : PASample |
    (1 - δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ) ∧
      (arrivalTimeNat f i ω : ℝ) ≤ (1 + δ) * expectedVertexInv f (i : ℝ)}
  have hE₁_ge := hlin i hi1 δ ⟨hδ_pos, by linarith⟩
  rw [show -C_f * (1 - 1 / 2) * δ * (i : ℝ) = -(64 / C_f) by
    dsimp only [δ, A]; field_simp [hC_f.ne', hi_pos.ne']; ring] at hE₁_ge
  have hexp_bound : C_f⁻¹ * Real.exp (-(64 / C_f)) ≤ 1 / 64 := by
    rw [Real.exp_neg]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (by linarith [Real.add_one_le_exp (64 / C_f)] : 64 / C_f ≤ Real.exp (64 / C_f)))
      (inv_nonneg.mpr hC_f.le)).trans_eq (by field_simp [hC_f.ne'])
  have hE₁c_le : paMeasure.real E₁ᶜ ≤ 1 / 64 := by
    have hmE₁ : MeasurableSet E₁ := measurableSet_arrivalTimeNat_Icc f i _ _
    have hc := measureReal_compl (μ := paMeasure) hmE₁; rw [probReal_univ] at hc; linarith
  have hF_sub : {ω : PASample |
      Real.sqrt (V / 2) < |(vertexCount f n₀ ω : ℝ) - expectedVertexSum f (n₀ : ℝ)|} ⊆
      E₁ᶜ ∪ E_markov := fun ω hω ↦ by
    by_cases hE₁_ω : ω ∈ E₁; swap; · exact Or.inl hE₁_ω
    by_cases hM_ω : ω ∈ E_markov; · exact Or.inr hM_ω
    exfalso; simp only [E₁, hn₀_eq, mem_ofPred_eq] at hE₁_ω
    simp only [E_markov, mem_ofPred_eq, not_le] at hM_ω; simp only [mem_ofPred_eq] at hω
    have hceil_le : ⌈(1 - δ) * (n₀ : ℝ)⌉₊ ≤ arrivalTimeNat f i ω := Nat.ceil_le.mpr hE₁_ω.1
    have hvc_low_lt : vertexCount f m_low ω < i := by
      by_contra hge; have := ((arrivalTimeNat_le_iff f hi1 hm_low1 ω).mpr (not_lt.mp hge)).2
      dsimp only [m_low] at this; omega
    have hvc_high_ge : i ≤ vertexCount f m_high ω :=
      (arrivalTimeNat_le_iff f hi1 (hn₀_1.trans hn₀_le_m_high) ω).mp
        ⟨by omega, (Nat.le_floor_iff (by positivity)).mpr hE₁_ω.2⟩
    have habs_le : |(vertexCount f n₀ ω : ℝ) - expectedVertexSum f (n₀ : ℝ)| ≤ D ω + 1 := by
      dsimp only [D]; rw [abs_le]; constructor <;>
        linarith [Nat.cast_le (α := ℝ).mpr (vertexCount_mono f hm_low_le_n₀ ω),
          Nat.cast_le (α := ℝ).mpr (vertexCount_mono f hn₀_le_m_high ω),
          Nat.cast_le (α := ℝ).mpr hvc_low_lt.le, Nat.cast_le (α := ℝ).mpr hvc_high_ge,
          hn₀_eq ▸ hf.le_expectedVertexSum_expectedVertexInv hγ1 (i : ℝ),
          hn₀_eq ▸ hf.expectedVertexSum_expectedVertexInv_le_add_one hγ1
            (by exact_mod_cast hi1 : (1 : ℝ) ≤ i)]
    linarith [Real.le_sqrt_of_sq_le (by linarith : K ^ 2 ≤ V / 2),
      show K = 64 * (8 * A + 2) + 1 from rfl]
  linarith [(measureReal_mono hF_sub).trans ((measureReal_union_le _ _).trans
    (by linarith : paMeasure.real E₁ᶜ + paMeasure.real E_markov ≤ 1 / 32))]

/-- Fourth-moment counterexample to a linear-in-`δ` concentration rate across `1 ≤ i`, `δ > 0`. -/
theorem not_exists_arrivalTime_linear_delta_bound :
    let f : ℝ → ℝ := fun s ↦ (max s 0 + 1) ^ (-(1 / 2 : ℝ))
    IsRVEdgeStep f (1 / 2) ∧
      ¬ ∃ C_f > 0, ∀ i : ℕ, 1 ≤ i → ∀ δ : ℝ, 0 < δ →
        1 - C_f⁻¹ * Real.exp (-C_f * (1 - 1 / 2) * δ * (i : ℝ)) ≤
          paMeasure.real {ω |
            (1 - δ) * expectedVertexInv f (i : ℝ) ≤ (arrivalTimeNat f i ω : ℝ) ∧
              (arrivalTimeNat f i ω : ℝ) ≤ (1 + δ) * expectedVertexInv f (i : ℝ)} := by
  obtain ⟨hf, hnot⟩ := not_exists_arrivalTime_linear_delta_bound_Ioo
  exact ⟨hf, fun ⟨C_f, hC_f, h⟩ ↦ hnot ⟨C_f, hC_f, fun i hi δ hδ ↦ h i hi δ hδ.1⟩⟩

end Papers.arxiv_2307_03732
