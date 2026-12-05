module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "A Golub-Welsch version
   for simultaneous Gaussian quadrature", arXiv:2309.11864v1, https://arxiv.org/abs/2309.11864,
   DOI: https://doi.org/10.1007/s11075-024-01767-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11864.BesselIMOP

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Type I `(I_ν, I_{ν+1})` Raising-Lowering Relations and Section 6.2 Golub–Welsch Witness

Formalization of the Type I raising-lowering and recurrence theory in Section 2.3 (`Property 3`,
`Property 4`, repaired raising-lowering derivative `(Q_n^{ν+1})' = -n Q_{n+1}^ν`, and literal
`Property 3` counterexamples) and Section 6.2 (`A, D` normalization matrices, Golub–Welsch
instantiation, and the exact `ν = 0, c = 1, N = 2` witness) of Walter Van Assche,
*A Golub-Welsch version for simultaneous Gaussian quadrature* (`arXiv:2309.11864v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_11864.besselITypeIFunction` (`_def`, `_zero`),
  `Papers.arxiv_2309_11864.typeIFunction_besselIPair_recurrence`,
  `Papers.arxiv_2309_11864.hasDerivAt_besselITypeIFunction`:
  normalized Type I functions `Q_n^ν`, `Property 4` four-term recurrence, and repaired
  `Property 3` identity `(Q_n^{ν+1})'(x) = -n Q_{n+1}^ν(x)`.
* `Papers.arxiv_2309_11864.besselITypeIFunction_zero_one_two_at_one_lt_zero`,
  `Papers.arxiv_2309_11864.not_hasDerivAt_besselITypeIFunction_paper`,
  `Papers.arxiv_2309_11864.not_forall_hasDerivAt_besselITypeIFunction_paper`,
  `Papers.arxiv_2309_11864.deriv_besselITypeIFunction_ne_paper`,
  `Papers.arxiv_2309_11864.not_exists_scaling_prop3_prop4_besselI`:
  counterexamples refuting the unscaled `Property 3` Type I identity and proving that no scalar
  rescaling simultaneously satisfies unscaled `Property 3` and `Property 4`.
* `Papers.arxiv_2309_11864.steplineTypeIMatrix_besselIPair`,
  `Papers.arxiv_2309_11864.steplineTypeIMatrix_besselIPair_zero_one`,
  `Papers.arxiv_2309_11864.steplineTypeIIMomentMatrix_besselIPair_zero_one`,
  `Papers.arxiv_2309_11864.golubWelsch_besselIPair`,
  `Papers.arxiv_2309_11864.golubWelsch_besselIPair_zero_one_witness`:
  Section 6.2 `A, D` matrices, Golub–Welsch instantiation, and exact `ν = 0, c = 1, N = 2` witness.

## Source correspondence

`main.tex` (`arXiv:2309.11864v1`, Sections 2.3 and 6.2):
* Section 2.3 (`Property 3`, `Property 4` for Type I functions):
  `besselITypeIFunction`, `typeIFunction_besselIPair_recurrence`,
  `hasDerivAt_besselITypeIFunction`, `not_hasDerivAt_besselITypeIFunction_paper`,
  `not_exists_scaling_prop3_prop4_besselI`.
* Section 6.2 (`A, D` matrices and Golub–Welsch example):
  `steplineTypeIMatrix_besselIPair`, `steplineTypeIIMomentMatrix_besselIPair_zero_one`,
  `golubWelsch_besselIPair`, `golubWelsch_besselIPair_zero_one_witness`.

Note on `Property 3` for Type I functions (`main.tex`, line 255): under the standing normalization
`(2.1)`, the raising-lowering identity carries the factor `-n`, i.e.,
`(Q_n^{ν+1})'(x) = -n Q_{n+1}^ν(x)` (`hasDerivAt_besselITypeIFunction`), with formal
counterexamples at `n = 1, ν = 0, c = 1, x = 1` (`not_hasDerivAt_besselITypeIFunction_paper`) and
impossibility of simultaneous scalar rescaling with `Property 4`
(`not_exists_scaling_prop3_prop4_besselI`); see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11864

open Filter MeasureTheory Polynomial Set
open scoped Matrix Topology

/-! ### Section 1: Property 3 (Repaired) for `Q_n^ν` & Counterexample -/

private lemma hasFiniteMoments_besselIPair {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (j : Fin 2) :
    HasFiniteMoments (besselIPair ν c j) := by
  fin_cases j
  · simpa using hasFiniteMoments_besselIMeasure hν hc
  · simpa using hasFiniteMoments_besselIMeasure (by linarith : -1 < ν + 1) hc

private lemma steplineIndex_two_fst_succ (N : ℕ) :
    steplineIndex 2 (N + 1) 0 = steplineIndex 2 N 1 + 1 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;>
    simp [steplineIndex_two_odd, steplineIndex_two_even, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma steplineIndex_two_snd_succ (N : ℕ) :
    steplineIndex 2 (N + 1) 1 = steplineIndex 2 N 0 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;>
    simp [steplineIndex_two_odd, steplineIndex_two_even, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma steplineIndex_two_snd_le_fst (N : ℕ) :
    steplineIndex 2 N 1 ≤ steplineIndex 2 N 0 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;>
    simp [steplineIndex_two_even, steplineIndex_two_odd]

private lemma steplineIndex_two_fst_le_snd_succ (N : ℕ) :
    steplineIndex 2 N 0 ≤ steplineIndex 2 N 1 + 1 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;>
    simp [steplineIndex_two_even, steplineIndex_two_odd]

private lemma derivative_mem_degreeLT {N : ℕ} {P : ℝ[X]} (hP : P ∈ degreeLT ℝ (N + 1)) :
    P.derivative ∈ degreeLT ℝ N := by
  rw [mem_degreeLT] at hP ⊢; rcases eq_or_ne P.derivative 0 with h0 | hne
  · simp [h0]
  · have hPne : P ≠ 0 := fun h ↦ hne (by simp [h])
    have hP_lt : P.natDegree < N + 1 := by rwa [degree_eq_natDegree hPne, Nat.cast_lt] at hP
    have hd_lt := degree_derivative_lt hPne
    rw [degree_eq_natDegree hne, degree_eq_natDegree hPne, Nat.cast_lt] at hd_lt
    rw [degree_eq_natDegree hne, Nat.cast_lt]; omega

private lemma derivative_mem_degreeLT_self {N : ℕ} {P : ℝ[X]} (hP : P ∈ degreeLT ℝ N) :
    P.derivative ∈ degreeLT ℝ N := by
  cases N with
  | zero => simp [show P = 0 by simpa [mem_degreeLT] using hP]
  | succ m => exact degreeLT_mono (Nat.le_succ m) (derivative_mem_degreeLT hP)

private lemma integrableOn_eval_mul_besselIWeight {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (q : ℝ[X]) : IntegrableOn (fun x : ℝ ↦ q.eval x * besselIWeight ν c x) (Ioi 0) :=
  (integrable_besselIMeasure_iff hν c q.eval).mp
    (integrable_eval_of_hasFiniteMoments (hasFiniteMoments_besselIMeasure hν hc) q)

private lemma integrableOn_eval_pow_besselIWeight {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c)
    (p : ℝ[X]) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ p.eval x * x ^ k * besselIWeight μ c x) (Ioi 0) :=
  (integrableOn_eval_mul_besselIWeight hμ hc (p * X ^ k)).congr_fun
    (fun x _ ↦ by simp [eval_mul, eval_pow, eval_X, mul_assoc]) measurableSet_Ioi

private lemma integrableOn_cmul_eval_pow_besselIWeight {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c)
    (a : ℝ) (p : ℝ[X]) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ a * (p.eval x * x ^ k * besselIWeight μ c x)) (Ioi 0) :=
  (integrableOn_eval_mul_besselIWeight hμ hc (C a * (p * X ^ k))).congr_fun
    (fun x _ ↦ by simp [eval_mul, eval_C, eval_pow, eval_X]; ring) measurableSet_Ioi

private lemma tendsto_eval_mul_besselIWeight_atTop {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (q : ℝ[X]) : Tendsto (fun x : ℝ ↦ q.eval x * besselIWeight ν c x) atTop (𝓝 0) := by
  rw [show (fun x : ℝ ↦ q.eval x * besselIWeight ν c x) = fun x ↦
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (x ^ k * besselIWeight ν c x) by
    ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]; classical
  have hfin (s : Finset ℕ) : Tendsto (fun x : ℝ ↦
      ∑ k ∈ s, q.coeff k * (x ^ k * besselIWeight ν c x)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      simpa using ((tendsto_pow_mul_besselIWeight_atTop hν hc k).const_mul (q.coeff k)).add ih
  exact hfin (Finset.range (q.natDegree + 1))

private lemma tendsto_eval_mul_pow_besselIWeight_add_one_nhdsGT_zero {μ c : ℝ} (hμ : -1 < μ)
    (q : ℝ[X]) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ q.eval x * x ^ k * besselIWeight (μ + 1) c x) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_assoc] using (((q.continuous.mul (continuous_pow k)).tendsto 0).mono_left
    nhdsWithin_le_nhds).mul (tendsto_besselIWeight_add_one_nhdsGT_zero hμ c)

private lemma integral_Ioi_deriv_eq_zero_of_zero {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hgt : Tendsto f (𝓝[>] 0) (𝓝 0)) (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' (Ioi 0)) (htop : Tendsto f atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), f' x = 0 := by
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, hf0, show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext; simp [le_iff_lt_or_eq],
      nhdsWithin_insert]
    exact Filter.Tendsto.sup (by simpa [hf0] using tendsto_pure_nhds f 0) hgt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop, hf0, sub_zero]

/-- Normalized Type I function `Q_n^ν(x) = A_n(x) ω_{ν, c}(x) + B_n(x) ω_{ν + 1, c}(x)` along
the stepline `steplineIndex 2 n` for the modified Bessel pair `(I_ν, I_{ν + 1})`. -/
def besselITypeIFunction (ν c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  typeIFunction (fun j : Fin 2 ↦ fun y : ℝ ↦ besselIWeight (ν + (j : ℕ)) c y)
    (typeIMOP (besselIPair ν c) (steplineIndex 2 n)) x

/-- Definitional unfolding of `besselITypeIFunction`. -/
lemma besselITypeIFunction_def (ν c : ℝ) (n : ℕ) (x : ℝ) :
    besselITypeIFunction ν c n x =
      typeIFunction (fun j : Fin 2 ↦ fun y : ℝ ↦ besselIWeight (ν + (j : ℕ)) c y)
        (typeIMOP (besselIPair ν c) (steplineIndex 2 n)) x := by rw [besselITypeIFunction]

@[simp, grind =] lemma besselITypeIFunction_zero (ν c x : ℝ) :
    besselITypeIFunction ν c 0 x = 0 := by simp [besselITypeIFunction_def, steplineIndex_zero]

private lemma besselITypeIFunction_of_nonpos (ν c : ℝ) (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    besselITypeIFunction ν c n x = 0 := by
  simp [besselITypeIFunction_def, typeIFunction_def, besselIWeight_of_nonpos _ _ hx]

/-- **Property 4** four-term recurrence for normalized Type I functions `Q_n^ν` (`1 ≤ n`). -/
theorem typeIFunction_besselIPair_recurrence {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    x * besselITypeIFunction ν c n x =
      besselITypeIFunction ν c (n - 1) x +
        besselIRecB ν c (n - 1) * besselITypeIFunction ν c n x +
        besselIRecC ν c n * besselITypeIFunction ν c (n + 1) x +
        besselIRecD c (n + 1) * besselITypeIFunction ν c (n + 2) x := by
  have hrec := typeIFunction_stepline_recurrence (hr := by omega)
    (w := fun j : Fin 2 ↦ fun y : ℝ ↦ besselIWeight (ν + (j : ℕ)) c y) hn
    (fun m _ ↦ isNormalMultiIndex_besselIPair_stepline hc m hν) x
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero,
    Nat.add_sub_cancel] at hrec
  rw [show n + 2 - 1 = n + 1 by omega, steplineRecCoeff_besselIPair_zero hν hc (n - 1),
    steplineRecCoeff_besselIPair_one hν hc n, steplineRecCoeff_besselIPair_two hν hc (n + 1)]
    at hrec
  simpa [besselITypeIFunction_def, add_assoc] using hrec

private lemma integral_besselITypeIFunction_eq_typeIPairing {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (n : ℕ) (f : ℝ[X]) :
    ∫ x : ℝ, f.eval x * besselITypeIFunction ν c n x =
      typeIPairing (besselIPair ν c) (typeIMOP (besselIPair ν c) (steplineIndex 2 n)) f.eval := by
  have hmom := hasFiniteMoments_besselIPair hν hc; simp_rw [besselITypeIFunction_def]
  refine integral_mul_typeIFunction_eq_typeIPairing (μ₀ := volume)
    (fun j ↦ by fin_cases j <;> simp [besselIMeasure_def])
    (fun j ↦ (measurable_besselIWeight _ c).aemeasurable)
    (fun j ↦ Eventually.of_forall fun x ↦
      besselIWeight_nonneg (by fin_cases j <;> simp <;> linarith) c x)
    _ (fun j ↦ integrable_mul_eval_of_hasFiniteMoments (hmom j) f _)

private lemma besselITypeIFunction_deriv_poly_mem {ν c : ℝ} (n : ℕ) :
    let A := typeIMOP (besselIPair (ν + 1) c) (steplineIndex 2 n)
    (A 0 + X * ((A 1).derivative - C c * A 1) ∈ degreeLT ℝ (steplineIndex 2 (n + 1) 0)) ∧
    ((A 0).derivative - C c * A 0 + A 1 - C (ν + 1) * ((A 1).derivative - C c * A 1) ∈
      degreeLT ℝ (steplineIndex 2 (n + 1) 1)) := by
  intro A; have h0 := typeIMOP_mem_degreeLT (besselIPair (ν + 1) c) (steplineIndex 2 n) 0
  have h1 := typeIMOP_mem_degreeLT (besselIPair (ν + 1) c) (steplineIndex 2 n) 1
  have h1c : (A 1).derivative - C c * A 1 ∈ degreeLT ℝ (steplineIndex 2 n 1) :=
    sub_mem (derivative_mem_degreeLT_self h1)
      (by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ h1)
  refine ⟨add_mem ?_ ?_, ?_⟩
  · exact degreeLT_mono
      (by rw [steplineIndex_two_fst_succ n]; exact steplineIndex_two_fst_le_snd_succ n) h0
  · rw [steplineIndex_two_fst_succ n, mem_degreeLT]
    have hlt := mem_degreeLT.mp h1c
    rcases eq_or_ne ((A 1).derivative - C c * A 1) 0 with h00 | hne
    · simp [h00]
    · refine (degree_mul_le _ _).trans_lt ?_; rw [degree_X, degree_eq_natDegree hne]
      have : ((A 1).derivative - C c * A 1).natDegree < steplineIndex 2 n 1 := by
        rwa [degree_eq_natDegree hne, Nat.cast_lt] at hlt
      exact_mod_cast (by omega : 1 + ((A 1).derivative - C c * A 1).natDegree <
        steplineIndex 2 n 1 + 1)
  · rw [steplineIndex_two_snd_succ n]
    have h1c' := degreeLT_mono (steplineIndex_two_snd_le_fst n) h1c
    have h1' := degreeLT_mono (steplineIndex_two_snd_le_fst n) h1
    exact sub_mem (add_mem (sub_mem (derivative_mem_degreeLT_self h0)
      (by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ h0)) h1')
      (by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ h1c')

private lemma hasDerivAt_besselITypeIFunction_raw {ν c : ℝ} (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let A := typeIMOP (besselIPair (ν + 1) c) (steplineIndex 2 n)
    let U₀ := A 0 + X * ((A 1).derivative - C c * A 1)
    let U₁ := (A 0).derivative - C c * A 0 + A 1 - C (ν + 1) * ((A 1).derivative - C c * A 1)
    HasDerivAt (besselITypeIFunction (ν + 1) c n)
      (U₀.eval t * besselIWeight ν c t + U₁.eval t * besselIWeight (ν + 1) c t) t := by
  intro A U₀ U₁
  rw [show besselITypeIFunction (ν + 1) c n = fun s : ℝ ↦ (A 0).eval s *
      besselIWeight (ν + 1) c s + (A 1).eval s * besselIWeight (ν + 2) c s by
    ext s; simp [besselITypeIFunction_def, typeIFunction_def, Fin.sum_univ_two, A,
      show ν + 1 + 1 = ν + 2 by ring]]
  have hd0 := ((A 0).hasDerivAt t).mul (hasDerivAt_besselIWeight_add_one ν c ht)
  have hd1 := ((A 1).hasDerivAt t).mul (hasDerivAt_besselIWeight_add_one (ν + 1) c ht)
  rw [show ν + 1 + 1 = ν + 2 by ring] at hd1; refine (hd0.add hd1).congr_deriv ?_
  rw [besselIWeight_add_two ν c ht]
  simp only [U₀, U₁, eval_add, eval_sub, eval_mul, eval_X, eval_C]; ring

private lemma besselITypeIFunction_deriv_int {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (n k : ℕ) :
    let A := typeIMOP (besselIPair (ν + 1) c) (steplineIndex 2 n)
    let U₀ := A 0 + X * ((A 1).derivative - C c * A 1)
    let U₁ := (A 0).derivative - C c * A 0 + A 1 - C (ν + 1) * ((A 1).derivative - C c * A 1)
    ∫ t in Ioi (0 : ℝ), (U₀.eval t * besselIWeight ν c t +
        U₁.eval t * besselIWeight (ν + 1) c t) * t ^ k =
      if k = 0 then (0 : ℝ) else -(k : ℝ) *
        ((∫ t in Ioi (0 : ℝ), (A 0).eval t * t ^ (k - 1) * besselIWeight (ν + 1) c t) +
          ∫ t in Ioi (0 : ℝ), (A 1).eval t * t ^ (k - 1) * besselIWeight (ν + 2) c t) := by
  intro A U₀ U₁; have hμ1 : -1 < ν + 1 := by linarith
  have hμ2 : -1 < ν + 2 := by linarith
  have hQ_eq : besselITypeIFunction (ν + 1) c n = fun t : ℝ ↦
      (A 0).eval t * besselIWeight (ν + 1) c t +
        (A 1).eval t * besselIWeight (ν + 2) c t := by
    ext t; simp [besselITypeIFunction_def, typeIFunction_def, Fin.sum_univ_two, A,
      show ν + 1 + 1 = ν + 2 by ring]
  let f : ℝ → ℝ := fun t ↦ besselITypeIFunction (ν + 1) c n t * t ^ k
  let g1 : ℝ → ℝ := fun t ↦
    (U₀.eval t * besselIWeight ν c t + U₁.eval t * besselIWeight (ν + 1) c t) * t ^ k
  let g2 : ℝ → ℝ := fun t ↦ if k = 0 then 0 else (k : ℝ) * ((A 0).eval t * t ^ (k - 1) *
    besselIWeight (ν + 1) c t + (A 1).eval t * t ^ (k - 1) * besselIWeight (ν + 2) c t)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (g1 t + g2 t) t := fun t ht ↦ by
    have hdt : HasDerivAt (besselITypeIFunction (ν + 1) c n)
        (U₀.eval t * besselIWeight ν c t + U₁.eval t * besselIWeight (ν + 1) c t) t :=
      hasDerivAt_besselITypeIFunction_raw n (mem_Ioi.mp ht)
    refine (hdt.mul (hasDerivAt_pow k t)).congr_deriv ?_; rw [hQ_eq]; rcases k with _ | k'
    · simp [g1, g2]
    · simp only [g1, g2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have hgt : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_eval_mul_pow_besselIWeight_add_one_nhdsGT_zero (c := c) hν (A 0) k).add
      (tendsto_eval_mul_pow_besselIWeight_add_one_nhdsGT_zero (c := c) hμ1 (A 1) k)
    rw [add_zero] at h0
    exact h0.congr fun t ↦ by dsimp only [f]; rw [hQ_eq, show ν + 1 + 1 = ν + 2 by ring]; ring
  have htop : Tendsto f atTop (𝓝 0) := by
    have h0 := (tendsto_eval_mul_besselIWeight_atTop hμ1 hc (A 0 * X ^ k)).add
      (tendsto_eval_mul_besselIWeight_atTop hμ2 hc (A 1 * X ^ k))
    rw [add_zero] at h0
    exact h0.congr fun t ↦ by
      dsimp only [f]; rw [hQ_eq]; simp only [eval_mul, eval_pow, eval_X]; ring
  have hg1_int : IntegrableOn g1 (Ioi 0) :=
    ((integrableOn_eval_pow_besselIWeight hν hc U₀ k).add
      (integrableOn_eval_pow_besselIWeight hμ1 hc U₁ k)).congr_fun
      (fun t _ ↦ by dsimp [g1]; ring) measurableSet_Ioi
  have hg2_int : IntegrableOn g2 (Ioi 0) := by
    rcases k with _ | k'
    · simp [g2]
    · refine ((integrableOn_cmul_eval_pow_besselIWeight hμ1 hc (k' + 1 : ℝ) (A 0) k').add
          (integrableOn_cmul_eval_pow_besselIWeight hμ2 hc (k' + 1 : ℝ) (A 1) k')).congr_fun
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply, g2]; rw [ite_eq_right (Nat.succ_ne_zero k')]
      simp only [Nat.add_sub_cancel]; push_cast; ring
  have hftc := integral_Ioi_deriv_eq_zero_of_zero
    (by simp [f, besselITypeIFunction_of_nonpos _ _ _ le_rfl]) hgt hderiv
    (hg1_int.add hg2_int) htop
  rw [integral_add hg1_int hg2_int] at hftc; rcases k with _ | k'
  · simp only [↓reduceIte]; rwa [show ∫ t in Ioi (0 : ℝ), g2 t = 0 by simp [g2], add_zero] at hftc
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    rw [show ∫ t in Ioi (0 : ℝ), g2 t = ((k' : ℝ) + 1) *
        ((∫ t in Ioi (0 : ℝ), (A 0).eval t * t ^ k' * besselIWeight (ν + 1) c t) +
          ∫ t in Ioi (0 : ℝ), (A 1).eval t * t ^ k' * besselIWeight (ν + 2) c t) by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ ((k' : ℝ) + 1) *
          ((A 0).eval t * t ^ k' * besselIWeight (ν + 1) c t +
            (A 1).eval t * t ^ k' * besselIWeight (ν + 2) c t)) fun t _ ↦ by
        simp only [g2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one],
        integral_const_mul, integral_add (integrableOn_eval_pow_besselIWeight hμ1 hc (A 0) k')
          (integrableOn_eval_pow_besselIWeight hμ2 hc (A 1) k')]] at hftc; linarith

/-- **Property 3 (Repaired)** for normalized Type I functions `Q_n^ν`: for `1 ≤ n`, `-1 < ν`,
`0 < c`, and `0 < x`, `(Q_n^{ν + 1})'(x) = -n * Q_{n + 1}^ν(x)`. -/
theorem hasDerivAt_besselITypeIFunction {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselITypeIFunction (ν + 1) c n)
      (-(n : ℝ) * besselITypeIFunction ν c (n + 1) x) x := by
  have hμ1 : -1 < ν + 1 := by linarith
  have hμ2 : -1 < ν + 2 := by linarith
  let A := typeIMOP (besselIPair (ν + 1) c) (steplineIndex 2 n)
  let U₀ : ℝ[X] := A 0 + X * ((A 1).derivative - C c * A 1)
  let U₁ : ℝ[X] := (A 0).derivative - C c * A 0 + A 1 - C (ν + 1) * ((A 1).derivative - C c * A 1)
  let W : Fin 2 → ℝ[X] := ![C (-(n : ℝ)⁻¹) * U₀, C (-(n : ℝ)⁻¹) * U₁]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hA_norm := isNormalizedTypeIMOP_typeIMOP (isNormalMultiIndex_besselIPair_stepline hc n hμ1)
    (by rw [multiIndexNorm_steplineIndex (by omega)]; exact hn)
  have hU_mem := besselITypeIFunction_deriv_poly_mem (ν := ν) (c := c) n
  have hW_norm : IsNormalizedTypeIMOP (besselIPair ν c) (steplineIndex 2 (n + 1)) W := by
    have hmom := hasFiniteMoments_besselIPair hν hc
    have hnorm_eq := multiIndexNorm_steplineIndex (r := 2) (by omega) (n + 1)
    rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hmom (by omega),
      isTypeIMOP_iff_of_hasFiniteMoments hmom]
    have hsum_k (k : ℕ) : ∑ j : Fin 2, ∫ t : ℝ, (W j).eval t * t ^ k ∂besselIPair ν c j =
        -(n : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), (U₀.eval t * besselIWeight ν c t +
          U₁.eval t * besselIWeight (ν + 1) c t) * t ^ k := by
      rw [Fin.sum_univ_two]
      simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, besselIPair_zero, besselIPair_one,
        ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hν c,
        ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ1 c]
      have hmul_int (μ : ℝ) (q : ℝ[X]) :
          ∫ t in Ioi (0 : ℝ), (C (-(n : ℝ)⁻¹) * q).eval t * t ^ k * besselIWeight μ c t =
            -(n : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), q.eval t * t ^ k * besselIWeight μ c t := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          simp only [eval_mul, eval_C]; ring
      rw [hmul_int ν U₀, hmul_int (ν + 1) U₁, ← mul_add, ← integral_add
        (integrableOn_eval_pow_besselIWeight hν hc U₀ k)
        (integrableOn_eval_pow_besselIWeight hμ1 hc U₁ k)]
      exact congrArg (-(n : ℝ)⁻¹ * ·) (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring)
    refine ⟨⟨fun j ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
    · fin_cases j
      · dsimp [W]; rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hU_mem.1
      · dsimp [W]; rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hU_mem.2
    · rw [hnorm_eq] at hk; rw [hsum_k k, besselITypeIFunction_deriv_int hν hc n k]
      rcases k with _ | k'
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hsumA := hA_norm.isTypeIMOP.sum_integral_mul_pow
          (by rw [multiIndexNorm_steplineIndex (by omega)]; omega : k' + 1 < _)
        rw [Fin.sum_univ_two] at hsumA; simp only [besselIPair_zero, besselIPair_one] at hsumA
        rw [← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ1 c,
          show ν + 1 + 1 = ν + 2 by ring,
          ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ2 c] at hsumA
        change -(n : ℝ)⁻¹ * (-((k' + 1 : ℕ) : ℝ) * _) = 0
        rw [show (∫ t in Ioi (0 : ℝ), (A 0).eval t * t ^ k' * besselIWeight (ν + 1) c t) +
            ∫ t in Ioi (0 : ℝ), (A 1).eval t * t ^ k' * besselIWeight (ν + 2) c t = 0 from
          hsumA, mul_zero, mul_zero]
    · rw [hnorm_eq, Nat.add_sub_cancel, hsum_k n, besselITypeIFunction_deriv_int hν hc n n,
        ite_eq_right (by omega : n ≠ 0)]
      have htopA := hA_norm.sum_integral_mul_top
      rw [multiIndexNorm_steplineIndex (by omega), Fin.sum_univ_two] at htopA
      simp only [besselIPair_zero, besselIPair_one] at htopA
      rw [← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ1 c,
        show ν + 1 + 1 = ν + 2 by ring,
        ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ2 c] at htopA
      rw [show (∫ t in Ioi (0 : ℝ), (A 0).eval t * t ^ (n - 1) * besselIWeight (ν + 1) c t) +
          ∫ t in Ioi (0 : ℝ), (A 1).eval t * t ^ (n - 1) * besselIWeight (ν + 2) c t = 1 from
        htopA, mul_one, neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ hn_ne]
  have hW_eq := eq_typeIMOP_of_isNormalizedTypeIMOP
    (isNormalMultiIndex_besselIPair_stepline hc (n + 1) hν) hW_norm
  have hraw : HasDerivAt (besselITypeIFunction (ν + 1) c n)
      (U₀.eval x * besselIWeight ν c x + U₁.eval x * besselIWeight (ν + 1) c x) x :=
    hasDerivAt_besselITypeIFunction_raw n hx
  refine hraw.congr_deriv ?_
  have hU_eq (j : Fin 2) (Uj : ℝ[X]) (hj : W j = C (-(n : ℝ)⁻¹) * Uj) :
      Uj = C (-(n : ℝ)) * typeIMOP (besselIPair ν c) (steplineIndex 2 (n + 1)) j := by
    have hc' := congrFun hW_eq j; rw [hj] at hc'
    rw [← hc', ← mul_assoc, ← C_mul, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hn_ne, map_one,
      one_mul]
  rw [hU_eq 0 U₀ rfl, hU_eq 1 U₁ rfl]
  simp only [besselITypeIFunction_def, typeIFunction_def, Fin.sum_univ_two, eval_mul, eval_C,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]; ring

private lemma typeIMOP_besselIPair_one {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    typeIMOP (besselIPair ν c) (steplineIndex 2 1) =
      ![C (c ^ (ν + 1) * Real.exp (-1 / c)), 0] := by
  have hmom := hasFiniteMoments_besselIPair hν hc
  have h1n : 1 ≤ multiIndexNorm (steplineIndex 2 1) := by
    rw [multiIndexNorm_steplineIndex (by omega)]
  refine (eq_typeIMOP_of_isNormalizedTypeIMOP
    (isNormalMultiIndex_besselIPair_stepline hc 1 hν) ?_).symm
  rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hmom h1n]
  rw [isTypeIMOP_iff_of_hasFiniteMoments hmom]; refine ⟨⟨fun j ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
  · fin_cases j
    · exact mem_degreeLT.mpr (degree_C_le.trans_lt (by simp [steplineIndex_def]))
    · simp [steplineIndex_def]
  · rw [multiIndexNorm_steplineIndex (by omega)] at hk; omega
  · rw [multiIndexNorm_steplineIndex (by omega), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, eval_zero, integral_zero,
      add_zero, Nat.sub_self, pow_zero, mul_one, besselIPair_zero]
    rw [show (fun _ : ℝ ↦ c ^ (ν + 1) * Real.exp (-1 / c)) =
        fun _ ↦ (c ^ (ν + 1) * Real.exp (-1 / c)) * 1 by ext; ring,
      integral_const_mul, integral_besselIMeasure_one hν hc,
      mul_mul_mul_comm, ← Real.rpow_add hc, ← Real.exp_add, add_neg_cancel, Real.rpow_zero,
      show -1 / c + 1 / c = 0 by ring, Real.exp_zero, mul_one]

private lemma typeIMOP_besselIPair_two {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    typeIMOP (besselIPair ν c) (steplineIndex 2 2) =
      ![C (-(c ^ (ν + 2) * Real.exp (-1 / c))), C (c ^ (ν + 3) * Real.exp (-1 / c))] := by
  have hmom := hasFiniteMoments_besselIPair hν hc; have hμ1 : -1 < ν + 1 := by linarith
  have hexp_pow (a b : ℝ) :
      c ^ a * Real.exp (-1 / c) * (c ^ b * Real.exp (1 / c)) = c ^ (a + b) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hc, ← Real.exp_add, show -1 / c + 1 / c = 0 by ring,
      Real.exp_zero, mul_one]
  refine (eq_typeIMOP_of_isNormalizedTypeIMOP
    (isNormalMultiIndex_besselIPair_stepline hc 2 hν) ?_).symm
  rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hmom
      (by rw [multiIndexNorm_steplineIndex (by omega)]; omega),
    isTypeIMOP_iff_of_hasFiniteMoments hmom]
  refine ⟨⟨fun j ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
  · fin_cases j <;> exact mem_degreeLT.mpr (degree_C_le.trans_lt (by simp [steplineIndex_def]))
  · rw [multiIndexNorm_steplineIndex (by omega)] at hk; obtain rfl : k = 0 := by omega
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, pow_zero, mul_one,
      besselIPair_zero, besselIPair_one]
    rw [show (fun _ : ℝ ↦ -(c ^ (ν + 2) * Real.exp (-1 / c))) =
        fun _ ↦ -(c ^ (ν + 2) * Real.exp (-1 / c)) * 1 by ext; ring,
      show (fun _ : ℝ ↦ c ^ (ν + 3) * Real.exp (-1 / c)) =
        fun _ ↦ (c ^ (ν + 3) * Real.exp (-1 / c)) * 1 by ext; ring,
      integral_const_mul, integral_const_mul, integral_besselIMeasure_one hν hc,
      integral_besselIMeasure_one hμ1 hc, neg_mul, hexp_pow (ν + 2) (-(ν + 1)),
      hexp_pow (ν + 3) (-(ν + 1 + 1)), show ν + 2 + -(ν + 1) = 1 by ring,
      show ν + 3 + -(ν + 1 + 1) = 1 by ring]; simp
  · rw [multiIndexNorm_steplineIndex (by omega), show (2 - 1 : ℕ) = 1 by rfl, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, pow_one, besselIPair_zero,
      besselIPair_one]
    rw [integral_const_mul, integral_const_mul, integral_id_besselIMeasure hν hc,
      integral_id_besselIMeasure hμ1 hc]
    have hmul (r s : ℝ) (hrs : r + -s = -1) (t : ℝ) : c ^ r * Real.exp (-1 / c) *
        (c ^ (-s) * t * Real.exp (1 / c)) = c⁻¹ * t := by
      rw [show c ^ (-s) * t * Real.exp (1 / c) = (c ^ (-s) * Real.exp (1 / c)) * t by ring,
        ← mul_assoc, hexp_pow, hrs, Real.rpow_neg_one]
    rw [neg_mul, hmul (ν + 2) (ν + 3) (by ring), hmul (ν + 3) (ν + 1 + 3) (by ring)]
    field_simp [hc.ne']; ring

/-- Exact evaluation witness `Q_2^0(1) < 0` at `c = 1` (since `I_1(2) < I_0(2)`). -/
lemma besselITypeIFunction_zero_one_two_at_one_lt_zero : besselITypeIFunction 0 1 2 1 < 0 := by
  have h2 := typeIMOP_besselIPair_two (ν := 0) (c := 1) (by norm_num) (by norm_num)
  have hval : besselITypeIFunction 0 1 2 1 =
      Real.exp (-2) * (Real.besselI 1 2 - Real.besselI 0 2) := by
    rw [besselITypeIFunction_def, typeIFunction_def, h2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_C, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, add_zero, zero_add]
    rw [besselIWeight_of_pos (0 : ℝ) (1 : ℝ) (by norm_num),
      besselIWeight_of_pos (1 : ℝ) (1 : ℝ) (by norm_num)]; norm_num
    rw [show -(Real.exp (-1) * (Real.besselI 0 2 * Real.exp (-1))) +
        Real.exp (-1) * (Real.besselI 1 2 * Real.exp (-1)) =
        (Real.exp (-1) * Real.exp (-1)) * (Real.besselI 1 2 - Real.besselI 0 2) by ring,
      ← Real.exp_add, show (-1 : ℝ) + -1 = -2 by norm_num]
  have hI0 := Real.hasSum_besselI_natCast 0 2; have hI1 := Real.hasSum_besselI_natCast 1 2
  simp only [Nat.cast_zero] at hI0; simp only [Nat.cast_one] at hI1
  have hlt : Real.besselI 1 2 < Real.besselI 0 2 :=
    hasSum_lt (i := 1) (fun j ↦ by norm_num; gcongr; exact Nat.le_succ j)
      (by norm_num [Nat.factorial]) hI1 hI0
  rw [hval]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hlt)

/-- **Paper Property 3 counterexample for Type I functions**: the unscaled paper sign
`(Q_n^{ν + 1})'(x) = Q_{n + 1}^ν(x)` fails already at `n = 1, ν = 0, c = 1, x = 1`. -/
theorem not_hasDerivAt_besselITypeIFunction_paper :
    ¬ HasDerivAt (besselITypeIFunction 1 1 1) (besselITypeIFunction 0 1 2 1) 1 := by
  intro h
  have hrep := hasDerivAt_besselITypeIFunction (ν := 0) (c := 1) (by norm_num) (by norm_num)
    (n := 1) le_rfl (x := 1) (by norm_num)
  simp only [zero_add, Nat.cast_one, neg_mul, one_mul] at hrep
  exact besselITypeIFunction_zero_one_two_at_one_lt_zero.ne (by linarith [h.unique hrep])

/-- Universal `¬ ∀` refutation of the printed Type I `Property 3` raising-lowering identity
(`arXiv:2309.11864v1`, Section 2.3, line 255). -/
theorem not_forall_hasDerivAt_besselITypeIFunction_paper :
    ¬ ∀ (ν c : ℝ) (n : ℕ) (x : ℝ), -1 < ν → 0 < c → 1 ≤ n → 0 < x →
      HasDerivAt (besselITypeIFunction (ν + 1) c n)
        (besselITypeIFunction ν c (n + 1) x) x :=
  fun h ↦ not_hasDerivAt_besselITypeIFunction_paper
    (by simpa using h 0 1 1 1 (by norm_num) one_pos le_rfl zero_lt_one)

/-- Derivative version of `not_hasDerivAt_besselITypeIFunction_paper`:
`deriv (besselITypeIFunction 1 1 1) 1 ≠ besselITypeIFunction 0 1 2 1`. -/
theorem deriv_besselITypeIFunction_ne_paper :
    deriv (besselITypeIFunction 1 1 1) 1 ≠ besselITypeIFunction 0 1 2 1 := by
  have hrep := (hasDerivAt_besselITypeIFunction (ν := 0) (c := 1) (by norm_num) (by norm_num)
    (n := 1) le_rfl (x := 1) (by norm_num)).deriv
  simp only [zero_add, Nat.cast_one, neg_mul, one_mul] at hrep
  rw [hrep]; intro heq; exact besselITypeIFunction_zero_one_two_at_one_lt_zero.ne (by linarith)

private lemma integrable_eval_mul_besselITypeIFunction {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (n : ℕ) (f : ℝ[X]) : Integrable (fun x : ℝ ↦ f.eval x * besselITypeIFunction ν c n x) := by
  have hIoi (μ : ℝ) (hμ : -1 < μ) (q : ℝ[X]) :
      Integrable (fun x : ℝ ↦ q.eval x * besselIWeight μ c x) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun x hx ↦ by simp [besselIWeight_of_nonpos _ _ (mem_Iic.mp hx)])
      measurableSet_Iic, integrableOn_eval_mul_besselIWeight hμ hc q⟩
  let A := typeIMOP (besselIPair ν c) (steplineIndex 2 n)
  rw [show (fun x : ℝ ↦ f.eval x * besselITypeIFunction ν c n x) = fun x ↦
    (f * A 0).eval x * besselIWeight ν c x +
      (f * A 1).eval x * besselIWeight (ν + 1) c x by
    ext x; simp [besselITypeIFunction_def, typeIFunction_def, Fin.sum_univ_two, A]; ring]
  exact (hIoi ν hν (f * A 0)).add (hIoi (ν + 1) (by linarith) (f * A 1))

/-- **No simultaneous rescaling for Property 3 + Property 4**: no scaling `β : ℕ → ℝ → ℝ` with
`β 1 0 ≠ 0` can simultaneously make `β n ν * Q_n^ν` satisfy the unscaled Property 3 raising
identity `(Q̃_n^{ν+1})' = Q̃_{n+1}^ν` (at `n = 1, 2`, `ν = 0`) and the unscaled Property 4
four-term recurrence coefficients `(b_{n-1}, c_n, d_{n+1})` (at `n = 1`, `ν ∈ {0, 1}`). -/
theorem not_exists_scaling_prop3_prop4_besselI :
    ¬ ∃ β : ℕ → ℝ → ℝ, β 1 0 ≠ 0 ∧
      (∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ ↦ β 1 1 * besselITypeIFunction 1 1 1 t)
        (β 2 0 * besselITypeIFunction 0 1 2 x) x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ ↦ β 2 1 * besselITypeIFunction 1 1 2 t)
        (β 3 0 * besselITypeIFunction 0 1 3 x) x) ∧
      (∀ ν ∈ ({0, 1} : Set ℝ), ∀ x : ℝ, 0 < x →
        x * (β 1 ν * besselITypeIFunction ν 1 1 x) =
          β 0 ν * besselITypeIFunction ν 1 0 x +
            besselIRecB ν 1 0 * (β 1 ν * besselITypeIFunction ν 1 1 x) +
            besselIRecC ν 1 1 * (β 2 ν * besselITypeIFunction ν 1 2 x) +
            besselIRecD 1 2 * (β 3 ν * besselITypeIFunction ν 1 3 x)) := by
  rintro ⟨β, hβ0, hp3_1, hp3_2, hp4⟩
  have hpair_step (ν : ℝ) (hν : -1 < ν) (k m : ℕ) (hm : 1 ≤ m) :
      ∫ x : ℝ, (typeIIMOP (besselIPair ν 1) (steplineIndex 2 k)).eval x *
          besselITypeIFunction ν 1 m x = if m = k + 1 then 1 else 0 := by
    rw [integral_besselITypeIFunction_eq_typeIPairing hν one_pos]
    exact typeIPairing_stepline (by omega : 1 ≤ 2) hm
      (isNormalMultiIndex_besselIPair_stepline one_pos k hν)
      (isNormalMultiIndex_besselIPair_stepline one_pos m hν)
  have hp4_diff (ν : ℝ) (hν : -1 < ν) (hmem : ν ∈ ({0, 1} : Set ℝ)) (x : ℝ) :
      besselIRecC ν 1 1 * (β 2 ν - β 1 ν) * besselITypeIFunction ν 1 2 x +
        besselIRecD 1 2 * (β 3 ν - β 1 ν) * besselITypeIFunction ν 1 3 x = 0 := by
    rcases le_or_gt x 0 with hx | hx
    · simp [besselITypeIFunction_of_nonpos _ _ _ hx]
    · have htrue := typeIFunction_besselIPair_recurrence hν one_pos (n := 1) le_rfl x
      have hpaper := hp4 ν hmem x hx
      simp only [Nat.sub_self, besselITypeIFunction_zero, mul_zero, zero_add] at htrue hpaper
      norm_num at htrue; linear_combination -(hpaper - β 1 ν * htrue)
  have hp4_extract (ν : ℝ) (hν : -1 < ν) (hmem : ν ∈ ({0, 1} : Set ℝ)) :
      besselIRecC ν 1 1 * (β 2 ν - β 1 ν) = 0 := by
    let P1 := typeIIMOP (besselIPair ν 1) (steplineIndex 2 1)
    have hint : ∫ x : ℝ, P1.eval x * (besselIRecC ν 1 1 * (β 2 ν - β 1 ν) *
        besselITypeIFunction ν 1 2 x +
        besselIRecD 1 2 * (β 3 ν - β 1 ν) * besselITypeIFunction ν 1 3 x) = 0 := by
      simp_rw [hp4_diff ν hν hmem, mul_zero, integral_zero]
    rw [show (fun x : ℝ ↦ P1.eval x * (besselIRecC ν 1 1 * (β 2 ν - β 1 ν) *
          besselITypeIFunction ν 1 2 x +
          besselIRecD 1 2 * (β 3 ν - β 1 ν) * besselITypeIFunction ν 1 3 x)) =
        fun x ↦ (besselIRecC ν 1 1 * (β 2 ν - β 1 ν)) *
          (P1.eval x * besselITypeIFunction ν 1 2 x) + (besselIRecD 1 2 * (β 3 ν - β 1 ν)) *
          (P1.eval x * besselITypeIFunction ν 1 3 x) by ext x; ring,
      integral_add ((integrable_eval_mul_besselITypeIFunction hν one_pos 2 P1).const_mul _)
        ((integrable_eval_mul_besselITypeIFunction hν one_pos 3 P1).const_mul _),
      integral_const_mul, integral_const_mul, hpair_step ν hν 1 2 (by omega),
      hpair_step ν hν 1 3 (by omega)] at hint
    simpa using hint
  have h20 : β 2 0 = β 1 0 := sub_eq_zero.mp ((mul_eq_zero.mp
    (hp4_extract 0 (by norm_num) (by simp))).resolve_left (by norm_num [besselIRecC_def]))
  have h21 : β 2 1 = β 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (hp4_extract 1 (by norm_num) (by simp))).resolve_left (by norm_num [besselIRecC_def]))
  have h11 : -β 1 1 = β 2 0 := by
    have h2 := (hasDerivAt_besselITypeIFunction (ν := 0) (c := 1) (by norm_num) (by norm_num)
      (n := 1) le_rfl (x := 1) one_pos).const_mul (β 1 1)
    simp only [zero_add, Nat.cast_one, neg_mul, one_mul] at h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination h2.unique (by simpa using hp3_1 1 one_pos) :
      (-β 1 1 - β 2 0) * besselITypeIFunction 0 1 2 1 = 0)).resolve_right
      besselITypeIFunction_zero_one_two_at_one_lt_zero.ne)
  have hpair_zero (c₀ : ℝ) (hc₀ : ∀ x : ℝ, c₀ * besselITypeIFunction 0 1 3 x = 0) : c₀ = 0 := by
    let P2 := typeIIMOP (besselIPair 0 1) (steplineIndex 2 2)
    have hint : ∫ x : ℝ, P2.eval x * (c₀ * besselITypeIFunction 0 1 3 x) = 0 := by
      simp_rw [hc₀, mul_zero, integral_zero]
    rwa [show (fun x : ℝ ↦ P2.eval x * (c₀ * besselITypeIFunction 0 1 3 x)) =
        fun x ↦ c₀ * (P2.eval x * besselITypeIFunction 0 1 3 x) by ext x; ring,
      integral_const_mul, hpair_step 0 (by norm_num) 2 3 (by omega), ite_eq_left rfl, mul_one]
      at hint
  have h30 : β 3 0 = β 1 0 := by
    have h0 := hpair_zero (besselIRecD 1 2 * (β 3 0 - β 1 0)) fun x ↦ by
      have hx := hp4_diff 0 (by norm_num) (by simp) x
      rwa [h20, sub_self, mul_zero, zero_mul, zero_add] at hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num [besselIRecD_def]))
  have h21_eq : -2 * β 2 1 = β 3 0 := by
    have h0 := hpair_zero (-2 * β 2 1 - β 3 0) fun x ↦ by
      rcases le_or_gt x 0 with hx | hx
      · simp [besselITypeIFunction_of_nonpos _ _ _ hx]
      · have h2 := (hasDerivAt_besselITypeIFunction (ν := 0) (c := 1) (by norm_num) (by norm_num)
          (n := 2) (by omega) hx).const_mul (β 2 1)
        simp only [zero_add, Nat.cast_ofNat] at h2; linear_combination h2.unique (hp3_2 x hx)
    linarith
  apply hβ0; linarith

/-! ### Section 2: Section 6.2 Matrices, Golub–Welsch Instantiation, and Exact Witness -/

/-- Exact Type I base `2 × 2` matrix `A` for `besselIPair ν c` (`-1 < ν`, `0 < c`). -/
theorem steplineTypeIMatrix_besselIPair {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    steplineTypeIMatrix (besselIPair ν c) =
      Real.exp (-1 / c) • Matrix.of ![![c ^ (ν + 1), 0], ![-(c ^ (ν + 2)), c ^ (ν + 3)]] := by
  ext i j; rw [steplineTypeIMatrix_apply]
  have h1 := typeIMOP_besselIPair_one hν hc; have h2 := typeIMOP_besselIPair_two hν hc
  fin_cases i <;> fin_cases j <;> simp [h1, h2, mul_comm]

/-- Specialization `steplineTypeIMatrix (besselIPair 0 1) = exp (-1) • ![![1, 0], ![-1, 1]]`. -/
theorem steplineTypeIMatrix_besselIPair_zero_one :
    steplineTypeIMatrix (besselIPair 0 1) = Real.exp (-1) • Matrix.of ![![1, 0], ![-1, 1]] := by
  simpa using steplineTypeIMatrix_besselIPair (ν := 0) (c := 1) (by norm_num) one_pos

/-- Exact Type II moment matrix `D = steplineTypeIIMomentMatrix (besselIPair 0 1) =
exp 1 • ![![1, 0], ![1, 1]]`. -/
theorem steplineTypeIIMomentMatrix_besselIPair_zero_one :
    steplineTypeIIMomentMatrix (besselIPair 0 1) =
      Real.exp 1 • Matrix.of ![![1, 0], ![1, 1]] := by
  have hmul := steplineTypeIMatrix_mul_steplineTypeIIMomentMatrix (fun m (_ : m ≤ 2) ↦
    isNormalMultiIndex_besselIPair_stepline one_pos m (by norm_num) :
    ∀ m ≤ 2, IsNormalMultiIndex (besselIPair 0 1) (steplineIndex 2 m))
  rw [steplineTypeIMatrix_besselIPair_zero_one] at hmul
  have hinv := congrArg ((Real.exp 1 • Matrix.of ![![(1 : ℝ), 0], ![1, 1]]) * ·) hmul
  rwa [mul_one, ← Matrix.mul_assoc, show (Real.exp 1 • Matrix.of ![![(1 : ℝ), 0], ![1, 1]]) *
      (Real.exp (-1) • Matrix.of ![![1, 0], ![-1, 1]]) = 1 by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    one_mul] at hinv

/-- **Golub–Welsch theorem for the modified Bessel pair `(I_ν, I_{ν + 1})`**, specializing
`golubWelsch_simultaneous_quadrature` to `besselIPair ν c` for `1 ≤ N`, `-1 < ν`, `0 < c`. -/
theorem golubWelsch_besselIPair {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    (∀ x : ℝ,
      ((∃ v : Fin N → ℝ, v ≠ 0 ∧
          bandedHessenberg 2 (steplineRecCoeff (besselIPair ν c)) N *ᵥ v = x • v) ↔
        (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)).eval x = 0) ∧
      ((∃ u : Fin N → ℝ, u ≠ 0 ∧
          u ᵥ* bandedHessenberg 2 (steplineRecCoeff (besselIPair ν c)) N = x • u) ↔
        (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)).eval x = 0)) ∧
    (steplineTypeIMatrix (besselIPair ν c) * steplineTypeIIMomentMatrix (besselIPair ν c) = 1 ∧
      (steplineTypeIMatrix (besselIPair ν c))⁻¹ = steplineTypeIIMomentMatrix (besselIPair ν c)) ∧
    (∀ {x : ℝ} {u v : Fin N → ℝ},
      (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)).eval x = 0 →
      (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)).derivative.eval x ≠ 0 →
      u ≠ 0 → u ᵥ* bandedHessenberg 2 (steplineRecCoeff (besselIPair ν c)) N = x • u →
      v ⟨0, hN⟩ = 1 → bandedHessenberg 2 (steplineRecCoeff (besselIPair ν c)) N *ᵥ v = x • v →
      dotProduct u v ≠ 0 ∧
        simultaneousQuadWeight (besselIPair ν c 0)
            (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)) x =
          (steplineTypeIIMomentMatrix (besselIPair ν c) 0 0 * u ⟨0, hN⟩) / dotProduct u v ∧
        (∀ hN2 : 2 ≤ N,
          simultaneousQuadWeight (besselIPair ν c 1)
              (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)) x =
            (steplineTypeIIMomentMatrix (besselIPair ν c) 1 0 * u ⟨0, hN⟩ +
              steplineTypeIIMomentMatrix (besselIPair ν c) 1 1 * u ⟨1, hN2⟩) / dotProduct u v) ∧
        (N = 1 →
          simultaneousQuadWeight (besselIPair ν c 1)
              (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)) x =
            (steplineTypeIIMomentMatrix (besselIPair ν c) 1 0 * u ⟨0, hN⟩) / dotProduct u v)) :=
  golubWelsch_simultaneous_quadrature hN
    (fun m _ ↦ isNormalMultiIndex_besselIPair_stepline hc m hν)

/-- Exact Section 6.2 Golub–Welsch witness for `besselIPair 0 1` at `N = 2`: verifies
`H_2 = ![![2, 1], ![3, 4]]`, `P_2 = X ^ 2 - C 6 * X + 5`, `D = exp 1 • ![![1, 0], ![1, 1]]`,
eigenvalues `1` and `5`, right/left eigenvectors, exact weights `(3/4 e, 1/4 e)` and
`(1/2 e, 1/2 e)`, and Borges quadrature exactness on `X ^ 2` (`7 e` and `13 e`). -/
theorem golubWelsch_besselIPair_zero_one_witness (k : Fin 2) :
    let μ := besselIPair 0 1
    let P2 := typeIIMOP μ (steplineIndex 2 2)
    let H2 := bandedHessenberg 2 (steplineRecCoeff μ) 2
    let x : ℝ := ![1, 5] k
    let v : Fin 2 → ℝ := ![![1, -1], ![1, 3]] k
    let u : Fin 2 → ℝ := ![![3, -1], ![1, 1]] k
    P2 = X ^ 2 - C 6 * X + 5 ∧ H2 = Matrix.of ![![2, 1], ![3, 4]] ∧
      (steplineTypeIMatrix μ)⁻¹ = Real.exp 1 • Matrix.of ![![1, 0], ![1, 1]] ∧
      H2 *ᵥ v = x • v ∧ u ᵥ* H2 = x • u ∧ dotProduct u v = 4 ∧
      simultaneousQuadWeight (μ 0) P2 x = ![(3 / 4) * Real.exp 1, (1 / 4) * Real.exp 1] k ∧
      simultaneousQuadWeight (μ 1) P2 x = ![(1 / 2) * Real.exp 1, (1 / 2) * Real.exp 1] k ∧
      (∑ j : Fin 2, simultaneousQuadWeight (μ 0) P2 (![1, 5] j) * (![1, 5] j) ^ 2 =
        ∫ t : ℝ, t ^ 2 ∂(μ 0)) ∧
      (∑ j : Fin 2, simultaneousQuadWeight (μ 1) P2 (![1, 5] j) * (![1, 5] j) ^ 2 =
        ∫ t : ℝ, t ^ 2 ∂(μ 1)) := by
  intro μ P2 H2 x v u
  have hC_nat (m : ℕ) : (C (m : ℝ) : ℝ[X]) = (m : ℝ[X]) := by simp
  have hP2_eq : P2 = X ^ 2 - C 6 * X + 5 := by
    rw [show P2 = typeIIMOP μ (steplineIndex 2 2) from rfl,
      typeIIMOP_besselIPair_stepline one_pos 2 (by norm_num), besselISteplinePoly_succ,
      besselISteplinePoly_succ, besselISteplinePoly_zero,
      show besselIRecB 0 1 0 = 2 by rw [besselIRecB_def]; norm_num,
      show besselIRecB 0 1 1 = 4 by rw [besselIRecB_def]; norm_num,
      show besselIRecC 0 1 1 = 3 by rw [besselIRecC_def]; norm_num,
      besselIRecC_zero, besselIRecD_zero, besselIRecD_one]
    simp only [map_zero, zero_mul, sub_zero]
    rw [show (C (2 : ℝ) : ℝ[X]) = 2 by simpa using hC_nat 2,
      show (C (4 : ℝ) : ℝ[X]) = 4 by simpa using hC_nat 4,
      show (C (3 : ℝ) : ℝ[X]) = 3 by simpa using hC_nat 3,
      show (C (6 : ℝ) : ℝ[X]) = 6 by simpa using hC_nat 6]
    ring
  have hH2_eq : H2 = Matrix.of ![![2, 1], ![3, 4]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change bandedHessenberg 2 (steplineRecCoeff (besselIPair 0 1)) 2 0 0 = 2
      rw [bandedHessenberg_apply]
      simp only [Fin.val_zero, Nat.sub_zero]
      rw [ite_eq_right (by decide), ite_eq_left (by decide),
        steplineRecCoeff_besselIPair_zero (by norm_num) one_pos 0, besselIRecB_def]
      norm_num
    · change bandedHessenberg 2 (steplineRecCoeff (besselIPair 0 1)) 2 0 1 = 1
      rw [bandedHessenberg_apply]
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_add]
      simp
    · change bandedHessenberg 2 (steplineRecCoeff (besselIPair 0 1)) 2 1 0 = 3
      rw [bandedHessenberg_apply]
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero]
      rw [ite_eq_right (by decide), ite_eq_left (by decide),
        steplineRecCoeff_besselIPair_one (by norm_num) one_pos 1, besselIRecC_def]
      norm_num
    · change bandedHessenberg 2 (steplineRecCoeff (besselIPair 0 1)) 2 1 1 = 4
      rw [bandedHessenberg_apply]
      simp only [Fin.val_one, Nat.sub_self]
      rw [ite_eq_right (by decide), ite_eq_left (by decide),
        steplineRecCoeff_besselIPair_zero (by norm_num) one_pos 1, besselIRecB_def]
      norm_num
  have hP2_eq' : typeIIMOP (besselIPair 0 1) (steplineIndex 2 2) = X ^ 2 - C 6 * X + 5 := hP2_eq
  have hH2_eq' : bandedHessenberg 2 (steplineRecCoeff (besselIPair 0 1)) 2 =
      Matrix.of ![![2, 1], ![3, 4]] := hH2_eq
  obtain ⟨_, ⟨_, hinv⟩, hweights⟩ := golubWelsch_besselIPair (ν := 0) (c := 1) (by norm_num)
    one_pos (N := 2) (by omega)
  have hd : (typeIIMOP (besselIPair 0 1) (steplineIndex 2 2)).derivative = 2 * X - C 6 := by
    rw [hP2_eq']
    simp
    ring
  have hw (j : Fin 2) := hweights (x := ![1, 5] j) (u := ![![3, -1], ![1, 1]] j)
    (v := ![![1, -1], ![1, 3]] j) (by rw [hP2_eq']; fin_cases j <;> norm_num)
    (by rw [hd]; fin_cases j <;> simp <;> norm_num)
    (by fin_cases j <;> intro h0 <;> have h0' := congrFun h0 0 <;> norm_num at h0')
    (by rw [hH2_eq']; fin_cases j <;> ext i <;> fin_cases i <;>
        norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    (by fin_cases j <;> norm_num) (by rw [hH2_eq']; fin_cases j <;> ext i <;> fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hdot (j : Fin 2) : dotProduct (![![(3 : ℝ), -1], ![1, 1]] j) (![![1, -1], ![1, 3]] j) = 4 :=
    by fin_cases j <;> norm_num [dotProduct]
  have hw0 (j : Fin 2) : simultaneousQuadWeight (μ 0) P2 (![1, 5] j) =
      ![(3 / 4) * Real.exp 1, (1 / 4) * Real.exp 1] j := by
    have hj := (hw j).2.1
    rw [steplineTypeIIMomentMatrix_besselIPair_zero_one, hdot j] at hj
    rw [hj]
    fin_cases j <;> norm_num <;> ring
  have hw1 (j : Fin 2) : simultaneousQuadWeight (μ 1) P2 (![1, 5] j) =
      ![(1 / 2) * Real.exp 1, (1 / 2) * Real.exp 1] j := by
    have hj := (hw j).2.2.1 le_rfl
    rw [steplineTypeIIMomentMatrix_besselIPair_zero_one, hdot j] at hj
    rw [hj]
    fin_cases j <;> norm_num <;> ring
  have hsq (r : ℝ) (hr : -1 < r) : ∫ t : ℝ, t ^ 2 ∂besselIMeasure r 1 =
      ((r + 1) * (r + 2) + 2 * (r + 2) + 1) * Real.exp 1 := by
    rw [integral_sq_besselIMeasure hr one_pos]
    norm_num
  refine ⟨hP2_eq, hH2_eq, by rw [hinv, steplineTypeIIMomentMatrix_besselIPair_zero_one],
    ?_, ?_, hdot k, hw0 k, hw1 k, ?_, ?_⟩
  · rw [hH2_eq]
    fin_cases k <;> ext i <;> fin_cases i <;>
      norm_num [v, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hH2_eq]
    fin_cases k <;> ext i <;> fin_cases i <;>
      norm_num [u, x, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [Fin.sum_univ_two, hw0 0, hw0 1, show μ 0 = besselIMeasure 0 1 from besselIPair_zero 0 1,
      hsq 0 (by norm_num)]
    norm_num
    ring
  · rw [Fin.sum_univ_two, hw1 0, hw1 1, show μ 1 = besselIMeasure 1 1 by
      rw [show μ = besselIPair 0 1 from rfl, besselIPair_one]; norm_num, hsq 1 (by norm_num)]
    norm_num
    ring

end Papers.arxiv_2309_11864

end
