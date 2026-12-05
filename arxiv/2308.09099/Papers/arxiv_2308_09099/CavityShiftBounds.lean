module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.ExponentialCavity

/-!
# Cavity Temperature-Shift Perturbation Bounds for Exponential Spin Functionals

This module establishes $(2k)$-th moment concentration bounds for the centered-spin exponential
functionals $\langle \exp(\pm \beta' Z) \rangle_{\beta'}$ and
$\langle Z \exp(\pm \beta' Z) \rangle_{\beta'}$ uniformly over empirical species weights and
shifted cavity inverse temperatures $\beta' \in [0, \beta]$ satisfying $\beta - \beta' \le
\beta / N$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09099.even_pow_sum_fin_le`: $(2k)$-th moment subadditivity inequality for a
  finite sum of nonnegative random variables.
- `Papers.arxiv_2308_09099.cavity_exp_centered_diff_moment_le`: uniform $(2k)$-th moment bound
  for $\langle \exp(\pm \beta' Z) \rangle_{\beta'} - \exp(\frac{1}{2} \beta'^2 v_s(\beta'))$.
- `Papers.arxiv_2308_09099.cavity_id_mul_exp_centered_diff_moment_le`: uniform $(2k)$-th moment
  bound for $\langle Z \exp(\pm \beta' Z) \rangle_{\beta'} - (\pm \beta' v_s(\beta'))
  \exp(\frac{1}{2} \beta'^2 v_s(\beta'))$.

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Section 2):
- Uniform cavity-temperature bridge for `\label{cor:2}` (`main.tex:238-286`, `main.tex:470-482`):
  `cavity_exp_centered_diff_moment_le`, `cavity_id_mul_exp_centered_diff_moment_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology Matrix.Norms.L2Operator

/-! ### 1. Pointwise Exponential Shift Inequalities and Moment Subadditivity -/

section ShiftInequalities

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have hwlog : ∀ u v : ℝ, v ≤ u →
      |Real.exp u - Real.exp v| ≤ |u - v| * (Real.exp u + Real.exp v) := by
    intro u v hvu
    have hdiff_nn : 0 ≤ u - v := sub_nonneg.mpr hvu
    have hexp_le : Real.exp v ≤ Real.exp u := Real.exp_le_exp.mpr hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_nonneg hdiff_nn]
    have h1m : 1 - Real.exp (-(u - v)) ≤ u - v := by linarith [Real.add_one_le_exp (-(u - v))]
    have hmul : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (-(u - v))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hmul]
    calc Real.exp u * (1 - Real.exp (-(u - v)))
        ≤ Real.exp u * (u - v) := mul_le_mul_of_nonneg_left h1m (Real.exp_pos u).le
      _ ≤ (u - v) * (Real.exp u + Real.exp v) := by nlinarith [Real.exp_pos v]
  rcases le_total b a with h | h
  · exact hwlog a b h
  · rw [abs_sub_comm, abs_sub_comm a b, add_comm (Real.exp a)]
    exact hwlog b a h

private lemma abs_exp_beta_shift_le {β' β : ℝ} (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β)
    (sgn : ℝ) (hsgn : |sgn| = 1) (z : ℝ) :
    |Real.exp (sgn * β' * z) - Real.exp (sgn * β * z)| ≤
      2 * (β - β') *
        (Real.exp ((β + 1) * z) + Real.exp ((β - 1) * z) +
          Real.exp ((-β + 1) * z) + Real.exp ((-β - 1) * z)) := by
  have hexp_bound : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      Real.exp (sgn * t * z) ≤ Real.exp (β * z) + Real.exp (-β * z) := by
    intro t ht0 htle
    have habs : sgn * t * z ≤ |sgn * t * z| := le_abs_self _
    rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg ht0] at habs
    have hβz : t * |z| ≤ β * |z| := mul_le_mul_of_nonneg_right htle (abs_nonneg z)
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hβz habs
      linarith [Real.exp_le_exp.mpr (habs.trans hβz), Real.exp_pos (-β * z)]
    · rw [abs_of_nonpos hz] at hβz habs
      have hneg : β * (-z) = -β * z := by ring
      rw [hneg] at hβz
      linarith [Real.exp_le_exp.mpr (habs.trans hβz), Real.exp_pos (β * z)]
  have h1 := abs_exp_sub_exp_le (sgn * β' * z) (sgn * β * z)
  have hdiff : |sgn * β' * z - sgn * β * z| = (β - β') * |z| := by
    have hr : sgn * β' * z - sgn * β * z = -sgn * (β - β') * z := by ring
    rw [hr, abs_mul, abs_mul, abs_neg, hsgn, one_mul, abs_of_nonneg (by linarith)]
  rw [hdiff] at h1
  have hsum_e : Real.exp (sgn * β' * z) + Real.exp (sgn * β * z) ≤
      2 * (Real.exp (β * z) + Real.exp (-β * z)) :=
    by linarith [hexp_bound β' hβ'0 hβ'le, hexp_bound β (by linarith) le_rfl]
  have hz_e := abs_le_exp_add_exp_neg z
  calc |Real.exp (sgn * β' * z) - Real.exp (sgn * β * z)|
      ≤ ((β - β') * |z|) * (2 * (Real.exp (β * z) + Real.exp (-β * z))) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum_e (by positivity))
    _ ≤ ((β - β') * (Real.exp z + Real.exp (-z))) *
          (2 * (Real.exp (β * z) + Real.exp (-β * z))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz_e (by linarith)) (by positivity)
    _ = 2 * (β - β') *
          (Real.exp z * Real.exp (β * z) + Real.exp (-z) * Real.exp (β * z) +
            Real.exp z * Real.exp (-β * z) + Real.exp (-z) * Real.exp (-β * z)) := by ring
    _ = 2 * (β - β') *
          (Real.exp ((β + 1) * z) + Real.exp ((β - 1) * z) +
            Real.exp ((-β + 1) * z) + Real.exp ((-β - 1) * z)) := by
        have he1 : Real.exp z * Real.exp (β * z) = Real.exp ((β + 1) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-z) * Real.exp (β * z) = Real.exp ((β - 1) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have he3 : Real.exp z * Real.exp (-β * z) = Real.exp ((-β + 1) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have he4 : Real.exp (-z) * Real.exp (-β * z) = Real.exp ((-β - 1) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he1, he2, he3, he4]

private lemma abs_id_mul_exp_beta_shift_le {β' β : ℝ} (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β)
    (sgn : ℝ) (hsgn : |sgn| = 1) (z : ℝ) :
    |z * Real.exp (sgn * β' * z) - z * Real.exp (sgn * β * z)| ≤
      2 * (β - β') *
        (Real.exp ((β + 2) * z) + Real.exp ((β - 2) * z) +
          Real.exp ((-β + 2) * z) + Real.exp ((-β - 2) * z)) := by
  rw [← mul_sub, abs_mul]
  have hexp_bound : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      Real.exp (sgn * t * z) ≤ Real.exp (β * z) + Real.exp (-β * z) := by
    intro t ht0 htle
    have habs : sgn * t * z ≤ |sgn * t * z| := le_abs_self _
    rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg ht0] at habs
    have hβz : t * |z| ≤ β * |z| := mul_le_mul_of_nonneg_right htle (abs_nonneg z)
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hβz habs
      linarith [Real.exp_le_exp.mpr (habs.trans hβz), Real.exp_pos (-β * z)]
    · rw [abs_of_nonpos hz] at hβz habs
      have hneg : β * (-z) = -β * z := by ring
      rw [hneg] at hβz
      linarith [Real.exp_le_exp.mpr (habs.trans hβz), Real.exp_pos (β * z)]
  have h1 := abs_exp_sub_exp_le (sgn * β' * z) (sgn * β * z)
  have hdiff : |sgn * β' * z - sgn * β * z| = (β - β') * |z| := by
    have hr : sgn * β' * z - sgn * β * z = -sgn * (β - β') * z := by ring
    rw [hr, abs_mul, abs_mul, abs_neg, hsgn, one_mul, abs_of_nonneg (by linarith)]
  rw [hdiff] at h1
  have hz2 : |z| * |z| ≤ Real.exp (2 * z) + Real.exp (-2 * z) := by
    have hsq : z ^ 2 ≤ Real.exp (2 * z) + Real.exp (-2 * z) := by
      rcases le_total 0 z with hz0 | hz0
      · have hu : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
        have husq : z ^ 2 ≤ (Real.exp z) ^ 2 := pow_le_pow_left₀ hz0 hu 2
        rw [← Real.exp_nat_mul] at husq
        have h2z : ((2 : ℕ) : ℝ) * z = 2 * z := by norm_num
        rw [h2z] at husq
        linarith [Real.exp_pos (-2 * z)]
      · have hu : -z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
        have husq : (-z) ^ 2 ≤ (Real.exp (-z)) ^ 2 := pow_le_pow_left₀ (by linarith) hu 2
        rw [neg_sq, ← Real.exp_nat_mul] at husq
        have h2z : ((2 : ℕ) : ℝ) * (-z) = -2 * z := by ring
        rw [h2z] at husq
        linarith [Real.exp_pos (2 * z)]
    have habs_sq : |z| * |z| = z ^ 2 := by rw [← sq, sq_abs]
    rwa [habs_sq]
  have hsum_e : Real.exp (sgn * β' * z) + Real.exp (sgn * β * z) ≤
      2 * (Real.exp (β * z) + Real.exp (-β * z)) :=
    by linarith [hexp_bound β' hβ'0 hβ'le, hexp_bound β (by linarith) le_rfl]
  calc |z| * |Real.exp (sgn * β' * z) - Real.exp (sgn * β * z)|
      ≤ |z| * (((β - β') * |z|) * (2 * (Real.exp (β * z) + Real.exp (-β * z)))) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left hsum_e (by positivity))) (abs_nonneg z)
    _ = 2 * (β - β') * (|z| * |z|) * (Real.exp (β * z) + Real.exp (-β * z)) := by ring
    _ ≤ 2 * (β - β') * (Real.exp (2 * z) + Real.exp (-2 * z)) *
          (Real.exp (β * z) + Real.exp (-β * z)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz2 (by linarith)) (by positivity)
    _ = 2 * (β - β') *
          (Real.exp (2 * z) * Real.exp (β * z) + Real.exp (-2 * z) * Real.exp (β * z) +
            Real.exp (2 * z) * Real.exp (-β * z) + Real.exp (-2 * z) * Real.exp (-β * z)) := by
        ring
    _ = 2 * (β - β') *
          (Real.exp ((β + 2) * z) + Real.exp ((β - 2) * z) +
            Real.exp ((-β + 2) * z) + Real.exp ((-β - 2) * z)) := by
        have he1 : Real.exp (2 * z) * Real.exp (β * z) = Real.exp ((β + 2) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-2 * z) * Real.exp (β * z) = Real.exp ((β - 2) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have he3 : Real.exp (2 * z) * Real.exp (-β * z) = Real.exp ((-β + 2) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        have he4 : Real.exp (-2 * z) * Real.exp (-β * z) = Real.exp ((-β - 2) * z) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he1, he2, he3, he4]

/-- $(2k)$-th moment bound for a measurable random variable $f$ dominated in absolute value by a
finite sum $\sum_{i : \mathrm{Fin}\, n} g_i$ of nonnegative $(2k)$-integrable random variables. -/
theorem even_pow_sum_fin_le {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {g_fn : Fin n → Ω → ℝ}
    (hf_meas : Measurable f) (hg_nn : ∀ i ω, 0 ≤ g_fn i ω)
    (hf_le : ∀ ω, |f ω| ≤ ∑ i : Fin n, g_fn i ω)
    {C_fn : Fin n → ℝ} {N k : ℕ}
    (hg_int : ∀ i, Integrable (fun ω ↦ g_fn i ω ^ (2 * k)) P)
    (hg_le : ∀ i, ∫ ω, g_fn i ω ^ (2 * k) ∂P ≤ C_fn i / (N : ℝ) ^ k) :
    Integrable (fun ω ↦ f ω ^ (2 * k)) P ∧
      ∫ ω, f ω ^ (2 * k) ∂P ≤
        ((n : ℝ) ^ (2 * k) * ∑ i : Fin n, C_fn i) / (N : ℝ) ^ k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpt : ∀ ω : Ω, f ω ^ (2 * k) ≤
      (n : ℝ) ^ (2 * k) * ∑ i : Fin n, g_fn i ω ^ (2 * k) := fun ω ↦ by
    have hpow_abs : f ω ^ (2 * k) = |f ω| ^ (2 * k) := by rw [pow_mul (f ω), ← sq_abs, ← pow_mul]
    rw [hpow_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hf_le ω) (2 * k)).trans ?_
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ g_fn i ω) Finset.univ_nonempty
    have hsum_le : ∑ i : Fin n, g_fn i ω ≤ (n : ℝ) * g_fn i₀ ω := by
      calc ∑ i : Fin n, g_fn i ω
          ≤ ∑ _i : Fin n, g_fn i₀ ω := Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
        _ = (n : ℝ) * g_fn i₀ ω := by simp [nsmul_eq_mul]
    calc (∑ i : Fin n, g_fn i ω) ^ (2 * k)
        ≤ ((n : ℝ) * g_fn i₀ ω) ^ (2 * k) :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hg_nn i ω) hsum_le (2 * k)
      _ = (n : ℝ) ^ (2 * k) * g_fn i₀ ω ^ (2 * k) := mul_pow _ _ _
      _ ≤ (n : ℝ) ^ (2 * k) * ∑ i : Fin n, g_fn i ω ^ (2 * k) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i _ ↦ pow_nonneg (hg_nn i ω) (2 * k)) hi₀_mem)
            (by positivity)
  have hmaj_int : Integrable (fun ω ↦
      (n : ℝ) ^ (2 * k) * ∑ i : Fin n, g_fn i ω ^ (2 * k)) P :=
    (integrable_finsetSum _ fun i _ ↦ hg_int i).const_mul _
  have hf_nn : ∀ ω, 0 ≤ f ω ^ (2 * k) := fun _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hf_int : Integrable (fun ω ↦ f ω ^ (2 * k)) P :=
    hmaj_int.mono' (hf_meas.pow_const (2 * k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hf_nn ω)]; exact hpt ω)
  refine ⟨hf_int, ?_⟩
  calc ∫ ω, f ω ^ (2 * k) ∂P
      ≤ ∫ ω, (n : ℝ) ^ (2 * k) * ∑ i : Fin n, g_fn i ω ^ (2 * k) ∂P :=
        integral_mono hf_int hmaj_int hpt
    _ = (n : ℝ) ^ (2 * k) * ∑ i : Fin n, ∫ ω, g_fn i ω ^ (2 * k) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hg_int i]
    _ ≤ (n : ℝ) ^ (2 * k) * ∑ i : Fin n, (C_fn i / (N : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hg_le i) (by positivity)
    _ = ((n : ℝ) ^ (2 * k) * ∑ i : Fin n, C_fn i) / (N : ℝ) ^ k := by
        rw [← Finset.sum_div, mul_div_assoc]

end ShiftInequalities

/-! ### 2. Quenched and Deterministic Shift Moment Helpers -/

section ShiftHelpers

private lemma exp_beta_shift_gibbs_moment_le {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {β β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β) (hβ_diff : β - β' ≤ β / (N : ℝ))
    {sgn : ℝ} (hsgn : |sgn| = 1) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hg : IsMskDisorder Δ2 species P g) (hprobe : IsMskProbe Δ2 species s P g η) (h : ℝ) :
    let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
    let c_vec : Fin 4 → ℝ := fun idx ↦
      match idx.1 with | 0 => β + 1 | 1 => β - 1 | 2 => -β + 1 | _ => -β - 1
    let M_vec : Fin 4 → ℝ := fun idx ↦ Real.exp ((8 * (k : ℝ) ^ 2 * (c_vec idx) ^ 2) * Dsum)
    let C_shift : ℝ := (2 * β) ^ (2 * k) * ((4 : ℝ) ^ (2 * k) * ∑ idx : Fin 4, M_vec idx)
    let g1 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
        (fun σ ↦ Real.exp ((sgn * β') *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
      mskExpect β' h N (g ω)
        (fun σ ↦ Real.exp ((sgn * β) *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))|
    Integrable (fun ω ↦ g1 ω ^ (2 * k)) P ∧
      ∫ ω, g1 ω ^ (2 * k) ∂P ≤ C_shift / (N : ℝ) ^ k := by
  intro Dsum c_vec M_vec C_shift g1
  obtain ⟨_, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨_, hexp_m⟩ := probe_gibbs_measurable hmeas_g hmeas_η β' h
  have hβ0 : 0 ≤ β := hβ'0.trans hβ'le
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNk_le_2k : (N : ℝ) ^ k ≤ (N : ℝ) ^ (2 * k) := pow_le_pow_right₀ hN_ge_one (by omega)
  let e_fn : Fin 4 → Ω → ℝ := fun idx ω ↦ (2 * β / (N : ℝ)) *
    mskExpect β' h N (g ω) (fun σ ↦ Real.exp (c_vec idx *
      ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))
  have he_nn : ∀ idx ω, 0 ≤ e_fn idx ω := fun idx ω ↦ by
    dsimp only [e_fn]; rw [mskExpect_eq_sum_replicaWeight]
    obtain ⟨hw_nn, _, _⟩ := replicaWeight_bounds h (mskField β' N (g ω))
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hw_nn σ) (Real.exp_pos _).le)
  have hg1_le_sum : ∀ ω, |g1 ω| ≤ ∑ idx : Fin 4, e_fn idx ω := fun ω ↦ by
    rw [abs_abs]; dsimp only [g1, e_fn]
    simp only [mskExpect_eq_sum_replicaWeight]
    obtain ⟨hw_nn, _, _⟩ := replicaWeight_bounds h (mskField β' N (g ω))
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_σ : ∀ σ : Fin N → Bool,
        |replicaWeight h (mskField β' N (g ω)) σ *
          (Real.exp ((sgn * β') *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
            Real.exp ((sgn * β) *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))| ≤
        ∑ idx : Fin 4, (2 * β / (N : ℝ)) *
          (replicaWeight h (mskField β' N (g ω)) σ * Real.exp (c_vec idx *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) := by
      intro σ
      rw [abs_mul, abs_of_nonneg (hw_nn σ)]
      let z_arg := (1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j
      have hb := abs_exp_beta_shift_le hβ'0 hβ'le sgn hsgn z_arg
      have hb2 : 2 * (β - β') ≤ 2 * β / (N : ℝ) := by
        calc 2 * (β - β') ≤ 2 * (β / (N : ℝ)) := by linarith
          _ = 2 * β / (N : ℝ) := by ring
      have hexp4_nn : 0 ≤ Real.exp ((β + 1) * z_arg) + Real.exp ((β - 1) * z_arg) +
          Real.exp ((-β + 1) * z_arg) + Real.exp ((-β - 1) * z_arg) := by positivity
      have hm := mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_right hb2 hexp4_nn)) (hw_nn σ)
      refine hm.trans_eq ?_
      have hc0 : c_vec 0 = β + 1 := rfl
      have hc1 : c_vec 1 = β - 1 := rfl
      have hc2 : c_vec 2 = -β + 1 := rfl
      have hc3 : c_vec 3 = -β - 1 := rfl
      rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]
      dsimp only [z_arg]
      ring
    calc ∑ σ : Fin N → Bool,
          |replicaWeight h (mskField β' N (g ω)) σ * _ -
            replicaWeight h (mskField β' N (g ω)) σ * _|
        ≤ ∑ σ : Fin N → Bool, ∑ idx : Fin 4, (2 * β / (N : ℝ)) *
            (replicaWeight h (mskField β' N (g ω)) σ * Real.exp (c_vec idx *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [← mul_sub]; exact hpt_σ σ
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ ↦ by rw [Finset.mul_sum]
  have he_int_le : ∀ idx : Fin 4,
      Integrable (fun ω ↦ e_fn idx ω ^ (2 * k)) P ∧
        ∫ ω, e_fn idx ω ^ (2 * k) ∂P ≤
          ((2 * β) ^ (2 * k) * M_vec idx) / (N : ℝ) ^ k := fun idx ↦ by
    obtain ⟨hi, hl⟩ := gibbs_exp_probe_centeredSpin_pow_le hN hΔ2 hg hprobe β' h (c_vec idx) k
    have heq : (fun ω ↦ e_fn idx ω ^ (2 * k)) = fun ω ↦
        ((2 * β / (N : ℝ)) ^ (2 * k)) *
          (mskExpect β' h N (g ω) (fun σ ↦ Real.exp (c_vec idx *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) ^
            (2 * k) := by
      ext ω; dsimp only [e_fn]; rw [mul_pow]
    rw [heq]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc (2 * β / (N : ℝ)) ^ (2 * k) * ∫ ω, _ ∂P
        ≤ (2 * β / (N : ℝ)) ^ (2 * k) * M_vec idx :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = ((2 * β) ^ (2 * k) * M_vec idx) / (N : ℝ) ^ (2 * k) := by
          rw [div_pow, mul_div_right_comm]
      _ ≤ ((2 * β) ^ (2 * k) * M_vec idx) / (N : ℝ) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hNk_le_2k
  have hg1_m : Measurable g1 :=
    continuous_abs.measurable.comp
      ((hexp_m _ (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
        (hexp_m _ (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  obtain ⟨hi1, hl1⟩ := even_pow_sum_fin_le (by norm_num : 0 < 4) hg1_m he_nn hg1_le_sum
    (fun idx ↦ (he_int_le idx).1) (fun idx ↦ (he_int_le idx).2)
  refine ⟨hi1, hl1.trans_eq ?_⟩
  dsimp only [C_shift]; rw [← Finset.mul_sum]; push_cast; ring

private lemma id_mul_exp_beta_shift_gibbs_moment_le {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {β β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β) (hβ_diff : β - β' ≤ β / (N : ℝ))
    {sgn : ℝ} (hsgn : |sgn| = 1) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hg : IsMskDisorder Δ2 species P g) (hprobe : IsMskProbe Δ2 species s P g η) (h : ℝ) :
    let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
    let c_vec : Fin 4 → ℝ := fun idx ↦
      match idx.1 with | 0 => β + 2 | 1 => β - 2 | 2 => -β + 2 | _ => -β - 2
    let M_vec : Fin 4 → ℝ := fun idx ↦ Real.exp ((8 * (k : ℝ) ^ 2 * (c_vec idx) ^ 2) * Dsum)
    let C_shift : ℝ := (2 * β) ^ (2 * k) * ((4 : ℝ) ^ (2 * k) * ∑ idx : Fin 4, M_vec idx)
    let g1 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
        (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
          Real.exp ((sgn * β') *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
      mskExpect β' h N (g ω)
        (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
          Real.exp ((sgn * β) *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))|
    Integrable (fun ω ↦ g1 ω ^ (2 * k)) P ∧
      ∫ ω, g1 ω ^ (2 * k) ∂P ≤ C_shift / (N : ℝ) ^ k := by
  intro Dsum c_vec M_vec C_shift g1
  obtain ⟨_, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨_, hexp_m⟩ := probe_gibbs_measurable hmeas_g hmeas_η β' h
  have hβ0 : 0 ≤ β := hβ'0.trans hβ'le
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNk_le_2k : (N : ℝ) ^ k ≤ (N : ℝ) ^ (2 * k) := pow_le_pow_right₀ hN_ge_one (by omega)
  let e_fn : Fin 4 → Ω → ℝ := fun idx ω ↦ (2 * β / (N : ℝ)) *
    mskExpect β' h N (g ω) (fun σ ↦ Real.exp (c_vec idx *
      ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))
  have he_nn : ∀ idx ω, 0 ≤ e_fn idx ω := fun idx ω ↦ by
    dsimp only [e_fn]; rw [mskExpect_eq_sum_replicaWeight]
    obtain ⟨hw_nn, _, _⟩ := replicaWeight_bounds h (mskField β' N (g ω))
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hw_nn σ) (Real.exp_pos _).le)
  have hg1_le_sum : ∀ ω, |g1 ω| ≤ ∑ idx : Fin 4, e_fn idx ω := fun ω ↦ by
    rw [abs_abs]; dsimp only [g1, e_fn]
    simp only [mskExpect_eq_sum_replicaWeight]
    obtain ⟨hw_nn, _, _⟩ := replicaWeight_bounds h (mskField β' N (g ω))
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_σ : ∀ σ : Fin N → Bool,
        |replicaWeight h (mskField β' N (g ω)) σ *
          (((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
              Real.exp ((sgn * β') *
                ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)) -
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
              Real.exp ((sgn * β) *
                ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))| ≤
        ∑ idx : Fin 4, (2 * β / (N : ℝ)) *
          (replicaWeight h (mskField β' N (g ω)) σ * Real.exp (c_vec idx *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) := by
      intro σ
      rw [abs_mul, abs_of_nonneg (hw_nn σ)]
      let z_arg := (1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j
      have hb := abs_id_mul_exp_beta_shift_le hβ'0 hβ'le sgn hsgn z_arg
      have hb2 : 2 * (β - β') ≤ 2 * β / (N : ℝ) := by
        calc 2 * (β - β') ≤ 2 * (β / (N : ℝ)) := by linarith
          _ = 2 * β / (N : ℝ) := by ring
      have hexp4_nn : 0 ≤ Real.exp ((β + 2) * z_arg) + Real.exp ((β - 2) * z_arg) +
          Real.exp ((-β + 2) * z_arg) + Real.exp ((-β - 2) * z_arg) := by positivity
      have hm := mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_right hb2 hexp4_nn)) (hw_nn σ)
      refine hm.trans_eq ?_
      have hc0 : c_vec 0 = β + 2 := rfl
      have hc1 : c_vec 1 = β - 2 := rfl
      have hc2 : c_vec 2 = -β + 2 := rfl
      have hc3 : c_vec 3 = -β - 2 := rfl
      rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]
      dsimp only [z_arg]
      ring
    calc ∑ σ : Fin N → Bool,
          |replicaWeight h (mskField β' N (g ω)) σ * _ -
            replicaWeight h (mskField β' N (g ω)) σ * _|
        ≤ ∑ σ : Fin N → Bool, ∑ idx : Fin 4, (2 * β / (N : ℝ)) *
            (replicaWeight h (mskField β' N (g ω)) σ * Real.exp (c_vec idx *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [← mul_sub]; exact hpt_σ σ
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ ↦ by rw [Finset.mul_sum]
  have he_int_le : ∀ idx : Fin 4,
      Integrable (fun ω ↦ e_fn idx ω ^ (2 * k)) P ∧
        ∫ ω, e_fn idx ω ^ (2 * k) ∂P ≤
          ((2 * β) ^ (2 * k) * M_vec idx) / (N : ℝ) ^ k := fun idx ↦ by
    obtain ⟨hi, hl⟩ := gibbs_exp_probe_centeredSpin_pow_le hN hΔ2 hg hprobe β' h (c_vec idx) k
    have heq : (fun ω ↦ e_fn idx ω ^ (2 * k)) = fun ω ↦
        ((2 * β / (N : ℝ)) ^ (2 * k)) *
          (mskExpect β' h N (g ω) (fun σ ↦ Real.exp (c_vec idx *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) ^
            (2 * k) := by
      ext ω; dsimp only [e_fn]; rw [mul_pow]
    rw [heq]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc (2 * β / (N : ℝ)) ^ (2 * k) * ∫ ω, _ ∂P
        ≤ (2 * β / (N : ℝ)) ^ (2 * k) * M_vec idx :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = ((2 * β) ^ (2 * k) * M_vec idx) / (N : ℝ) ^ (2 * k) := by
          rw [div_pow, mul_div_right_comm]
      _ ≤ ((2 * β) ^ (2 * k) * M_vec idx) / (N : ℝ) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hNk_le_2k
  have hg1_m : Measurable g1 :=
    continuous_abs.measurable.comp
      ((hexp_m (fun x ↦ x * Real.exp ((sgn * β') * x))
          (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
        (hexp_m (fun x ↦ x * Real.exp ((sgn * β) * x))
          (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))))
  obtain ⟨hi1, hl1⟩ := even_pow_sum_fin_le (by norm_num : 0 < 4) hg1_m he_nn hg1_le_sum
    (fun idx ↦ (he_int_le idx).1) (fun idx ↦ (he_int_le idx).2)
  refine ⟨hi1, hl1.trans_eq ?_⟩
  dsimp only [C_shift]; rw [← Finset.mul_sum]; push_cast; ring

private lemma det_exp_beta_shift_pow_le {N : ℕ} (hN : 0 < N)
    {β β' vs Dsum : ℝ} (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β) (hβ_diff : β - β' ≤ β / (N : ℝ))
    (hvs_nn : 0 ≤ vs) (hvs_le : vs ≤ Dsum) (k : ℕ) :
    |Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2)| ^ (2 * k) ≤
      (Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum)) ^ (2 * k) / (N : ℝ) ^ k := by
  have hβ0 : 0 ≤ β := hβ'0.trans hβ'le
  have hDsum_nn : 0 ≤ Dsum := hvs_nn.trans hvs_le
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNk_le_2k : (N : ℝ) ^ k ≤ (N : ℝ) ^ (2 * k) := pow_le_pow_right₀ hN_ge_one (by omega)
  have hβ_sq_le : β' ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'0 hβ'le 2
  have hexp_le : Real.exp (β' ^ 2 * vs / 2) ≤ Real.exp (β ^ 2 * vs / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hβ_sq_le hvs_nn) (by norm_num))
  have hexp_D : Real.exp (β ^ 2 * vs / 2) ≤ Real.exp (β ^ 2 * Dsum / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvs_le (sq_nonneg β)) (by norm_num))
  have hdiff_arg : β ^ 2 * vs / 2 - β' ^ 2 * vs / 2 ≤ β ^ 2 * Dsum / (N : ℝ) := by
    have ha : (β - β') * (β + β') ≤ (β / (N : ℝ)) * (2 * β) :=
      mul_le_mul hβ_diff (by linarith) (by linarith) (by positivity)
    have hb : (β - β') * (β + β') * vs ≤ (β / (N : ℝ)) * (2 * β) * Dsum :=
      mul_le_mul ha hvs_le hvs_nn (by positivity)
    calc β ^ 2 * vs / 2 - β' ^ 2 * vs / 2
        = (β - β') * (β + β') * vs / 2 := by ring
      _ ≤ (β / (N : ℝ)) * (2 * β) * Dsum / 2 := div_le_div_of_nonneg_right hb (by norm_num)
      _ = β ^ 2 * Dsum / (N : ℝ) := by ring
  have hval_le : |Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2)| ≤
      (Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum)) / (N : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    have h1m : 1 - Real.exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2)) ≤
        β ^ 2 * vs / 2 - β' ^ 2 * vs / 2 := by
      linarith [Real.add_one_le_exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2))]
    have hmul : Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2) =
        Real.exp (β ^ 2 * vs / 2) * (1 - Real.exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hexp_neg1 : Real.exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hβ_sq_le, hvs_nn])
    rw [hmul]
    calc Real.exp (β ^ 2 * vs / 2) * (1 - Real.exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2)))
        ≤ Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum / (N : ℝ)) :=
          mul_le_mul hexp_D (h1m.trans hdiff_arg) (by linarith) (Real.exp_pos _).le
      _ = (Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum)) / (N : ℝ) := by ring
  calc |Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2)| ^ (2 * k)
      ≤ ((Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum)) / (N : ℝ)) ^ (2 * k) :=
        pow_le_pow_left₀ (abs_nonneg _) hval_le (2 * k)
    _ = (Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum)) ^ (2 * k) / (N : ℝ) ^ (2 * k) :=
        div_pow _ _ _
    _ ≤ (Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum)) ^ (2 * k) / (N : ℝ) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hNk_le_2k

private lemma det_id_mul_exp_beta_shift_pow_le {N : ℕ} (hN : 0 < N)
    {β β' vs Dsum sgn : ℝ} (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ β) (hβ_diff : β - β' ≤ β / (N : ℝ))
    (hvs_nn : 0 ≤ vs) (hvs_le : vs ≤ Dsum) (hsgn : |sgn| = 1) (k : ℕ) :
    |(sgn * β * vs) * Real.exp (β ^ 2 * vs / 2) -
        (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)| ^ (2 * k) ≤
      (Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum + β ^ 3 * Dsum ^ 2)) ^ (2 * k) / (N : ℝ) ^ k := by
  have hβ0 : 0 ≤ β := hβ'0.trans hβ'le
  have hDsum_nn : 0 ≤ Dsum := hvs_nn.trans hvs_le
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNk_le_2k : (N : ℝ) ^ k ≤ (N : ℝ) ^ (2 * k) := pow_le_pow_right₀ hN_ge_one (by omega)
  have hβ_sq_le : β' ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'0 hβ'le 2
  have hexp_le : Real.exp (β' ^ 2 * vs / 2) ≤ Real.exp (β ^ 2 * vs / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hβ_sq_le hvs_nn) (by norm_num))
  have hexp_D : Real.exp (β ^ 2 * vs / 2) ≤ Real.exp (β ^ 2 * Dsum / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvs_le (sq_nonneg β)) (by norm_num))
  have hexp_diff : Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2) ≤
      Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum / (N : ℝ)) := by
    have ha : (β - β') * (β + β') ≤ (β / (N : ℝ)) * (2 * β) :=
      mul_le_mul hβ_diff (by linarith) (by linarith) (by positivity)
    have hb : (β - β') * (β + β') * vs ≤ (β / (N : ℝ)) * (2 * β) * Dsum :=
      mul_le_mul ha hvs_le hvs_nn (by positivity)
    have hdiff_arg : β ^ 2 * vs / 2 - β' ^ 2 * vs / 2 ≤ β ^ 2 * Dsum / (N : ℝ) := by
      calc β ^ 2 * vs / 2 - β' ^ 2 * vs / 2
          = (β - β') * (β + β') * vs / 2 := by ring
        _ ≤ (β / (N : ℝ)) * (2 * β) * Dsum / 2 := div_le_div_of_nonneg_right hb (by norm_num)
        _ = β ^ 2 * Dsum / (N : ℝ) := by ring
    have h1m : 1 - Real.exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2)) ≤
        β ^ 2 * vs / 2 - β' ^ 2 * vs / 2 := by
      linarith [Real.add_one_le_exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2))]
    have hmul : Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2) =
        Real.exp (β ^ 2 * vs / 2) * (1 - Real.exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hexp_neg1 : Real.exp (-(β ^ 2 * vs / 2 - β' ^ 2 * vs / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hβ_sq_le, hvs_nn])
    rw [hmul]
    exact mul_le_mul hexp_D (h1m.trans hdiff_arg) (by linarith) (Real.exp_pos _).le
  have hval_le : |(sgn * β * vs) * Real.exp (β ^ 2 * vs / 2) -
      (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)| ≤
      (Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum + β ^ 3 * Dsum ^ 2)) / (N : ℝ) := by
    have hsplit : (sgn * β * vs) * Real.exp (β ^ 2 * vs / 2) -
        (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2) =
      sgn * ((β - β') * vs * Real.exp (β ^ 2 * vs / 2) +
        β' * vs * (Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2))) := by ring
    rw [hsplit, abs_mul, hsgn, one_mul, abs_of_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hvs_nn) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg hβ'0 hvs_nn) (sub_nonneg.mpr hexp_le)))]
    have ht1 : (β - β') * vs * Real.exp (β ^ 2 * vs / 2) ≤
        Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum / (N : ℝ)) := by
      calc (β - β') * vs * Real.exp (β ^ 2 * vs / 2)
          ≤ ((β / (N : ℝ)) * Dsum) * Real.exp (β ^ 2 * Dsum / 2) :=
            mul_le_mul (mul_le_mul hβ_diff hvs_le hvs_nn (by positivity)) hexp_D
              (Real.exp_pos _).le (by positivity)
        _ = Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum / (N : ℝ)) := by ring
    have ht2 : β' * vs * (Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2)) ≤
        Real.exp (β ^ 2 * Dsum / 2) * (β ^ 3 * Dsum ^ 2 / (N : ℝ)) := by
      calc β' * vs * (Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2))
          ≤ (β * Dsum) * (Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum / (N : ℝ))) :=
            mul_le_mul (mul_le_mul hβ'le hvs_le hvs_nn hβ0) hexp_diff
              (sub_nonneg.mpr hexp_le) (mul_nonneg hβ0 hDsum_nn)
        _ = Real.exp (β ^ 2 * Dsum / 2) * (β ^ 3 * Dsum ^ 2 / (N : ℝ)) := by ring
    calc (β - β') * vs * Real.exp (β ^ 2 * vs / 2) +
          β' * vs * (Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2))
        ≤ Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum / (N : ℝ)) +
            Real.exp (β ^ 2 * Dsum / 2) * (β ^ 3 * Dsum ^ 2 / (N : ℝ)) := add_le_add ht1 ht2
      _ = (Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum + β ^ 3 * Dsum ^ 2)) / (N : ℝ) := by ring
  calc |(sgn * β * vs) * Real.exp (β ^ 2 * vs / 2) -
          (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)| ^ (2 * k)
      ≤ ((Real.exp (β ^ 2 * Dsum / 2) *
          (β * Dsum + β ^ 3 * Dsum ^ 2)) / (N : ℝ)) ^ (2 * k) :=
        pow_le_pow_left₀ (abs_nonneg _) hval_le (2 * k)
    _ = (Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum + β ^ 3 * Dsum ^ 2)) ^ (2 * k) /
          (N : ℝ) ^ (2 * k) := div_pow _ _ _
    _ ≤ (Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum + β ^ 3 * Dsum ^ 2)) ^ (2 * k) /
          (N : ℝ) ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hNk_le_2k

end ShiftHelpers

/-! ### 3. Main Shifted-Temperature Cavity Moment Bounds -/

section MainShiftBounds

/-- Uniform $(2k)$-th moment concentration for $\langle \exp(\pm \beta' Z) \rangle_{\beta'} -
\exp(\frac{1}{2} \beta'^2 v_s(\beta'))$ across empirical species weights and shifted cavity
inverse temperatures $\beta' \in [0, \beta]$ with $\beta - \beta' \le \beta / N$. -/
theorem cavity_exp_centered_diff_moment_le {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ a b, Δ2 a b ≠ 0) {cLam ρMax β γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hβ0 : 0 ≤ β) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (s : Fin m) {sgn : ℝ} (hsgn : |sgn| = 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ β → β - β' ≤ β / (N : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 (lamN N species) β' h
        let vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
        Integrable (fun ω ↦
          (mskExpect β' h N (g ω)
            (fun σ ↦ Real.exp ((sgn * β') *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
            Real.exp (β' ^ 2 * vs / 2)) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β' h N (g ω)
            (fun σ ↦ Real.exp ((sgn * β') *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
            Real.exp (β' ^ 2 * vs / 2)) ^ (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  obtain ⟨C_key, hCk_nn, hCk⟩ := thm_key_uniform hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax hγ hθ_eq hθ s hk
    (hasGaussianDerivMoments_exp_mul (sgn * β))
  let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
  have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun t _ ↦ hΔ2 s t
  let c_vec : Fin 4 → ℝ := fun idx ↦
    match idx.1 with | 0 => β + 1 | 1 => β - 1 | 2 => -β + 1 | _ => -β - 1
  let M_vec : Fin 4 → ℝ := fun idx ↦ Real.exp ((8 * (k : ℝ) ^ 2 * (c_vec idx) ^ 2) * Dsum)
  let C_shift : ℝ := (2 * β) ^ (2 * k) * ((4 : ℝ) ^ (2 * k) * ∑ idx : Fin 4, M_vec idx)
  let C_det : ℝ := (Real.exp (β ^ 2 * Dsum / 2) * (β ^ 2 * Dsum)) ^ (2 * k)
  let C_tot : ℝ := (3 : ℝ) ^ (2 * k) * (C_shift + C_key + C_det)
  have hC_tot_nn : 0 ≤ C_tot := by
    have hMs : 0 ≤ ∑ idx : Fin 4, M_vec idx := Finset.sum_nonneg fun idx _ ↦ (Real.exp_pos _).le
    dsimp only [C_tot, C_shift, C_det]; positivity
  refine ⟨C_tot, hC_tot_nn,
    fun {N} hN {species} hlb hρ_le {β'} hβ'0 hβ'le hβ_diff {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  dsimp only
  set q := mskFixedPoint Δ2 (lamN N species) β' h
  set vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  have : IsProbabilityMeasure P := hP
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨_, hexp_m⟩ := probe_gibbs_measurable hmeas_g hmeas_η β' h
  have hlamN_pos : ∀ t, 0 < lamN N species t := fun t ↦ lt_of_lt_of_le hcLam (hlb t)
  have hβ'_lt : β' < β₀ Δ2 (lamN N species) := by
    have hρ_pos := mskSpectralRadius_pos Δ2 hlamN_pos hΔ2_ne
    have hβc_sq := βc_sq_mul_mskSpectralRadius hρ_pos
    have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
    have hβsq : β' ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'0 hβ'le 2
    have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) *
        mskSpectralRadius Δ2 (lamN N species) ≤ θ :=
      (mul_le_mul_of_nonneg_right (by gcongr) hρ_pos.le).trans
        ((mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans hθ_eq)
    have h4 : 4 * indefiniteIndicator Δ2 * β' ^ 2 < (βc Δ2 (lamN N species)) ^ 2 :=
      lt_of_mul_lt_mul_right (by nlinarith) hρ_pos.le
    rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
    by_contra hnot; push Not at hnot
    have hsq2 := pow_le_pow_left₀ (βc_nonneg Δ2 (lamN N species)) hnot 2
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq2; linarith
  have hq_mem := (mskFixedPoint_spec hΔ2 hΔ2_symm hlamN_pos hβ'0 hβ'_lt h).1
  have hvs_nn : 0 ≤ vs := by
    dsimp only [vs]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (sub_nonneg.mpr (hq_mem.2 t))
  have hvs_le : vs ≤ Dsum := by
    dsimp only [vs, Dsum]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hqt0 : 0 ≤ q t := by simpa using hq_mem.1 t
    have hqt1 : 0 ≤ 1 - q t := sub_nonneg.mpr (by simpa using hq_mem.2 t)
    have hqt_le1 : 1 - q t ≤ 1 := by linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (lamN_le_one N species t) (hΔ2 s t))
      hqt_le1 hqt1 (mul_nonneg (hΔ2 s t) zero_le_one)).trans_eq (by ring)
  have hsgn_sq : (sgn * β) ^ 2 = β ^ 2 := by rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
  have hmean_eq : (∫ z : ℝ, Real.exp ((sgn * β) * (z * Real.sqrt vs)) ∂gaussianReal 0 1) =
      Real.exp (β ^ 2 * vs / 2) := by
    rw [integral_exp_mul_scale_gaussianReal, Real.sq_sqrt hvs_nn, hsgn_sq]
  obtain ⟨hg2_int, hg2_le⟩ := hCk hN hlb hρ_le hβ'0 hβ'le hg hprobe h
  rw [hmean_eq] at hg2_int hg2_le
  obtain ⟨hg1_int, hg1_le⟩ := exp_beta_shift_gibbs_moment_le hN hΔ2 hβ'0 hβ'le hβ_diff hsgn k hg
    hprobe h
  let g1 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp ((sgn * β') *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
    mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp ((sgn * β) *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))|
  let g2 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp ((sgn * β) *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
    Real.exp (β ^ 2 * vs / 2)|
  let g3 : Ω → ℝ := fun _ ↦ |Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2)|
  have hg3_le : ∫ ω, g3 ω ^ (2 * k) ∂P ≤ C_det / (N : ℝ) ^ k := by
    dsimp only [g3, C_det]; rw [integral_const, probReal_univ, one_smul]
    exact det_exp_beta_shift_pow_le hN hβ'0 hβ'le hβ_diff hvs_nn hvs_le k
  let f_diff : Ω → ℝ := fun ω ↦ mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp ((sgn * β') *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
    Real.exp (β' ^ 2 * vs / 2)
  have hf_meas : Measurable f_diff :=
    (hexp_m _ (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub measurable_const
  let g_tri : Fin 3 → Ω → ℝ := fun i ↦ match i.1 with | 0 => g1 | 1 => g2 | _ => g3
  have htri_le : ∀ ω, |f_diff ω| ≤ ∑ i : Fin 3, g_tri i ω := fun ω ↦ by
    have hg0 : g_tri 0 = g1 := rfl
    have hg1' : g_tri 1 = g2 := rfl
    have hg2' : g_tri 2 = g3 := rfl
    rw [Fin.sum_univ_three, hg0, hg1', hg2']
    dsimp only [f_diff, g1, g2, g3]
    have hsplit : mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp ((sgn * β') *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        Real.exp (β' ^ 2 * vs / 2) =
      (mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp ((sgn * β') *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp ((sgn * β) *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) +
      (mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp ((sgn * β) *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        Real.exp (β ^ 2 * vs / 2)) +
      (Real.exp (β ^ 2 * vs / 2) - Real.exp (β' ^ 2 * vs / 2)) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hg2_abs_eq : (fun ω ↦ g2 ω ^ (2 * k)) = fun ω ↦
      (mskExpect β' h N (g ω)
        (fun σ ↦ Real.exp ((sgn * β) *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        Real.exp (β ^ 2 * vs / 2)) ^ (2 * k) := by
    ext ω; dsimp only [g2]; rw [pow_mul (|_|), sq_abs, ← pow_mul]
  let C_tri : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => C_shift | 1 => C_key | _ => C_det
  obtain ⟨hf_int, hf_le⟩ := even_pow_sum_fin_le (by norm_num : 0 < 3) hf_meas
    (fun i _ ↦ by fin_cases i <;> dsimp only [g_tri] <;> exact abs_nonneg _)
    htri_le (C_fn := C_tri)
    (fun i ↦ by
      fin_cases i
      · exact hg1_int
      · change Integrable (fun ω ↦ g2 ω ^ (2 * k)) P; rwa [hg2_abs_eq]
      · change Integrable (fun ω ↦ g3 ω ^ (2 * k)) P
        dsimp only [g3]; exact integrable_const (μ := P) _)
    (fun i ↦ by
      fin_cases i
      · exact hg1_le
      · change ∫ ω, g2 ω ^ (2 * k) ∂P ≤ C_key / (N : ℝ) ^ k; rwa [hg2_abs_eq]
      · exact hg3_le)
  refine ⟨hf_int, hf_le.trans_eq ?_⟩
  have hc0 : C_tri 0 = C_shift := rfl
  have hc1 : C_tri 1 = C_key := rfl
  have hc2 : C_tri 2 = C_det := rfl
  rw [Fin.sum_univ_three, hc0, hc1, hc2]
  dsimp only [C_tot]
  push_cast; ring

/-- Uniform $(2k)$-th moment concentration for $\langle Z \exp(\pm \beta' Z) \rangle_{\beta'} -
(\pm \beta' v_s(\beta')) \exp(\frac{1}{2} \beta'^2 v_s(\beta'))$ across empirical species weights
and shifted cavity inverse temperatures $\beta' \in [0, \beta]$ with
$\beta - \beta' \le \beta / N$. -/
theorem cavity_id_mul_exp_centered_diff_moment_le {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ a b, Δ2 a b ≠ 0) {cLam ρMax β γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hβ0 : 0 ≤ β) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (s : Fin m) {sgn : ℝ} (hsgn : |sgn| = 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ β → β - β' ≤ β / (N : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 (lamN N species) β' h
        let vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
        Integrable (fun ω ↦
          (mskExpect β' h N (g ω)
            (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
              Real.exp ((sgn * β') *
                ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
            (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)) ^ (2 * k)) P ∧
        ∫ ω, (mskExpect β' h N (g ω)
            (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
              Real.exp ((sgn * β') *
                ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
            (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)) ^ (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  obtain ⟨C_key, hCk_nn, hCk⟩ := thm_key_uniform hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax hγ hθ_eq hθ s hk
    (hasGaussianDerivMoments_id_mul_exp_mul (sgn * β))
  let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
  have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun t _ ↦ hΔ2 s t
  let c_vec : Fin 4 → ℝ := fun idx ↦
    match idx.1 with | 0 => β + 2 | 1 => β - 2 | 2 => -β + 2 | _ => -β - 2
  let M_vec : Fin 4 → ℝ := fun idx ↦ Real.exp ((8 * (k : ℝ) ^ 2 * (c_vec idx) ^ 2) * Dsum)
  let C_shift : ℝ := (2 * β) ^ (2 * k) * ((4 : ℝ) ^ (2 * k) * ∑ idx : Fin 4, M_vec idx)
  let C_det : ℝ := (Real.exp (β ^ 2 * Dsum / 2) * (β * Dsum + β ^ 3 * Dsum ^ 2)) ^ (2 * k)
  let C_tot : ℝ := (3 : ℝ) ^ (2 * k) * (C_shift + C_key + C_det)
  have hC_tot_nn : 0 ≤ C_tot := by
    have hMs : 0 ≤ ∑ idx : Fin 4, M_vec idx := Finset.sum_nonneg fun idx _ ↦ (Real.exp_pos _).le
    dsimp only [C_tot, C_shift, C_det]; positivity
  refine ⟨C_tot, hC_tot_nn,
    fun {N} hN {species} hlb hρ_le {β'} hβ'0 hβ'le hβ_diff {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  dsimp only
  set q := mskFixedPoint Δ2 (lamN N species) β' h
  set vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  have : IsProbabilityMeasure P := hP
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨_, hexp_m⟩ := probe_gibbs_measurable hmeas_g hmeas_η β' h
  have hlamN_pos : ∀ t, 0 < lamN N species t := fun t ↦ lt_of_lt_of_le hcLam (hlb t)
  have hβ'_lt : β' < β₀ Δ2 (lamN N species) := by
    have hρ_pos := mskSpectralRadius_pos Δ2 hlamN_pos hΔ2_ne
    have hβc_sq := βc_sq_mul_mskSpectralRadius hρ_pos
    have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
    have hβsq : β' ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'0 hβ'le 2
    have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) *
        mskSpectralRadius Δ2 (lamN N species) ≤ θ :=
      (mul_le_mul_of_nonneg_right (by gcongr) hρ_pos.le).trans
        ((mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans hθ_eq)
    have h4 : 4 * indefiniteIndicator Δ2 * β' ^ 2 < (βc Δ2 (lamN N species)) ^ 2 :=
      lt_of_mul_lt_mul_right (by nlinarith) hρ_pos.le
    rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
    by_contra hnot; push Not at hnot
    have hsq2 := pow_le_pow_left₀ (βc_nonneg Δ2 (lamN N species)) hnot 2
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq2; linarith
  have hq_mem := (mskFixedPoint_spec hΔ2 hΔ2_symm hlamN_pos hβ'0 hβ'_lt h).1
  have hvs_nn : 0 ≤ vs := by
    dsimp only [vs]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (sub_nonneg.mpr (hq_mem.2 t))
  have hvs_le : vs ≤ Dsum := by
    dsimp only [vs, Dsum]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hqt0 : 0 ≤ q t := by simpa using hq_mem.1 t
    have hqt1 : 0 ≤ 1 - q t := sub_nonneg.mpr (by simpa using hq_mem.2 t)
    have hqt_le1 : 1 - q t ≤ 1 := by linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (lamN_le_one N species t) (hΔ2 s t))
      hqt_le1 hqt1 (mul_nonneg (hΔ2 s t) zero_le_one)).trans_eq (by ring)
  have hsgn_sq : (sgn * β) ^ 2 = β ^ 2 := by rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
  have hmean_eq : (∫ z : ℝ, (z * Real.sqrt vs) *
      Real.exp ((sgn * β) * (z * Real.sqrt vs)) ∂gaussianReal 0 1) =
      (sgn * β * vs) * Real.exp (β ^ 2 * vs / 2) := by
    rw [integral_id_mul_exp_mul_scale_gaussianReal, Real.sq_sqrt hvs_nn, hsgn_sq]
  obtain ⟨hg2_int, hg2_le⟩ := hCk hN hlb hρ_le hβ'0 hβ'le hg hprobe h
  rw [hmean_eq] at hg2_int hg2_le
  obtain ⟨hg1_int, hg1_le⟩ := id_mul_exp_beta_shift_gibbs_moment_le hN hΔ2 hβ'0 hβ'le hβ_diff hsgn
    k hg hprobe h
  let g1 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
        Real.exp ((sgn * β') *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
    mskExpect β' h N (g ω)
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
        Real.exp ((sgn * β) *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))|
  let g2 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
        Real.exp ((sgn * β) *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
    (sgn * β * vs) * Real.exp (β ^ 2 * vs / 2)|
  let g3 : Ω → ℝ :=
    fun _ ↦ |(sgn * β * vs) * Real.exp (β ^ 2 * vs / 2) -
      (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)|
  have hg3_le : ∫ ω, g3 ω ^ (2 * k) ∂P ≤ C_det / (N : ℝ) ^ k := by
    dsimp only [g3, C_det]; rw [integral_const, probReal_univ, one_smul]
    exact det_id_mul_exp_beta_shift_pow_le hN hβ'0 hβ'le hβ_diff hvs_nn hvs_le hsgn k
  let f_diff : Ω → ℝ := fun ω ↦ mskExpect β' h N (g ω)
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
        Real.exp ((sgn * β') *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
    (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)
  have hf_meas : Measurable f_diff :=
    (hexp_m (fun x ↦ x * Real.exp ((sgn * β') * x))
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
      measurable_const
  let g_tri : Fin 3 → Ω → ℝ := fun i ↦ match i.1 with | 0 => g1 | 1 => g2 | _ => g3
  have htri_le : ∀ ω, |f_diff ω| ≤ ∑ i : Fin 3, g_tri i ω := fun ω ↦ by
    have hg0 : g_tri 0 = g1 := rfl
    have hg1' : g_tri 1 = g2 := rfl
    have hg2' : g_tri 2 = g3 := rfl
    rw [Fin.sum_univ_three, hg0, hg1', hg2']
    dsimp only [f_diff, g1, g2, g3]
    have hsplit : mskExpect β' h N (g ω)
          (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
            Real.exp ((sgn * β') *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2) =
      (mskExpect β' h N (g ω)
          (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
            Real.exp ((sgn * β') *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        mskExpect β' h N (g ω)
          (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
            Real.exp ((sgn * β) *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j)))) +
      (mskExpect β' h N (g ω)
          (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
            Real.exp ((sgn * β) *
              ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        (sgn * β * vs) * Real.exp (β ^ 2 * vs / 2)) +
      ((sgn * β * vs) * Real.exp (β ^ 2 * vs / 2) -
        (sgn * β' * vs) * Real.exp (β' ^ 2 * vs / 2)) := by ring
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hg2_abs_eq : (fun ω ↦ g2 ω ^ (2 * k)) = fun ω ↦
      (mskExpect β' h N (g ω)
        (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
          Real.exp ((sgn * β) *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
        (sgn * β * vs) * Real.exp (β ^ 2 * vs / 2)) ^ (2 * k) := by
    ext ω; dsimp only [g2]; rw [pow_mul (|_|), sq_abs, ← pow_mul]
  let C_tri : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => C_shift | 1 => C_key | _ => C_det
  obtain ⟨hf_int, hf_le⟩ := even_pow_sum_fin_le (by norm_num : 0 < 3) hf_meas
    (fun i _ ↦ by fin_cases i <;> dsimp only [g_tri] <;> exact abs_nonneg _)
    htri_le (C_fn := C_tri)
    (fun i ↦ by
      fin_cases i
      · exact hg1_int
      · change Integrable (fun ω ↦ g2 ω ^ (2 * k)) P; rwa [hg2_abs_eq]
      · change Integrable (fun ω ↦ g3 ω ^ (2 * k)) P
        dsimp only [g3]; exact integrable_const (μ := P) _)
    (fun i ↦ by
      fin_cases i
      · exact hg1_le
      · change ∫ ω, g2 ω ^ (2 * k) ∂P ≤ C_key / (N : ℝ) ^ k; rwa [hg2_abs_eq]
      · exact hg3_le)
  refine ⟨hf_int, hf_le.trans_eq ?_⟩
  have hc0 : C_tri 0 = C_shift := rfl
  have hc1 : C_tri 1 = C_key := rfl
  have hc2 : C_tri 2 = C_det := rfl
  rw [Fin.sum_univ_three, hc0, hc1, hc2]
  dsimp only [C_tot]
  push_cast; ring

end MainShiftBounds

end Papers.arxiv_2308_09099
