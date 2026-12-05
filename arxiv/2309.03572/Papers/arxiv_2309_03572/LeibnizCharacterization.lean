module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Fechner, Eszter Gselmann,
   Aleksandra Świątczak, "Operator relations characterizing higher-order differential
   operators", arXiv:2309.03572, https://arxiv.org/abs/2309.03572. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03572.MultiIndexMoment

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Operator Regularity Notions and Characterization of First-Order Leibniz Operators

This module formalizes Definitions 2 and 3, continuous log-power functions
$t \mapsto t (\ln |t|)^m$, and Proposition 1 (`prop_KonMil`) of Fechner, Gselmann, and
Świątczak (`arXiv:2309.03572`), proving the complete characterization of continuous-to-continuous
Leibniz operators on a domain $\Omega \subset \mathbb{R}^r$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_03572.IsNonDegenerateOp`: non-degeneracy of an operator
  $A : C^k(\Omega) \to C(\Omega)$ (Definition 2).
* `Papers.arxiv_2309_03572.DependsNonTriviallyOnDeriv`: non-trivial dependence of
  $A : C^k(\Omega) \to C(\Omega)$ on derivatives (Definition 3).
* `Papers.arxiv_2309_03572.realLogPow`, `continuous_realLogPow`, `realLogPow_mul`: the
  continuous functions $t \mapsto t (\ln |t|)^m$ (vanishing at $0$) and their binomial product
  identity.
* `Papers.arxiv_2309_03572.IsLeibnizOp`, `leibnizOp_iff_exists_continuous_log`: characterization
  of operators $T : C(\Omega) \to C(\Omega)$ satisfying $T(f \cdot g) = f \cdot T(g) + T(f) \cdot g$
  as $T(f)(x) = c(x) f(x) \ln |f(x)|$ for a unique $c \in C(\Omega)$ (Proposition 1).

## Source correspondence

* Section 2 (`main.tex`, lines 422–432): Definition 2 (`dfn`,
  line 422) and Definition 3 (`dfn`, line 426).
* Section 2 (`main.tex`, lines 434–446): Proposition 1
  (`prop_KonMil`, line 434).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_03572

open scoped Manifold ContDiff Topology

section OperatorNotions

/-- **Definition 2**: An operator $A : C^k(\Omega) \to C(\Omega)$ on an open subset
$\Omega \subset \mathbb{R}^r$ is *non-degenerate* if for every nonempty open subset
$U \subset \Omega$ and every $x \in U$, there exist $g_1, g_2 \in C^k(\Omega)$ supported in $U$
such that the vectors $(g_1(x), A(g_1)(x))$ and $(g_2(x), A(g_2)(x))$ are linearly independent in
$\mathbb{R}^2$. -/
def IsNonDegenerateOp (k r : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (A : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯ → C(Ω, ℝ)) : Prop :=
  ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))),
    (U : Set (EuclideanSpace ℝ (Fin r))) ⊆ Ω →
    ∀ (x : EuclideanSpace ℝ (Fin r)) (_hxU : x ∈ U) (hxΩ : x ∈ Ω),
      ∃ g₁ g₂ : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯,
        Function.support g₁ ⊆ {y : Ω | y.1 ∈ U} ∧
        Function.support g₂ ⊆ {y : Ω | y.1 ∈ U} ∧
        LinearIndependent ℝ
          (fun i : Fin 2 ↦ match i with
            | 0 => (![g₁ ⟨x, hxΩ⟩, A g₁ ⟨x, hxΩ⟩] : Fin 2 → ℝ)
            | 1 => (![g₂ ⟨x, hxΩ⟩, A g₂ ⟨x, hxΩ⟩] : Fin 2 → ℝ))

/-- **Definition 3**: For $k \ge 2$ and an open set $\Omega \subset \mathbb{R}^r$, an operator
$A : C^k(\Omega) \to C(\Omega)$ *depends non-trivially on the derivative* if there exist
$x_0 \in \Omega$ and $f_1, f_2 \in C^k(\Omega)$ such that $f_1(x_0) = f_2(x_0)$ and
$A(f_1)(x_0) \neq A(f_2)(x_0)$. -/
def DependsNonTriviallyOnDeriv (k r : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (A : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯ → C(Ω, ℝ)) : Prop :=
  ∃ (x₀ : Ω) (f₁ f₂ : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯),
    f₁ x₀ = f₂ x₀ ∧ A f₁ x₀ ≠ A f₂ x₀

end OperatorNotions

section RealLogPow

/-- The continuous extension of $t \mapsto t (\ln |t|)^m$ to $\mathbb{R}$, taking the value $0$
at $t = 0$. -/
noncomputable def realLogPow (m : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else t * (Real.log |t|) ^ m

theorem realLogPow_def (m : ℕ) (t : ℝ) :
    realLogPow m t = if t = 0 then 0 else t * (Real.log |t|) ^ m :=
  rfl

@[simp]
theorem realLogPow_zero_arg (m : ℕ) : realLogPow m 0 = 0 := by
  simp [realLogPow]

@[simp]
theorem realLogPow_zero_order (t : ℝ) : realLogPow 0 t = t := by
  by_cases ht : t = 0 <;> simp [realLogPow, ht]

theorem realLogPow_one_order (t : ℝ) : realLogPow 1 t = t * Real.log |t| := by
  by_cases ht : t = 0 <;> simp [realLogPow, ht]

theorem realLogPow_one_arg {m : ℕ} (hm : 0 < m) : realLogPow m 1 = 0 := by
  simp [realLogPow, zero_pow hm.ne']

theorem realLogPow_neg_arg (m : ℕ) (t : ℝ) : realLogPow m (-t) = -realLogPow m t := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [realLogPow, ht, neg_mul]

/-- Continuity of $t \mapsto t (\ln |t|)^m$ on $\mathbb{R}$ for every $m \in \mathbb{N}$. -/
theorem continuous_realLogPow (m : ℕ) : Continuous (realLogPow m) := by
  rcases m with _ | m
  · have heq : realLogPow 0 = id := funext realLogPow_zero_order
    rw [heq]
    exact continuous_id
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [ContinuousAt, realLogPow_zero_arg, Metric.tendsto_nhds]
      intro ε hε
      let k : ℝ := (m + 1 : ℝ)
      have hk_pos : 0 < k := by positivity
      have hmul_log : ∀ η : ℝ, 0 < η → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ s : ℝ, dist s 0 < δ₁ →
          dist (s * Real.log s) 0 < η := by
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
        let M : ℝ := max 1 (4 * (N : ℝ))
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        refine ⟨Real.exp (-M), Real.exp_pos _, fun s hs ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hs ⊢
        by_cases hs0 : s = 0
        · simpa [hs0] using hη
        · have habs_pos : 0 < |s| := abs_pos.mpr hs0
          have hlog_lt : Real.log |s| < -M := by
            have h1 := Real.log_lt_log habs_pos hs
            rwa [Real.log_exp] at h1
          let y : ℝ := -Real.log |s|
          have hy_gt : M < y := by dsimp [y]; linarith
          have hy_pos : 0 < y := lt_trans hM_pos hy_gt
          have hexp_half : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
          have hsq_le : (y / 2 + 1) ^ 2 ≤ Real.exp y := by
            have h1 : (y / 2 + 1) * (y / 2 + 1) ≤ Real.exp (y / 2) * Real.exp (y / 2) :=
              mul_self_le_mul_self (by positivity) hexp_half
            rw [← sq, ← Real.exp_add, add_halves] at h1
            exact h1
          have hexp_y : Real.exp y = |s|⁻¹ := by
            dsimp [y]
            rw [Real.exp_neg, Real.exp_log habs_pos]
          have hmul_sq : |s| * (y / 2 + 1) ^ 2 ≤ 1 := by
            have h1 := mul_le_mul_of_nonneg_left hsq_le habs_pos.le
            rwa [hexp_y, mul_inv_cancel₀ habs_pos.ne'] at h1
          have habs_val : |s * Real.log s| = |s| * y := by
            have hlog_neg : Real.log |s| < 0 := by
              have hy_eq : y = -Real.log |s| := rfl
              linarith
            rw [← Real.log_abs, abs_mul, abs_of_neg hlog_neg]
          rw [habs_val]
          have hlt2 : |s| * y < 4 / M := by
            rw [lt_div_iff₀ hM_pos]
            have hM_lt : (|s| * y) * M < (|s| * y) * y :=
              mul_lt_mul_of_pos_left hy_gt (mul_pos habs_pos hy_pos)
            have hquad : y ^ 2 ≤ 4 * (y / 2 + 1) ^ 2 := by nlinarith
            have h4 : (|s| * y) * y ≤ 4 := by
              calc
                (|s| * y) * y = |s| * y ^ 2 := by ring
                _ ≤ |s| * (4 * (y / 2 + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left hquad habs_pos.le
                _ = 4 * (|s| * (y / 2 + 1) ^ 2) := by ring
                _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hmul_sq (by norm_num)
                _ = 4 := mul_one 4
            linarith
          have h4M : 4 / M < η := by
            rw [div_lt_iff₀ hM_pos]
            have hN_le : 4 * (N : ℝ) ≤ M := le_max_right _ _
            have hmul : 1 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
            nlinarith
          exact lt_trans hlt2 h4M
      let η : ℝ := (ε / k ^ (m + 1)) ^ ((1 : ℝ) / (m + 1))
      have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hε (pow_pos hk_pos _)) _
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hmul_log η hη_pos
      let δ : ℝ := min 1 (δ₁ ^ (m + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (pow_pos hδ₁_pos _)
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun x hx ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      rw [Real.dist_eq, sub_zero]
      by_cases hx0 : x = 0
      · simpa [hx0] using hε
      · have habs_pos : 0 < |x| := abs_pos.mpr hx0
        have habs_lt_δ₁ : |x| < δ₁ ^ (m + 1) := lt_of_lt_of_le hx (min_le_right _ _)
        let s : ℝ := |x| ^ ((1 : ℝ) / k)
        have hs_pos : 0 < s := Real.rpow_pos_of_pos habs_pos _
        have hs_pow : s ^ (m + 1) = |x| := by
          dsimp [s, k]
          rw [← Real.rpow_natCast, ← Real.rpow_mul habs_pos.le]
          have hexp : (1 / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) = 1 := by
            push_cast
            exact one_div_mul_cancel hk_pos.ne'
          rw [hexp, Real.rpow_one]
        have hs_lt_δ₁ : s < δ₁ := by
          by_contra! hle
          have hpow_le : δ₁ ^ (m + 1) ≤ s ^ (m + 1) :=
            pow_le_pow_left₀ hδ₁_pos.le hle _
          linarith
        have hs_dist : dist s 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
          exact hs_lt_δ₁
        have hs_bound := hδ₁ s hs_dist
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hs_pos] at hs_bound
        have hlog_eq : Real.log |x| = k * Real.log s := by
          rw [← hs_pow, Real.log_pow]
          dsimp [k]
          push_cast
          rfl
        have hval : |realLogPow (m + 1) x| = (k * (s * |Real.log s|)) ^ (m + 1) := by
          simp only [realLogPow, hx0, ↓reduceIte, abs_mul, abs_pow, hlog_eq,
            abs_of_pos hk_pos]
          rw [← hs_pow, mul_pow, mul_pow]
          ring
        rw [hval]
        have hbase_lt : k * (s * |Real.log s|) < k * η :=
          mul_lt_mul_of_pos_left hs_bound hk_pos
        have hpow_lt : (k * (s * |Real.log s|)) ^ (m + 1) < (k * η) ^ (m + 1) :=
          pow_lt_pow_left₀ hbase_lt (by positivity) (Nat.succ_ne_zero m)
        have htarget : (k * η) ^ (m + 1) = ε := by
          rw [mul_pow, ← Real.rpow_natCast η]
          dsimp [η, k]
          rw [← Real.rpow_mul (by positivity)]
          have hexp : (1 / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) = 1 := by
            push_cast
            exact one_div_mul_cancel hk_pos.ne'
          rw [hexp, Real.rpow_one, mul_div_cancel₀ _ (pow_ne_zero _ hk_pos.ne')]
        exact htarget ▸ hpow_lt
    · have h_ev : realLogPow (m + 1) =ᶠ[𝓝 t] fun x ↦ x * (Real.log |x|) ^ (m + 1) := by
        filter_upwards [eventually_ne_nhds ht] with x hx
        simp [realLogPow, hx]
      rw [continuousAt_congr h_ev]
      refine continuousAt_id.mul (ContinuousAt.pow ?_ _)
      exact Real.continuousAt_log (abs_ne_zero.mpr ht) |>.comp continuous_abs.continuousAt

/-- Binomial product identity for `realLogPow`:
`realLogPow m (x * y) = ∑ j ≤ m, choose m j • (realLogPow j x * realLogPow (m - j) y)`. -/
theorem realLogPow_mul (m : ℕ) (x y : ℝ) :
    realLogPow m (x * y) =
      ∑ j ∈ Finset.range (m + 1),
        Nat.choose m j • (realLogPow j x * realLogPow (m - j) y) := by
  by_cases hx : x = 0
  · subst hx
    simp
  by_cases hy : y = 0
  · subst hy
    simp
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [realLogPow, hxy, hx, hy, ↓reduceIte, abs_mul,
    Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy), add_pow, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end RealLogPow

section LeibnizOperators

/-- An operator $T : C(\Omega, \mathbb{R}) \to C(\Omega, \mathbb{R})$ satisfies the Leibniz rule
if $T(f \cdot g) = f \cdot T(g) + T(f) \cdot g$ for all $f, g \in C(\Omega, \mathbb{R})$. -/
def IsLeibnizOp {r : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T : C(Ω, ℝ) → C(Ω, ℝ)) : Prop :=
  ∀ f g : C(Ω, ℝ), T (f * g) = f * T g + T f * g

private lemma leibnizOp_one {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) :
    T 1 = 0 := by
  have h := hT 1 1
  rw [mul_one, one_mul, mul_one] at h
  ext x
  have hx := DFunLike.congr_fun h x
  simp only [ContinuousMap.add_apply, ContinuousMap.zero_apply] at hx ⊢
  linarith

private lemma leibnizOp_zero {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) :
    T 0 = 0 := by
  have h := hT 0 0
  simpa using h

private lemma leibnizOp_neg_one {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) :
    T (-1) = 0 := by
  have h := hT (-1) (-1)
  rw [neg_mul_neg, mul_one, leibnizOp_one hT] at h
  ext x
  have hx := DFunLike.congr_fun h x
  simp only [ContinuousMap.zero_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    ContinuousMap.neg_apply, ContinuousMap.one_apply] at hx ⊢
  linarith

private lemma leibnizOp_neg {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) (f : C(Ω, ℝ)) :
    T (-f) = -T f := by
  have h := hT (-1) f
  rw [neg_one_mul, leibnizOp_neg_one hT, zero_mul, add_zero] at h
  ext x
  have hx := DFunLike.congr_fun h x
  simp only [ContinuousMap.mul_apply, ContinuousMap.neg_apply, ContinuousMap.one_apply] at hx ⊢
  linarith

private lemma leibnizOp_pow {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) (f : C(Ω, ℝ)) :
    ∀ n : ℕ, 1 ≤ n → ∀ x : Ω, T (f ^ n) x = (n : ℝ) * (f x) ^ (n - 1) * T f x
  | 0, hn, _ => by omega
  | 1, _, x => by simp
  | n + 2, _, x => by
    have hpow : f ^ (n + 2) = f * f ^ (n + 1) := pow_succ' f (n + 1)
    rw [hpow, hT f (f ^ (n + 1))]
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply]
    rw [leibnizOp_pow hT f (n + 1) (by omega) x]
    have hsub : n + 2 - 1 = n + 1 := rfl
    have hsub' : n + 1 - 1 = n := rfl
    rw [hsub, hsub']
    push_cast
    ring

/-- **Locality**: If `f` and `g` agree in a neighborhood of `x : Ω`, then `T f x = T g x`. -/
private lemma leibnizOp_eq_of_eventuallyEq {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) {f g : C(Ω, ℝ)} {x : Ω}
    (hfg : f =ᶠ[𝓝 x] g) :
    T f x = T g x := by
  rw [Filter.EventuallyEq, Metric.eventually_nhds_iff] at hfg
  obtain ⟨δ, hδ, hball⟩ := hfg
  let η : C(Ω, ℝ) := ⟨fun y ↦ max 0 (1 - dist y.1 x.1 / δ), by fun_prop⟩
  have hηx : η x = 1 := by simp [η]
  have hmul : f * η = g * η := by
    ext y
    simp only [ContinuousMap.mul_apply, η, ContinuousMap.coe_mk]
    by_cases hy : dist y.1 x.1 < δ
    · have hy' : dist y x < δ := hy
      rw [hball hy']
    · have hle : max 0 (1 - dist y.1 x.1 / δ) = 0 := by
        refine max_eq_left ?_
        have h1 : 1 ≤ dist y.1 x.1 / δ := (one_le_div hδ).mpr (not_lt.mp hy)
        linarith
      simp [hle]
  have hTeq := DFunLike.congr_fun (congr_arg T hmul) x
  rw [hT f η, hT g η] at hTeq
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, hηx, mul_one] at hTeq
  have hfx : f x = g x := hball (by simp [hδ])
  rw [hfx] at hTeq
  linarith

/-- If `f x = 0`, then `T f x = 0`. -/
private lemma leibnizOp_eq_zero_of_apply_eq_zero {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) (f : C(Ω, ℝ)) (x : Ω) (hfx : f x = 0) :
    T f x = 0 := by
  let g : C(Ω, ℝ) := ⟨fun y ↦ Real.sqrt |f y|, by fun_prop⟩
  have hh_cont : Continuous (fun y : Ω ↦ if f y = 0 then (0 : ℝ) else f y / Real.sqrt |f y|) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hfy : f y = 0
    · simp only [ContinuousAt, hfy, ↓reduceIte]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hf_cont : ContinuousAt f y := f.continuous.continuousAt
      rw [ContinuousAt, hfy, Metric.tendsto_nhds] at hf_cont
      filter_upwards [hf_cont (ε ^ 2) (pow_pos hε 2)] with z hz
      rw [Real.dist_eq, sub_zero] at hz ⊢
      by_cases hfz : f z = 0
      · simpa [hfz] using hε
      · simp only [hfz, ↓reduceIte, abs_div, abs_of_pos (Real.sqrt_pos.mpr (abs_pos.mpr hfz))]
        have hdiv : |f z| / Real.sqrt |f z| = Real.sqrt |f z| := by
          rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hfz)),
            Real.mul_self_sqrt (abs_nonneg _)]
        rw [hdiv, Real.sqrt_lt' hε]
        exact hz
    · have h_ev : (fun z : Ω ↦ if f z = 0 then (0 : ℝ) else f z / Real.sqrt |f z|) =ᶠ[𝓝 y]
          fun z : Ω ↦ f z / Real.sqrt |f z| := by
        filter_upwards [f.continuous.continuousAt.eventually_ne hfy] with z hz
        simp [hz]
      rw [continuousAt_congr h_ev]
      refine f.continuous.continuousAt.div ?_ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hfy))
      fun_prop
  let h : C(Ω, ℝ) := ⟨fun y ↦ if f y = 0 then (0 : ℝ) else f y / Real.sqrt |f y|, hh_cont⟩
  have hgh : f = g * h := by
    ext y
    simp only [ContinuousMap.mul_apply, g, h, ContinuousMap.coe_mk]
    by_cases hfy : f y = 0
    · simp [hfy]
    · simp only [hfy, ↓reduceIte]
      rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hfy))]
  rw [hgh, hT g h]
  simp [g, h, hfx]

private noncomputable def expMap {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))} (h : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun y ↦ Real.exp (h y), Real.continuous_exp.comp h.continuous⟩

private noncomputable def gluedBump {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (y : ℕ → Ω) (rad : ℕ → ℝ) (n : ℕ) (z : Ω) : ℝ :=
  min 1 (max 0 (2 - 2 * dist z.1 (y n).1 / rad n))

private lemma continuous_gluedBump {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (y : ℕ → Ω) (rad : ℕ → ℝ) (n : ℕ) :
    Continuous (gluedBump y rad n) := by
  unfold gluedBump
  fun_prop

private lemma gluedBump_nonneg {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (y : ℕ → Ω) (rad : ℕ → ℝ) (n : ℕ) (z : Ω) :
    0 ≤ gluedBump y rad n z :=
  le_min zero_le_one (le_max_left _ _)

private lemma gluedBump_le_one {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (y : ℕ → Ω) (rad : ℕ → ℝ) (n : ℕ) (z : Ω) :
    gluedBump y rad n z ≤ 1 :=
  min_le_left _ _

private lemma gluedBump_eq_zero_of_le {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {y : ℕ → Ω} {rad : ℕ → ℝ} (hrad_pos : ∀ n : ℕ, 0 < rad n)
    {n : ℕ} {z : Ω} (hz : rad n ≤ dist z.1 (y n).1) :
    gluedBump y rad n z = 0 := by
  have h0 : max 0 (2 - 2 * dist z.1 (y n).1 / rad n) = 0 := by
    refine max_eq_left ?_
    have h1 : 1 ≤ dist z.1 (y n).1 / rad n := (one_le_div (hrad_pos n)).mpr hz
    have h2 : 2 * dist z.1 (y n).1 / rad n = 2 * (dist z.1 (y n).1 / rad n) := by ring
    linarith
  simp [gluedBump, h0]

private lemma gluedBump_eq_one_of_lt {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {y : ℕ → Ω} {rad : ℕ → ℝ} (hrad_pos : ∀ n : ℕ, 0 < rad n)
    {n : ℕ} {z : Ω} (hz : dist z.1 (y n).1 < rad n / 2) :
    gluedBump y rad n z = 1 := by
  have h1 : 1 ≤ max 0 (2 - 2 * dist z.1 (y n).1 / rad n) := by
    refine le_max_of_le_right ?_
    have h2 : 2 * dist z.1 (y n).1 / rad n ≤ 1 := by
      rw [div_le_one (hrad_pos n)]
      linarith
    linarith
  exact min_eq_left h1

private lemma gluedBalls_disjoint {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (x : Ω) (y : ℕ → Ω) (rad : ℕ → ℝ)
    (hy_pos : ∀ n : ℕ, 0 < dist (y n).1 x.1)
    (hy_quarter : ∀ n : ℕ, dist (y (n + 1)).1 x.1 ≤ dist (y n).1 x.1 / 4)
    (hrad_third : ∀ n : ℕ, rad n ≤ dist (y n).1 x.1 / 3) :
    ∀ m n : ℕ, m ≠ n → ∀ z : Ω,
      dist z.1 (y m).1 < rad m → ¬ dist z.1 (y n).1 < rad n := by
  have hd_lt : ∀ m n : ℕ, m < n → dist (y n).1 x.1 ≤ dist (y m).1 x.1 / 4 := by
    intro m n hmn
    induction hmn with
    | refl => exact hy_quarter m
    | @step k _ ih =>
      have hq := hy_quarter k
      have hp := hy_pos k
      linarith
  suffices hlt : ∀ m n : ℕ, m < n → ∀ z : Ω,
      dist z.1 (y m).1 < rad m → ¬ dist z.1 (y n).1 < rad n by
    intro m n hmn z hzm hzn
    rcases lt_or_gt_of_ne hmn with h1 | h2
    · exact hlt m n h1 z hzm hzn
    · exact hlt n m h2 z hzn hzm
  intro m n hmn z hzm hzn
  have hd_step := hd_lt m n hmn
  have htri1 : dist (y m).1 x.1 ≤ dist (y m).1 z.1 + dist z.1 x.1 := dist_triangle _ _ _
  have htri2 : dist z.1 x.1 ≤ dist z.1 (y n).1 + dist (y n).1 x.1 := dist_triangle _ _ _
  rw [dist_comm (y m).1 z.1] at htri1
  have hrm := hrad_third m
  have hrn := hrad_third n
  have hpos_m := hy_pos m
  linarith

/-- Gluing lemma: given a sequence `y n → x` with `0 < dist (y n) x ≤ 1 / (n + 1)` and
`dist (y (n + 1)) x ≤ dist (y n) x / 4`, radii `0 < rad n ≤ dist (y n) x / 3`, and continuous
functions `g n : C(Ω, ℝ)` satisfying `|g n z| ≤ B / (n + 1)` for `dist z (y n) < rad n`,
there exists `H : C(Ω, ℝ)` with `H x = 0` and `H =ᶠ[𝓝 (y n)] g n` for every `n`. -/
private lemma exists_continuous_glued_seq {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    (x : Ω) (y : ℕ → Ω) (rad : ℕ → ℝ) (g : ℕ → C(Ω, ℝ)) (B : ℝ) (hB : 0 < B)
    (hy_pos : ∀ n : ℕ, 0 < dist (y n).1 x.1)
    (hy_lt_inv : ∀ n : ℕ, dist (y n).1 x.1 ≤ 1 / (n + 1 : ℝ))
    (hy_quarter : ∀ n : ℕ, dist (y (n + 1)).1 x.1 ≤ dist (y n).1 x.1 / 4)
    (hrad_pos : ∀ n : ℕ, 0 < rad n)
    (hrad_third : ∀ n : ℕ, rad n ≤ dist (y n).1 x.1 / 3)
    (hg_bound : ∀ n : ℕ, ∀ z : Ω, dist z.1 (y n).1 < rad n → |g n z| ≤ B / (n + 1 : ℝ)) :
    ∃ H : C(Ω, ℝ), H x = 0 ∧ ∀ n : ℕ, H =ᶠ[𝓝 (y n)] g n := by
  have h_disj := gluedBalls_disjoint x y rad hy_pos hy_quarter hrad_third
  let term : ℕ → Ω → ℝ := fun n z ↦ gluedBump y rad n z * g n z
  have h_fin_away : ∀ z₀ : Ω, z₀ ≠ x →
      ∃ U ∈ 𝓝 z₀, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ U, term n z = 0 := by
    intro z₀ hz₀
    have hδ : 0 < dist z₀.1 x.1 := dist_pos.mpr fun hzx ↦ hz₀ (Subtype.ext hzx)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / dist z₀.1 x.1)
    refine ⟨Metric.ball z₀ (dist z₀.1 x.1 / 2),
      Metric.ball_mem_nhds z₀ (div_pos hδ (by norm_num)), N₀, fun n hn z hz ↦ ?_⟩
    have hyx : dist (y n).1 x.1 ≤ 1 / (n + 1 : ℝ) := hy_lt_inv n
    have hinv : 1 / (n + 1 : ℝ) < dist z₀.1 x.1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hn' : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hmul : 4 < (N₀ : ℝ) * dist z₀.1 x.1 := (div_lt_iff₀ hδ).mp hN₀
      nlinarith
    have hrm := hrad_third n
    have htri1 : dist z₀.1 x.1 ≤ dist z₀.1 z.1 + dist z.1 x.1 := dist_triangle _ _ _
    have htri2 : dist z.1 x.1 ≤ dist z.1 (y n).1 + dist (y n).1 x.1 := dist_triangle _ _ _
    have hz_ball : dist z.1 z₀.1 < dist z₀.1 x.1 / 2 := hz
    rw [dist_comm z₀.1 z.1] at htri1
    have hge : rad n ≤ dist z.1 (y n).1 := by linarith
    simp [term, gluedBump_eq_zero_of_le hrad_pos hge]
  let Hfun : Ω → ℝ := fun z ↦ ∑' n : ℕ, term n z
  have hH_x : Hfun x = 0 := by
    have h0 : ∀ n : ℕ, term n x = 0 := by
      intro n
      have hge : rad n ≤ dist x.1 (y n).1 := by
        rw [dist_comm]; linarith [hrad_third n, hy_pos n]
      simp [term, gluedBump_eq_zero_of_le hrad_pos hge]
    simp [Hfun, h0]
  have hH_cont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ = x
    · subst hz₀
      rw [ContinuousAt, hH_x, Metric.tendsto_nhds]
      intro ε hε
      have hex_δ₀ : ∀ K : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ n < K, δ₀ ≤ dist (y n).1 z₀.1 - rad n := by
        intro K
        induction K with
        | zero => exact ⟨1, zero_lt_one, fun n hn ↦ by omega⟩
        | succ m ih =>
          obtain ⟨δm, hδm, hm⟩ := ih
          have hdiff : 0 < dist (y m).1 z₀.1 - rad m := by
            linarith [hrad_third m, hy_pos m]
          refine ⟨min δm (dist (y m).1 z₀.1 - rad m), lt_min hδm hdiff, fun n hn ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact le_trans (min_le_left _ _) (hm n hlt)
          · exact min_le_right _ _
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / ε)
      obtain ⟨δ₀, hδ₀, hδ₀_bound⟩ := hex_δ₀ N₁
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ₀) fun z hz ↦ ?_
      rw [Real.dist_eq, sub_zero]
      by_cases hzx : z = z₀
      · simpa [hzx, hH_x] using hε
      · obtain ⟨U, hU, N₀, hN₀⟩ := h_fin_away z hzx
        have hsum_eq : Hfun z = ∑ n ∈ Finset.range N₀, term n z := by
          refine tsum_eq_sum fun n hn ↦ ?_
          simp only [Finset.mem_range, not_lt] at hn
          exact hN₀ n hn z (mem_of_mem_nhds hU)
        rw [hsum_eq]
        by_cases hex_n : ∃ n ∈ Finset.range N₀, dist z.1 (y n).1 < rad n
        · obtain ⟨n₀, hn₀_mem, hn₀_ball⟩ := hex_n
          have hsingle : ∑ n ∈ Finset.range N₀, term n z = term n₀ z := by
            refine Finset.sum_eq_single n₀ (fun n _ hne ↦ ?_) (fun hnot ↦ absurd hn₀_mem hnot)
            have hnot_ball : ¬ dist z.1 (y n).1 < rad n := h_disj n₀ n hne.symm z hn₀_ball
            simp [term, gluedBump_eq_zero_of_le hrad_pos (not_lt.mp hnot_ball)]
          rw [hsingle]
          have hn₀_ge : N₁ ≤ n₀ := by
            by_contra! hlt
            have hb1 := hδ₀_bound n₀ hlt
            have htri : dist (y n₀).1 z₀.1 ≤ dist (y n₀).1 z.1 + dist z.1 z₀.1 :=
              dist_triangle _ _ _
            rw [dist_comm (y n₀).1 z.1] at htri
            have hz_ball : dist z.1 z₀.1 < δ₀ := hz
            linarith
          have hterm_bound : |term n₀ z| ≤ B / (n₀ + 1 : ℝ) := by
            simp only [term, abs_mul, abs_of_nonneg (gluedBump_nonneg y rad n₀ z)]
            calc
              gluedBump y rad n₀ z * |g n₀ z| ≤ 1 * |g n₀ z| :=
                mul_le_mul_of_nonneg_right (gluedBump_le_one y rad n₀ z) (abs_nonneg _)
              _ = |g n₀ z| := one_mul _
              _ ≤ B / (n₀ + 1 : ℝ) := hg_bound n₀ z hn₀_ball
          have h_lt_ε : B / (n₀ + 1 : ℝ) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have hn₀' : (N₁ : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn₀_ge
            have hmul : B < (N₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₁
            nlinarith
          exact lt_of_le_of_lt hterm_bound h_lt_ε
        · push Not at hex_n
          have hzero : ∑ n ∈ Finset.range N₀, term n z = 0 := by
            refine Finset.sum_eq_zero fun n hn ↦ ?_
            simp [term, gluedBump_eq_zero_of_le hrad_pos (hex_n n hn)]
          simpa [hzero] using hε
    · obtain ⟨U, hU, N₀, hN₀⟩ := h_fin_away z₀ hz₀
      have hev : Hfun =ᶠ[𝓝 z₀] fun z ↦ ∑ n ∈ Finset.range N₀, term n z := by
        filter_upwards [hU] with z hz
        refine tsum_eq_sum fun n hn ↦ ?_
        simp only [Finset.mem_range, not_lt] at hn
        exact hN₀ n hn z hz
      rw [continuousAt_congr hev]
      have hcont_sum : ∀ K : ℕ, Continuous fun z : Ω ↦ ∑ n ∈ Finset.range K, term n z := by
        intro K
        induction K with
        | zero => simp [continuous_const]
        | succ k ih =>
          have hterm_cont : Continuous (term k) :=
            (continuous_gluedBump y rad k).mul (g k).continuous
          have hfn : (fun z : Ω ↦ ∑ n ∈ Finset.range (k + 1), term n z) =
              (fun z : Ω ↦ ∑ n ∈ Finset.range k, term n z) + term k :=
            funext fun z ↦ Finset.sum_range_succ _ _
          rw [hfn]
          exact ih.add hterm_cont
      exact (hcont_sum N₀).continuousAt
  refine ⟨⟨Hfun, hH_cont⟩, hH_x, fun n ↦ ?_⟩
  rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
  refine ⟨rad n / 2, div_pos (hrad_pos n) (by norm_num), fun z hz ↦ ?_⟩
  have hz_ball : dist z.1 (y n).1 < rad n / 2 := hz
  change Hfun z = g n z
  have hsum : Hfun z = ∑' m : ℕ, term m z := rfl
  rw [hsum, tsum_eq_single n]
  · simp [term, gluedBump_eq_one_of_lt hrad_pos hz_ball]
  · intro m hm
    have hnot_ball : ¬ dist z.1 (y m).1 < rad m :=
      h_disj n m hm.symm z (lt_trans hz_ball (div_lt_self (hrad_pos n) one_lt_two))
    simp [term, gluedBump_eq_zero_of_le hrad_pos (not_lt.mp hnot_ball)]

/-- If `h x = 0`, then `T (exp ∘ h) x = 0`. -/
private lemma leibnizOp_exp_eq_zero_of_apply_eq_zero {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) (h : C(Ω, ℝ)) (x : Ω) (hhx : h x = 0) :
    T (expMap h) x = 0 := by
  by_contra hα_ne
  set α : ℝ := T (expMap h) x
  have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
  have h_not_ev : ∀ δ : ℝ, 0 < δ → ∃ y : Ω, dist y.1 x.1 < δ ∧ h y ≠ 0 := by
    intro δ hδ
    by_contra! hall
    have hev : (expMap h : Ω → ℝ) =ᶠ[𝓝 x] ((1 : C(Ω, ℝ)) : Ω → ℝ) := by
      rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      simp [expMap, hall y hy]
    have h1 := leibnizOp_eq_of_eventuallyEq (f := expMap h) (g := 1) hT hev
    rw [leibnizOp_one hT] at h1
    exact hα_ne h1
  let q : ℕ → ℕ := fun n ↦ Nat.ceil ((n + 1 : ℝ) / |α|) + 1
  have hq_pos : ∀ n : ℕ, 0 < (q n : ℝ) := fun n ↦ by positivity
  have hstep : ∀ (n : ℕ) (dmax : ℝ), 0 < dmax →
      ∃ y : Ω, 0 < dist y.1 x.1 ∧ dist y.1 x.1 < dmax ∧ h y ≠ 0 ∧
        |h y| ≤ 1 / ((n + 1 : ℝ) * (q n : ℝ)) := by
    intro n dmax hdmax
    have hcont : Filter.Tendsto h (𝓝 x) (𝓝 (h x)) := h.continuous.continuousAt
    rw [hhx, Metric.tendsto_nhds_nhds] at hcont
    have hε : 0 < 1 / ((n + 1 : ℝ) * (q n : ℝ)) := by positivity
    obtain ⟨δ₁, hδ₁, hball⟩ := hcont _ hε
    obtain ⟨y, hyd, hyne⟩ := h_not_ev (min dmax δ₁) (lt_min hdmax hδ₁)
    refine ⟨y, ?_, lt_of_lt_of_le hyd (min_le_left _ _), hyne, ?_⟩
    · refine dist_pos.mpr fun hyx ↦ hyne ?_
      rw [Subtype.ext hyx, hhx]
    · have hb := hball (lt_of_lt_of_le hyd (min_le_right _ _))
      rw [Real.dist_eq, sub_zero] at hb
      exact hb.le
  let P : ℕ → Ω → Prop := fun n yn ↦
    0 < dist yn.1 x.1 ∧ dist yn.1 x.1 < 1 / (n + 1 : ℝ) ∧
      |h yn| ≤ 1 / ((n + 1 : ℝ) * (q n : ℝ))
  have h0 : ∃ y0 : Ω, P 0 y0 := by
    obtain ⟨y0, hpos, hlt, _, hb⟩ := hstep 0 1 zero_lt_one
    exact ⟨y0, hpos, by simpa using hlt, hb⟩
  choose y0 hy0 using h0
  have hrec : ∀ (n : ℕ) (yn : Ω), P n yn →
      ∃ yn1 : Ω, P (n + 1) yn1 ∧ dist yn1.1 x.1 < dist yn.1 x.1 / 4 := by
    intro n yn hyn
    have hd : 0 < min (1 / ((n + 1 : ℕ) + 1 : ℝ)) (dist yn.1 x.1 / 4) :=
      lt_min (by positivity) (div_pos hyn.1 (by norm_num))
    obtain ⟨yn1, hpos, hlt, _, hb⟩ := hstep (n + 1) _ hd
    exact ⟨yn1, ⟨hpos, lt_of_lt_of_le hlt (min_le_left _ _), hb⟩,
      lt_of_lt_of_le hlt (min_le_right _ _)⟩
  choose step hstepP hstepD using hrec
  let seq : ∀ n : ℕ, { yn : Ω // P n yn } :=
    Nat.rec ⟨y0, hy0⟩ fun n acc ↦ ⟨step n acc.1 acc.2, hstepP n acc.1 acc.2⟩
  let y : ℕ → Ω := fun n ↦ (seq n).1
  have hy_pos : ∀ n : ℕ, 0 < dist (y n).1 x.1 := fun n ↦ (seq n).2.1
  have hy_lt_inv : ∀ n : ℕ, dist (y n).1 x.1 ≤ 1 / (n + 1 : ℝ) := fun n ↦ (seq n).2.2.1.le
  have hy_quarter : ∀ n : ℕ, dist (y (n + 1)).1 x.1 ≤ dist (y n).1 x.1 / 4 :=
    fun n ↦ (hstepD n (seq n).1 (seq n).2).le
  have hy_hbound : ∀ n : ℕ, |h (y n)| ≤ 1 / ((n + 1 : ℝ) * (q n : ℝ)) := fun n ↦ (seq n).2.2.2
  have hex_rad : ∀ n : ℕ, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ dist (y n).1 x.1 / 3 ∧
      ∀ z : Ω, dist z.1 (y n).1 < r₀ → |(q n : ℝ) * h z| ≤ 2 / (n + 1 : ℝ) := by
    intro n
    have hcont : Filter.Tendsto h (𝓝 (y n)) (𝓝 (h (y n))) := h.continuous.continuousAt
    rw [Metric.tendsto_nhds_nhds] at hcont
    have hε : 0 < 1 / ((n + 1 : ℝ) * (q n : ℝ)) := by positivity
    obtain ⟨δ₁, hδ₁, hball⟩ := hcont _ hε
    refine ⟨min (dist (y n).1 x.1 / 3) δ₁,
      lt_min (div_pos (hy_pos n) (by norm_num)) hδ₁, min_le_left _ _, fun z hz ↦ ?_⟩
    have hb := hball (lt_of_lt_of_le hz (min_le_right _ _))
    rw [Real.dist_eq] at hb
    have htri : |h z| ≤ |h z - h (y n)| + |h (y n)| := by
      simpa using abs_add_le (h z - h (y n)) (h (y n))
    have hb0 := hy_hbound n
    have hhalf : 1 / ((n + 1 : ℝ) * (q n : ℝ)) + 1 / ((n + 1 : ℝ) * (q n : ℝ)) =
        2 / ((n + 1 : ℝ) * (q n : ℝ)) := by ring
    have hsum : |h z| ≤ 2 / ((n + 1 : ℝ) * (q n : ℝ)) := by linarith
    rw [abs_mul, abs_of_pos (hq_pos n)]
    calc
      (q n : ℝ) * |h z| ≤ (q n : ℝ) * (2 / ((n + 1 : ℝ) * (q n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (hq_pos n).le
      _ = 2 / (n + 1 : ℝ) := by
        have hq0 : (q n : ℝ) ≠ 0 := (hq_pos n).ne'
        field_simp
  choose rad hrad_pos hrad_third hrad_bound using hex_rad
  obtain ⟨H, hHx, hH_eq⟩ := exists_continuous_glued_seq x y rad (fun n ↦ (q n : ℝ) • h) 2
    zero_lt_two hy_pos hy_lt_inv hy_quarter hrad_pos hrad_third hrad_bound
  let F : C(Ω, ℝ) := expMap H
  have hTF_eval : ∀ n : ℕ,
      |T F (y n)| = (q n : ℝ) * Real.exp (((q n : ℝ) - 1) * h (y n)) * |T (expMap h) (y n)| := by
    intro n
    have hev : (F : Ω → ℝ) =ᶠ[𝓝 (y n)] ((expMap h ^ (q n) : C(Ω, ℝ)) : Ω → ℝ) := by
      filter_upwards [hH_eq n] with z hz
      simp only [ContinuousMap.smul_apply, smul_eq_mul] at hz
      rw [ContinuousMap.pow_apply]
      change Real.exp (H z) = (Real.exp (h z)) ^ (q n)
      rw [hz, ← Real.exp_nat_mul]
    rw [leibnizOp_eq_of_eventuallyEq (f := F) (g := expMap h ^ (q n)) hT hev,
      leibnizOp_pow hT (expMap h) (q n) (by dsimp [q]; omega) (y n)]
    simp only [expMap, ContinuousMap.coe_mk, abs_mul, abs_of_pos (hq_pos n), abs_pow,
      abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_nat_mul, Nat.cast_sub (by dsimp [q]; omega), Nat.cast_one]
  have hy_tendsto : Filter.Tendsto y Filter.atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2 : 1 / (n + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hmul : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact lt_of_le_of_lt (hy_lt_inv n) h2
  have hTF_lim : Filter.Tendsto (fun n ↦ |T F (y n)|) Filter.atTop (𝓝 |T F x|) :=
    (continuous_abs.continuousAt.comp (T F).continuous.continuousAt).tendsto.comp hy_tendsto
  have hTh_lim : Filter.Tendsto (fun n ↦ |T (expMap h) (y n)|) Filter.atTop (𝓝 |α|) :=
    (continuous_abs.continuousAt.comp
      (T (expMap h)).continuous.continuousAt).tendsto.comp hy_tendsto
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hTF_lim 1 zero_lt_one
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hTh_lim (|α| / 2) (div_pos hα_pos (by norm_num))
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (2 * (|T F x| + 1) / Real.exp (-1))
  let n : ℕ := max (max N₂ N₃) N₄
  have hTF_upper : |T F (y n)| ≤ |T F x| + 1 := by
    have hd := hN₂ n (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hTh_lower : |α| / 2 ≤ |T (expMap h) (y n)| := by
    have hd := hN₃ n (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hexp_lower : Real.exp (-1) ≤ Real.exp (((q n : ℝ) - 1) * h (y n)) := by
    refine Real.exp_le_exp.mpr ?_
    have hb := hy_hbound n
    have hq1 : 0 ≤ (q n : ℝ) - 1 := by
      dsimp [q]
      push_cast
      linarith [show (0 : ℝ) ≤ Nat.ceil ((n + 1 : ℝ) / |α|) from Nat.cast_nonneg _]
    have hq_le : (q n : ℝ) - 1 ≤ (q n : ℝ) := by linarith
    have habs_prod : |((q n : ℝ) - 1) * h (y n)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hq1]
      calc
        ((q n : ℝ) - 1) * |h (y n)| ≤ (q n : ℝ) * (1 / ((n + 1 : ℝ) * (q n : ℝ))) :=
          mul_le_mul hq_le hb (abs_nonneg _) (hq_pos n).le
        _ = 1 / (n + 1 : ℝ) := by
          have hq0 : (q n : ℝ) ≠ 0 := (hq_pos n).ne'
          field_simp
        _ ≤ 1 := div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
          (by positivity)
    linarith [(abs_le.mp habs_prod).1]
  have hq_lower : (n + 1 : ℝ) / |α| ≤ (q n : ℝ) := by
    dsimp [q]
    push_cast
    linarith [Nat.le_ceil ((n + 1 : ℝ) / |α|)]
  have hTF_lower : ((n + 1 : ℝ) / 2) * Real.exp (-1) ≤ |T F (y n)| := by
    rw [hTF_eval n]
    have h1 : ((n + 1 : ℝ) / |α|) * (|α| / 2) ≤ (q n : ℝ) * |T (expMap h) (y n)| :=
      mul_le_mul hq_lower hTh_lower (div_nonneg hα_pos.le (by norm_num)) (hq_pos n).le
    have h2 : ((n + 1 : ℝ) / |α|) * (|α| / 2) = (n + 1 : ℝ) / 2 := by field_simp
    rw [h2] at h1
    calc
      ((n + 1 : ℝ) / 2) * Real.exp (-1) ≤
          ((q n : ℝ) * |T (expMap h) (y n)|) * Real.exp (((q n : ℝ) - 1) * h (y n)) :=
        mul_le_mul h1 hexp_lower (Real.exp_pos _).le (by positivity)
      _ = (q n : ℝ) * Real.exp (((q n : ℝ) - 1) * h (y n)) * |T (expMap h) (y n)| := by ring
  have hcontra : |T F x| + 1 < ((n + 1 : ℝ) / 2) * Real.exp (-1) := by
    have hn' : (N₄ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hmul : 2 * (|T F x| + 1) < (N₄ : ℝ) * Real.exp (-1) :=
      (div_lt_iff₀ (Real.exp_pos _)).mp hN₄
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith
  linarith

/-- If `g x = 1`, then `T g x = 0`. -/
private lemma leibnizOp_eq_zero_of_apply_eq_one {r : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) (g : C(Ω, ℝ)) (x : Ω) (hgx : g x = 1) :
    T g x = 0 := by
  have hg_pos : ∀ᶠ y in 𝓝 x, 0 < g y := by
    have hcont : ContinuousAt g x := g.continuous.continuousAt
    rw [ContinuousAt, hgx] at hcont
    exact hcont.eventually (Ioi_mem_nhds zero_lt_one)
  rw [Metric.eventually_nhds_iff] at hg_pos
  obtain ⟨δ, hδ, hball⟩ := hg_pos
  let η : C(Ω, ℝ) := ⟨fun y ↦ min 1 (max 0 (2 - 2 * dist y.1 x.1 / δ)), by fun_prop⟩
  let gPos : C(Ω, ℝ) := 1 + η * (g - 1)
  have hgPos_pos : ∀ y : Ω, 0 < gPos y := by
    intro y
    simp only [gPos, ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.mul_apply,
      ContinuousMap.sub_apply, η, ContinuousMap.coe_mk]
    by_cases hy : dist y.1 x.1 < δ
    · have hy' : dist y x < δ := hy
      have hgy := hball hy'
      set t : ℝ := min 1 (max 0 (2 - 2 * dist y.1 x.1 / δ))
      have ht0 : 0 ≤ t := le_min zero_le_one (le_max_left _ _)
      have ht1 : t ≤ 1 := min_le_left _ _
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · simp [← h0]
      · have hprod : 0 < t * g y := mul_pos hpos hgy
        linarith
    · have h0 : max 0 (2 - 2 * dist y.1 x.1 / δ) = 0 := by
        refine max_eq_left ?_
        have h1 : 1 ≤ dist y.1 x.1 / δ := (one_le_div hδ).mpr (not_lt.mp hy)
        have h2 : 2 * dist y.1 x.1 / δ = 2 * (dist y.1 x.1 / δ) := by ring
        linarith
      simp [h0]
  let h : C(Ω, ℝ) := ⟨fun y ↦ Real.log (gPos y), by
    rw [continuous_iff_continuousAt]
    intro y
    exact (Real.continuousAt_log (hgPos_pos y).ne').comp gPos.continuous.continuousAt⟩
  have hhx : h x = 0 := by
    simp [h, gPos, η, hgx]
  have hev : (expMap h : Ω → ℝ) =ᶠ[𝓝 x] (g : Ω → ℝ) := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    have hy' : dist y.1 x.1 < δ / 2 := hy
    have hpos := hgPos_pos y
    simp only [expMap, h, ContinuousMap.coe_mk, Real.exp_log hpos]
    have hηy : η y = 1 := by
      simp only [η, ContinuousMap.coe_mk]
      refine min_eq_left (le_max_of_le_right ?_)
      have h2 : 2 * dist y.1 x.1 / δ ≤ 1 := by
        rw [div_le_one hδ]
        linarith
      linarith
    simp [gPos, hηy]
  rw [← leibnizOp_eq_of_eventuallyEq (f := expMap h) (g := g) hT hev]
  exact leibnizOp_exp_eq_zero_of_apply_eq_zero hT h x hhx

/-- Evaluation of a Leibniz operator on constant functions `x ↦ Real.exp t`. -/
private lemma leibnizOp_const_exp {r : ℕ} (hr : 0 < r)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))}
    {T : C(Ω, ℝ) → C(Ω, ℝ)} (hT : IsLeibnizOp Ω T) (t : ℝ) (x : Ω) :
    T (ContinuousMap.const Ω (Real.exp t)) x =
      Real.exp t * t * (Real.exp (-1) * T (ContinuousMap.const Ω (Real.exp 1)) x) := by
  let c : C(Ω, ℝ) := Real.exp (-1) • T (ContinuousMap.const Ω (Real.exp 1))
  let ψ : Ω → ℝ → ℝ := fun z s ↦ Real.exp (-s) * T (ContinuousMap.const Ω (Real.exp s)) z
  have hψ_add : ∀ (z : Ω) (s₁ s₂ : ℝ), ψ z (s₁ + s₂) = ψ z s₁ + ψ z s₂ := by
    intro z s₁ s₂
    have hconst : ContinuousMap.const Ω (Real.exp (s₁ + s₂)) =
        ContinuousMap.const Ω (Real.exp s₁) * ContinuousMap.const Ω (Real.exp s₂) := by
      ext w; simp [Real.exp_add]
    have h1 := DFunLike.congr_fun (hT (ContinuousMap.const Ω (Real.exp s₁))
      (ContinuousMap.const Ω (Real.exp s₂))) z
    rw [← hconst] at h1
    simp only [ψ, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.const_apply] at h1 ⊢
    rw [h1, neg_add, Real.exp_add]
    have hexp1 : Real.exp (-s₁) * Real.exp s₁ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp2 : Real.exp (-s₂) * Real.exp s₂ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-s₁) * Real.exp (-s₂) *
          (Real.exp s₁ * T (ContinuousMap.const Ω (Real.exp s₂)) z +
            T (ContinuousMap.const Ω (Real.exp s₁)) z * Real.exp s₂) =
        (Real.exp (-s₁) * Real.exp s₁) *
            (Real.exp (-s₂) * T (ContinuousMap.const Ω (Real.exp s₂)) z) +
          (Real.exp (-s₂) * Real.exp s₂) *
            (Real.exp (-s₁) * T (ContinuousMap.const Ω (Real.exp s₁)) z) := by
        ring
      _ = Real.exp (-s₁) * T (ContinuousMap.const Ω (Real.exp s₁)) z +
          Real.exp (-s₂) * T (ContinuousMap.const Ω (Real.exp s₂)) z := by
        rw [hexp1, hexp2]; ring
  have hψ_rat : ∀ (z : Ω) (q : ℚ), ψ z (q : ℝ) = (q : ℝ) * c z := by
    have hψ_zero : ∀ z : Ω, ψ z 0 = 0 := by
      intro z
      have h0 := hψ_add z 0 0
      rw [add_zero] at h0
      linarith
    have hψ_neg : ∀ (z : Ω) (s : ℝ), ψ z (-s) = -ψ z s := by
      intro z s
      have h0 := hψ_add z s (-s)
      rw [add_neg_cancel, hψ_zero] at h0
      linarith
    have hψ_nsmul : ∀ (z : Ω) (n : ℕ) (s : ℝ), ψ z ((n : ℝ) * s) = (n : ℝ) * ψ z s := by
      intro z n s
      induction n with
      | zero => simp [hψ_zero]
      | succ k ih =>
        have hstep : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
        rw [hstep, hψ_add, ih]
        push_cast; ring
    have hψ_zsmul : ∀ (z : Ω) (m : ℤ) (s : ℝ), ψ z ((m : ℝ) * s) = (m : ℝ) * ψ z s := by
      intro z m s
      rcases m with n | n
      · simpa using hψ_nsmul z n s
      · have hneg : ((Int.negSucc n : ℤ) : ℝ) * s = -(((n + 1 : ℕ) : ℝ) * s) := by
          push_cast; ring
        rw [hneg, hψ_neg, hψ_nsmul]
        push_cast; ring
    intro z q
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hq_mul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [mul_comm, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast]
    have h1 := hψ_nsmul z q.den (q : ℝ)
    rw [hq_mul] at h1
    have h2 : ψ z (q.num : ℝ) = (q.num : ℝ) * c z := by
      have hnum := hψ_zsmul z q.num 1
      rw [mul_one] at hnum
      have hψ1 : ψ z 1 = c z := by simp [ψ, c]
      rwa [hψ1] at hnum
    rw [h2, ← hq_mul] at h1
    have h1' : (q.den : ℝ) * ψ z (q : ℝ) = (q.den : ℝ) * ((q : ℝ) * c z) := by
      linear_combination -h1
    exact mul_left_cancel₀ hden_ne h1'
  obtain ⟨δ_Ω, hδ_Ω, hball_Ω⟩ := Metric.isOpen_iff.mp Ω.isOpen x.1 x.2
  let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, hr⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let idx : ℕ → ℕ := Nat.rec 0 fun _ m ↦ 4 * m + 6
  have hidx_ge : ∀ k : ℕ, k ≤ idx k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hstep : idx (k + 1) = 4 * idx k + 6 := rfl
      omega
  let d : ℕ → ℝ := fun n ↦ min 1 (δ_Ω / 2) / (n + 2 : ℝ)
  have hmin_pos : 0 < min 1 (δ_Ω / 2) := lt_min zero_lt_one (div_pos hδ_Ω (by norm_num))
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ div_pos hmin_pos (by positivity)
  have hd_lt_Ω : ∀ n : ℕ, d n < δ_Ω := by
    intro n
    have h1 : d n ≤ min 1 (δ_Ω / 2) :=
      div_le_self hmin_pos.le (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    exact lt_of_le_of_lt (le_trans h1 (min_le_right _ _)) (half_lt_self hδ_Ω)
  have hd_le_inv : ∀ n : ℕ, d n ≤ 1 / (n + 2 : ℝ) := fun n ↦
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hd_quarter : ∀ n : ℕ, d (4 * n + 6) ≤ d n / 4 := by
    intro n
    dsimp [d]
    have heq : min 1 (δ_Ω / 2) / ((4 * n + 6 : ℕ) + 2 : ℝ) =
        (min 1 (δ_Ω / 2) / (n + 2 : ℝ)) / 4 := by
      push_cast; field_simp; ring
    exact heq.le
  let y : ℕ → Ω := fun k ↦
    ⟨x.1 + d (idx k) • e₀, hball_Ω (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hd_pos (idx k)), he₀_norm, mul_one]
      exact hd_lt_Ω (idx k))⟩
  have hy_dist : ∀ k : ℕ, dist (y k).1 x.1 = d (idx k) := fun k ↦ by
    simp [y, dist_eq_norm, norm_smul, abs_of_pos (hd_pos (idx k)), he₀_norm]
  have hy_pos : ∀ k : ℕ, 0 < dist (y k).1 x.1 := fun k ↦ by rw [hy_dist]; exact hd_pos _
  have hy_lt_inv : ∀ k : ℕ, dist (y k).1 x.1 ≤ 1 / (k + 1 : ℝ) := by
    intro k
    rw [hy_dist]
    refine le_trans (hd_le_inv (idx k)) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk' : (k : ℝ) ≤ Nat.cast (idx k) := Nat.cast_le.mpr (hidx_ge k)
    linarith
  have hy_quarter : ∀ k : ℕ, dist (y (k + 1)).1 x.1 ≤ dist (y k).1 x.1 / 4 := fun k ↦ by
    rw [hy_dist (k + 1), hy_dist k]
    exact hd_quarter (idx k)
  let rad : ℕ → ℝ := fun k ↦ dist (y k).1 x.1 / 3
  have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ div_pos (hy_pos k) (by norm_num)
  have hrad_third : ∀ k : ℕ, rad k ≤ dist (y k).1 x.1 / 3 := fun _ ↦ le_rfl
  have hex_q : ∀ k : ℕ, ∃ qk : ℚ, |(qk : ℝ) - t| ≤ 1 / (k + 1 : ℝ) := by
    intro k
    obtain ⟨qk, hq1, hq2⟩ := exists_rat_btwn (show t - 1 / (k + 1 : ℝ) < t + 1 / (k + 1 : ℝ) by
      linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity])
    refine ⟨qk, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq_approx using hex_q
  obtain ⟨H₀, hH₀_x, hH₀_eq⟩ := exists_continuous_glued_seq x y rad
    (fun k ↦ ContinuousMap.const Ω ((q k : ℝ) - t)) 1 zero_lt_one
    hy_pos hy_lt_inv hy_quarter hrad_pos hrad_third (fun k _ _ ↦ by simpa using hq_approx k)
  let H : C(Ω, ℝ) := ContinuousMap.const Ω t + H₀
  have hHx : H x = t := by simp [H, hH₀_x]
  let F : C(Ω, ℝ) := expMap H
  have hTF_eval : ∀ k : ℕ, T F (y k) = Real.exp (q k : ℝ) * (q k : ℝ) * c (y k) := by
    intro k
    have hev : (F : Ω → ℝ) =ᶠ[𝓝 (y k)] (ContinuousMap.const Ω (Real.exp (q k : ℝ)) : Ω → ℝ) := by
      filter_upwards [hH₀_eq k] with z hz
      simp only [F, H, expMap, ContinuousMap.coe_mk, ContinuousMap.add_apply,
        ContinuousMap.const_apply] at hz ⊢
      rw [hz]
      ring_nf
    rw [leibnizOp_eq_of_eventuallyEq
      (f := F) (g := ContinuousMap.const Ω (Real.exp (q k : ℝ))) hT hev]
    have hqr := hψ_rat (y k) (q k)
    simp only [ψ] at hqr
    calc
      T (ContinuousMap.const Ω (Real.exp (q k : ℝ))) (y k) =
          Real.exp (q k : ℝ) * (Real.exp (-(q k : ℝ)) *
            T (ContinuousMap.const Ω (Real.exp (q k : ℝ))) (y k)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (q k : ℝ) * ((q k : ℝ) * c (y k)) := by rw [hqr]
      _ = Real.exp (q k : ℝ) * (q k : ℝ) * c (y k) := by ring
  have hy_tendsto : Filter.Tendsto y Filter.atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h2 : 1 / (k + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hmul : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact lt_of_le_of_lt (hy_lt_inv k) h2
  have hq_tendsto : Filter.Tendsto (fun k : ℕ ↦ (q k : ℝ)) Filter.atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h2 : 1 / (k + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hmul : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact lt_of_le_of_lt (hq_approx k) h2
  have hlim1 : Filter.Tendsto (fun k ↦ T F (y k)) Filter.atTop (𝓝 (T F x)) :=
    (T F).continuous.continuousAt.tendsto.comp hy_tendsto
  have hlim2 : Filter.Tendsto (fun k ↦ Real.exp (q k : ℝ) * (q k : ℝ) * c (y k))
      Filter.atTop (𝓝 (Real.exp t * t * c x)) := by
    refine ((Real.continuous_exp.continuousAt.tendsto.comp hq_tendsto).mul hq_tendsto).mul ?_
    exact c.continuous.continuousAt.tendsto.comp hy_tendsto
  have hTFx : T F x = Real.exp t * t * c x := by
    have hlim2' : Filter.Tendsto (fun k ↦ T F (y k)) Filter.atTop (𝓝 (Real.exp t * t * c x)) := by
      simpa only [hTF_eval] using hlim2
    exact tendsto_nhds_unique hlim1 hlim2'
  let Gprod : C(Ω, ℝ) := F * ContinuousMap.const Ω (Real.exp (-t))
  have hGprod_x : Gprod x = 1 := by
    simp [Gprod, F, expMap, hHx, ← Real.exp_add]
  have hTG := leibnizOp_eq_zero_of_apply_eq_one hT Gprod x hGprod_x
  dsimp [Gprod] at hTG
  rw [hT F (ContinuousMap.const Ω (Real.exp (-t)))] at hTG
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply] at hTG
  have hFx : F x = Real.exp t := by simp [F, expMap, hHx]
  have h_inv_const : T (ContinuousMap.const Ω (Real.exp (-t))) x =
      -Real.exp (-2 * t) * T (ContinuousMap.const Ω (Real.exp t)) x := by
    have h1 : ContinuousMap.const Ω (Real.exp t) * ContinuousMap.const Ω (Real.exp (-t)) = 1 := by
      ext w; simp [← Real.exp_add]
    have h2 := DFunLike.congr_fun (congr_arg T h1) x
    rw [leibnizOp_one hT, hT _ _] at h2
    simp only [ContinuousMap.zero_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.const_apply] at h2
    have h3 : T (ContinuousMap.const Ω (Real.exp (-t))) x =
        -Real.exp (-t) * Real.exp (-t) * T (ContinuousMap.const Ω (Real.exp t)) x := by
      calc
        T (ContinuousMap.const Ω (Real.exp (-t))) x =
            Real.exp (-t) * (Real.exp t * T (ContinuousMap.const Ω (Real.exp (-t))) x) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-t) * (-(T (ContinuousMap.const Ω (Real.exp t)) x * Real.exp (-t))) := by
          congr 1
          linear_combination h2
        _ = -Real.exp (-t) * Real.exp (-t) * T (ContinuousMap.const Ω (Real.exp t)) x := by ring
    have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc
      T (ContinuousMap.const Ω (Real.exp (-t))) x =
          -Real.exp (-t) * Real.exp (-t) * T (ContinuousMap.const Ω (Real.exp t)) x := h3
      _ = -(Real.exp (-t) * Real.exp (-t)) * T (ContinuousMap.const Ω (Real.exp t)) x := by ring
      _ = -Real.exp (-2 * t) * T (ContinuousMap.const Ω (Real.exp t)) x := by rw [hexp2]
  rw [hFx, h_inv_const, hTFx] at hTG
  have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
  have hcancel : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have hfinal : Real.exp (-t) * (Real.exp t * t * c x -
      T (ContinuousMap.const Ω (Real.exp t)) x) = 0 := by
    linear_combination hTG + T (ContinuousMap.const Ω (Real.exp t)) x * hcancel
  have hsub0 : Real.exp t * t * c x - T (ContinuousMap.const Ω (Real.exp t)) x = 0 :=
    (mul_eq_zero.mp hfinal).resolve_left hexp_ne
  simpa [c] using (sub_eq_zero.mp hsub0).symm

/-- **Proposition 1 (`prop_KonMil`)**: Let $r \ge 1$ and $\Omega \subset \mathbb{R}^r$ be an open
subset (in particular, a domain). An operator $T : C(\Omega, \mathbb{R}) \to C(\Omega, \mathbb{R})$
satisfies the Leibniz rule $T(f \cdot g) = f \cdot T(g) + T(f) \cdot g$ for all
$f, g \in C(\Omega, \mathbb{R})$ if and only if there exists $c \in C(\Omega, \mathbb{R})$ such that
$$T(f)(x) = c(x) \cdot f(x) \cdot \ln(|f(x)|)$$
for all $f \in C(\Omega, \mathbb{R})$ and $x \in \Omega$. -/
theorem leibnizOp_iff_exists_continuous_log {r : ℕ} (hr : 0 < r)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T : C(Ω, ℝ) → C(Ω, ℝ)) :
    IsLeibnizOp Ω T ↔
      ∃ c : C(Ω, ℝ), ∀ (f : C(Ω, ℝ)) (x : Ω), T f x = c x * f x * Real.log |f x| := by
  constructor
  · intro hT
    let c : C(Ω, ℝ) := Real.exp (-1) • T (ContinuousMap.const Ω (Real.exp 1))
    refine ⟨c, fun f x ↦ ?_⟩
    by_cases hfx : f x = 0
    · simp [hfx, leibnizOp_eq_zero_of_apply_eq_zero hT f x hfx]
    · let g : C(Ω, ℝ) := (f x)⁻¹ • f
      have hgx : g x = 1 := by simp [g, inv_mul_cancel₀ hfx]
      have hfg : f = ContinuousMap.const Ω (f x) * g := by
        ext y
        simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, g,
          ContinuousMap.smul_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ hfx]
      have hstep1 : T f x = T (ContinuousMap.const Ω (f x)) x := by
        conv_lhs => rw [hfg]
        rw [hT (ContinuousMap.const Ω (f x)) g]
        simp [hgx, leibnizOp_eq_zero_of_apply_eq_one hT g x hgx]
      rw [hstep1]
      rcases lt_or_gt_of_ne hfx with hneg | hpos
      · have hpos' : 0 < -f x := neg_pos.mpr hneg
        have hconst_neg : ContinuousMap.const Ω (f x) = -ContinuousMap.const Ω (-f x) := by
          ext y; simp
        rw [hconst_neg, leibnizOp_neg hT]
        simp only [ContinuousMap.neg_apply]
        have hexp_eq : -f x = Real.exp (Real.log (-f x)) := (Real.exp_log hpos').symm
        rw [hexp_eq, leibnizOp_const_exp hr hT (Real.log (-f x)) x, ← hexp_eq, abs_of_neg hneg]
        dsimp [c]
        ring
      · have hexp_eq : f x = Real.exp (Real.log (f x)) := (Real.exp_log hpos).symm
        rw [hexp_eq, leibnizOp_const_exp hr hT (Real.log (f x)) x, ← hexp_eq, abs_of_pos hpos]
        dsimp [c]
        ring
  · rintro ⟨c, hc⟩ f g
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, hc]
    by_cases hfx : f x = 0
    · simp [hfx]
    by_cases hgx : g x = 0
    · simp [hgx]
    have hfgx : f x * g x ≠ 0 := mul_ne_zero hfx hgx
    rw [abs_mul, Real.log_mul (abs_ne_zero.mpr hfx) (abs_ne_zero.mpr hgx)]
    ring

end LeibnizOperators

end Papers.arxiv_2309_03572
