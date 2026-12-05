module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello,
   Giuseppe Notarstefano, Ruggero Carli, "ADMM-Tracking Gradient for Distributed Optimization
   over Asynchronous and Unreliable Networks", arXiv:2309.14142 (v1),
   https://arxiv.org/abs/2309.14142, DOI: https://doi.org/10.1109/TAC.2025.3539454. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14142.Defs
public import Papers.arxiv_2309_14142.SingularPerturbation
public import Papers.arxiv_2309_14142.AdmmSpectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Star Graph `S_4` Disproofs of Literal Lemma 5 and Theorem 3 for `arXiv:2309.14142v1`

This module formalizes, under standard Lean axioms, a concrete 4-vertex star graph `S_4`
(`starGraph4`) with an always-active agent schedule (`lamStar`) and a 3-periodic link activation
schedule (`betaStar`) satisfying Assumption 3 (`HasNetworkImperfections`) and uniform link
averages (`HasUniformLinkAverages`), where:

1. `counterexample_lemma5_star4`: the projected boundary-layer dynamics of Lemma 5 on
   `admmOrthSub starGraph4 1 10` diverges exponentially at `ρ = 10` and `α = 19 / 20 ∈ (0, 1)`.
2. `counterexample_theorem3_star4`: the full R-ATG primal dynamics of Theorem 3 with
   `f_i(x) = (1 / 2) ‖x‖²` diverges exponentially at `ρ = 10`, `α = 19 / 20`, and `δ = 1 / 2`
   for every sufficiently small step size `γ > 0`.
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder Matrix

public section

/-! ### 0. Shared Elementary Helpers -/

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [norm_sq_fin1, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma hasGradientAt_quad_fin1 (c a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ c * (y 0 - a) ^ 2)
      (WithLp.toLp 2 ![2 * c * (x 0 - a)]) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  have hden : 0 < |c| + 1 := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / (|c| + 1), div_pos hε hden, fun h hh ↦ ?_⟩
  have hnorm : ‖h‖ < ε / (|c| + 1) := by simpa [dist_zero_right] using hh
  have hrem : c * ((x + h) 0 - a) ^ 2 - c * (x 0 - a) ^ 2 -
      innerSL ℝ (WithLp.toLp 2 ![2 * c * (x 0 - a)]) h = c * (h 0) ^ 2 := by
    simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.add_apply,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero]
    ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_pow, ← norm_fin1 h]
  have hle : |c| * ‖h‖ ≤ ε := by
    have h1 : (|c| + 1) * ‖h‖ ≤ ε := le_of_lt ((lt_div_iff₀' hden).1 hnorm)
    nlinarith [norm_nonneg h]
  calc |c| * ‖h‖ ^ 2 = (|c| * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

private lemma isProblemSetup_half_sq {N : ℕ} (hN : 0 < N) :
    let f : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let g : Fin N → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    IsProblemSetup f g (N : ℝ) 1 ∧ IsMinOn (aggObj f) Set.univ 0 := by
  intro f g
  have hgrad : ∀ i x, HasGradientAt (f i) (g i x) x := fun i x ↦ by
    have h := hasGradientAt_quad_fin1 (1 / 2) 0 x
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 0) ^ 2) = f i := by
      ext y; simp [f]
    have hg_eq : WithLp.toLp 2 ![2 * (1 / 2 : ℝ) * (x 0 - 0)] = g i x := by
      apply PiLp.ext; intro j; fin_cases j; simp [g]
    rwa [hfun, hg_eq] at h
  have hagg_grad : ∀ x ∈ Set.univ, HasGradientAt (aggObj f) (aggGrad g x) x := fun x _ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hsum : ∀ s : Finset (Fin N), HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y)
        (∑ i ∈ s, innerSL ℝ (g i x)) x := fun s ↦ by
      classical
      refine Finset.induction_on s (by simpa using hasFDerivAt_const (0 : ℝ) x) fun a s ha ih ↦ ?_
      simpa [Finset.sum_insert ha] using
        ((hasGradientAt_iff_hasFDerivAt_innerSL).1 (hgrad a x)).fun_add ih
    have hlin : (∑ i : Fin N, innerSL ℝ (g i x)) = innerSL ℝ (aggGrad g x) := by
      ext v; simp [aggGrad_def, map_sum]
    have hobj : aggObj f = fun y ↦ ∑ i : Fin N, f i y := funext fun y ↦ aggObj_def f y
    rw [hobj, ← hlin]; exact hsum Finset.univ
  constructor
  · rw [isProblemSetup_def]
    refine ⟨Nat.cast_pos.2 hN, by norm_num, ?_, hgrad, fun _ ↦ LipschitzWith.id⟩
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hagg_grad]
    intro x _ y _
    have hsub : aggGrad g y - aggGrad g x = (N : ℝ) • (y - x) := by
      simp only [aggGrad_def, g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub]
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · intro x _
    change aggObj f 0 ≤ aggObj f x
    simp only [aggObj_def, f, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma one_add_mul_le_pow_real {x : ℝ} (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    rw [pow_succ, Nat.cast_succ]; nlinarith

private lemma hasUniformTimeAvg_of_periodic {s : ℕ → ℝ} {p : ℕ} {S : ℝ}
    (hp : 1 ≤ p) (hper : ∀ t, s (t + p) = s t)
    (hsum : ∑ k ∈ Finset.range p, s k = S) (hbdd : ∀ t, 0 ≤ s t ∧ s t ≤ 1) :
    HasUniformTimeAvg s (S / (p : ℝ)) := by
  have hmod : ∀ t, s t = s (t % p) := fun t ↦ by
    have hdiv : ∀ q r, s (r + q * p) = s r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [show r + (q + 1) * p = (r + q * p) + p by ring, hper, ih]
    conv_lhs => rw [← Nat.mod_add_div t p, mul_comm]
    exact hdiv (t / p) (t % p)
  have hblock : ∀ a, ∑ k ∈ Finset.range p, s (a + k) = S := fun a ↦ by
    rw [← hsum]
    refine Finset.sum_bij (fun k _ ↦ (a + k) % p)
      (fun _ _ ↦ Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have hsub : k₁ % p = k₂ % p := Nat.ModEq.add_left_cancel' a heq
        rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hk₁),
          Nat.mod_eq_of_lt (Finset.mem_range.1 hk₂)] at hsub)
      (fun j hj ↦ by
        have hjlt := Finset.mem_range.1 hj
        have hma : a % p < p := Nat.mod_lt a (by omega)
        refine ⟨(p + j - a % p) % p, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
        calc (a + (p + j - a % p) % p) % p
            = (a % p + (p + j - a % p) % p % p) % p := Nat.add_mod _ _ _
          _ = (a % p % p + (p + j - a % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (a % p + (p + j - a % p)) % p := (Nat.add_mod _ _ _).symm
          _ = (j + p) % p := by congr 1; omega
          _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjlt])
      (fun k _ ↦ hmod (a + k))
  have hS_nn : 0 ≤ S := hsum ▸ Finset.sum_nonneg fun k _ ↦ (hbdd k).1
  have hS_le : S ≤ (p : ℝ) :=
    hsum ▸ le_trans (Finset.sum_le_sum fun k _ ↦ (hbdd k).2) (by simp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  rw [hasUniformTimeAvg_def]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((p : ℝ) / ε)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun T hT t ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.2 (by have := le_trans (le_max_left 1 N₀) hT; omega)
  have hIcc : ∑ τ ∈ Finset.Icc (t + 1) (t + T), s τ = ∑ k ∈ Finset.range T, s (t + 1 + k) :=
    Finset.sum_bij (fun τ _ ↦ τ - (t + 1))
      (fun _ hτ ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hτ; omega))
      (fun _ ha _ hb h ↦ by have := Finset.mem_Icc.1 ha; have := Finset.mem_Icc.1 hb; omega)
      (fun k hk ↦ ⟨t + 1 + k,
        Finset.mem_Icc.2 (by have := Finset.mem_range.1 hk; omega), by omega⟩)
      (fun _ hτ ↦ by congr 1; have := Finset.mem_Icc.1 hτ; omega)
  have hq : ∀ q a, ∑ k ∈ Finset.range (q * p), s (a + k) = (q : ℝ) * S := fun q a ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * p = q * p + p by ring, Finset.sum_range_add, ih, Nat.cast_succ,
        show ∑ x ∈ Finset.range p, s (a + (q * p + x)) =
          ∑ x ∈ Finset.range p, s ((a + q * p) + x) from
          Finset.sum_congr rfl fun _ _ ↦ by congr 1; omega, hblock]
      ring
  have hT_nat : T = (T / p) * p + T % p := by
    have hdiv := Nat.div_add_mod T p; rw [mul_comm] at hdiv; exact hdiv.symm
  have hsplit : ∑ k ∈ Finset.range T, s (t + 1 + k) =
      ((T / p : ℕ) : ℝ) * S + ∑ k ∈ Finset.range (T % p), s (t + 1 + (T / p) * p + k) := by
    conv_lhs => rw [hT_nat]
    rw [Finset.sum_range_add, hq]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by congr 1; omega)
  set R : ℝ := ∑ k ∈ Finset.range (T % p), s (t + 1 + (T / p) * p + k)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ (hbdd _).1
  have hR_le : R ≤ ((T % p : ℕ) : ℝ) :=
    le_trans (Finset.sum_le_sum fun _ _ ↦ (hbdd _).2) (by simp)
  have hrem_lt : ((T % p : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.2 (Nat.mod_lt T (by omega))
  have hT_eq : (T : ℝ) = ((T / p : ℕ) : ℝ) * (p : ℝ) + ((T % p : ℕ) : ℝ) := by
    exact_mod_cast hT_nat
  have hstep : (T : ℝ)⁻¹ * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s τ) - S / (p : ℝ) =
      (R - ((T % p : ℕ) : ℝ) * (S / (p : ℝ))) / (T : ℝ) := by
    rw [hIcc, hsplit]; field_simp [ne_of_gt hp_pos, ne_of_gt hT_pos]; rw [hT_eq]; ring
  have habs : |R - ((T % p : ℕ) : ℝ) * (S / (p : ℝ))| ≤ (p : ℝ) := by
    have hSp_nn : 0 ≤ S / (p : ℝ) := div_nonneg hS_nn (le_of_lt hp_pos)
    have hSp_le : S / (p : ℝ) ≤ 1 := (div_le_one hp_pos).2 hS_le
    rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (T % p)]
  rw [hstep, abs_div, abs_of_pos hT_pos]
  have hT_gt : (p : ℝ) / ε < (T : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.2 (le_trans (le_max_right 1 N₀) hT))
  calc |R - ((T % p : ℕ) : ℝ) * (S / (p : ℝ))| / (T : ℝ) ≤ (p : ℝ) / (T : ℝ) :=
        div_le_div_of_nonneg_right habs (le_of_lt hT_pos)
    _ < ε := (div_lt_iff₀ hT_pos).2 (by linarith [(div_lt_iff₀ hε).1 hT_gt])

/-! ### 1. Star Graph `S_4` and 3-Periodic Activation Schedule -/

/-- The 4-vertex star graph `S_4` with center `0` and leaves `1, 2, 3`. -/
def starGraph4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

lemma starGraph4_adj_iff (u v : Fin 4) :
    starGraph4.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by rfl

instance instDecidableRelStarGraph4Adj : DecidableRel starGraph4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- The star graph `S_4` is connected. -/
theorem starGraph4_connected : starGraph4.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 4, starGraph4.Reachable 0 w := fun w ↦
    if hw : w = 0 then by subst hw; exact SimpleGraph.Reachable.refl 0
    else SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
  exact (h0 u).symm.trans (h0 v)

/-- Always-active agent schedule `λ_i(t) = true` on `S_4`. -/
def lamStar (_t : ℕ) (_i : Fin 4) : Bool := true

@[simp]
lemma lamStar_apply (t : ℕ) (i : Fin 4) : lamStar t i = true := by rfl

/-- 3-periodic link activation schedule `β_{ij}(t)` on `S_4`: activates `(0,2),(3,0)` at
`t ≡ 0 (mod 3)`, `(1,0),(0,3)` at `t ≡ 1 (mod 3)`, and `(0,1),(2,0)` at `t ≡ 2 (mod 3)`. -/
def betaStar (t : ℕ) (e : Arc starGraph4) : Bool :=
  match t % 3 with
  | 0 => (e.1 == (0, 2)) || (e.1 == (3, 0))
  | 1 => (e.1 == (1, 0)) || (e.1 == (0, 3))
  | _ => (e.1 == (0, 1)) || (e.1 == (2, 0))

lemma betaStar_def (t : ℕ) (e : Arc starGraph4) :
    betaStar t e =
      match t % 3 with
      | 0 => (e.1 == (0, 2)) || (e.1 == (3, 0))
      | 1 => (e.1 == (1, 0)) || (e.1 == (0, 3))
      | _ => (e.1 == (0, 1)) || (e.1 == (2, 0)) := by rfl

private def starArc : Fin 6 → Arc starGraph4
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 0), by decide⟩ | 4 => ⟨(2, 0), by decide⟩ | 5 => ⟨(3, 0), by decide⟩

private def starIdx (e : Arc starGraph4) : Fin 6 :=
  match e.1 with
  | (0, 1) => 0 | (0, 2) => 1 | (0, 3) => 2 | (1, 0) => 3 | (2, 0) => 4 | _ => 5

private lemma starArc_starIdx (e : Arc starGraph4) : starArc (starIdx e) = e := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  dsimp only at huv; rw [starGraph4_adj_iff] at huv
  fin_cases u <;> fin_cases v <;> simp_all [starArc, starIdx]

private lemma starIdx_starArc (k : Fin 6) : starIdx (starArc k) = k := by fin_cases k <;> rfl

private lemma betaStar_starArc (t : ℕ) (k : Fin 6) :
    betaStar t (starArc k) =
      match t % 3 with
      | 0 => decide (k = 1 ∨ k = 5)
      | 1 => decide (k = 3 ∨ k = 2)
      | _ => decide (k = 0 ∨ k = 4) := by
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> fin_cases k <;> simp [betaStar, hm, starArc]

/-- The 3-periodic schedule on `S_4` satisfies Assumption 3 (`HasNetworkImperfections`). -/
theorem starGraph4_hasNetworkImperfections :
    HasNetworkImperfections starGraph4 lamStar betaStar := by
  rw [hasNetworkImperfections_def]
  constructor
  · refine ⟨3, ?_⟩
    rw [isEssentiallyCyclic_def]
    refine ⟨by omega, fun t ↦ ⟨fun i ↦ ⟨t + 1, Finset.mem_Icc.2 (by omega), rfl⟩, fun e ↦ ?_⟩⟩
    have hrem : ∀ r : ℕ, r < 3 → ∃ τ ∈ Finset.Icc (t + 1) (t + 3), τ % 3 = r := fun r hr ↦ by
      by_cases h1 : (t + 1) % 3 = r
      · exact ⟨t + 1, Finset.mem_Icc.2 (by omega), h1⟩
      · by_cases h2 : (t + 2) % 3 = r
        · exact ⟨t + 2, Finset.mem_Icc.2 (by omega), h2⟩
        · exact ⟨t + 3, Finset.mem_Icc.2 (by omega), by omega⟩
    rw [← starArc_starIdx e]; generalize starIdx e = k
    fin_cases k
    · rcases hrem 2 (by omega) with ⟨τ, hτ, hm⟩
      exact ⟨τ, hτ, by simp [betaStar_starArc, hm]⟩
    · rcases hrem 0 (by omega) with ⟨τ, hτ, hm⟩
      exact ⟨τ, hτ, by simp [betaStar_starArc, hm]⟩
    · rcases hrem 1 (by omega) with ⟨τ, hτ, hm⟩
      exact ⟨τ, hτ, by simp [betaStar_starArc, hm]⟩
    · rcases hrem 1 (by omega) with ⟨τ, hτ, hm⟩
      exact ⟨τ, hτ, by simp [betaStar_starArc, hm]⟩
    · rcases hrem 2 (by omega) with ⟨τ, hτ, hm⟩
      exact ⟨τ, hτ, by simp [betaStar_starArc, hm]⟩
    · rcases hrem 0 (by omega) with ⟨τ, hτ, hm⟩
      exact ⟨τ, hτ, by simp [betaStar_starArc, hm]⟩
  · intro i
    have h := hasUniformTimeAvg_of_periodic (s := fun t ↦ boolInd (lamStar t i))
      (p := 1) (S := 1) le_rfl (fun _ ↦ rfl) (by simp)
      (fun _ ↦ ⟨boolInd_nonneg _, boolInd_le_one _⟩)
    rw [Nat.cast_one, div_one] at h
    exact ⟨1, h⟩

/-- Every directed arc in `S_4` has uniform Cesàro average `1 / 3` under `(lamStar, betaStar)`. -/
theorem starGraph4_hasUniformLinkAverages :
    HasUniformLinkAverages starGraph4 lamStar betaStar := by
  rw [hasUniformLinkAverages_def]
  intro e
  rw [← starArc_starIdx e]; generalize starIdx e = k
  refine ⟨1 / 3, ?_⟩
  have hsum : ∑ r ∈ Finset.range 3,
      boolInd (lamStar r (starArc k).1.1 && betaStar r (starArc k)) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [lamStar_apply, Bool.true_and, betaStar_starArc]
    fin_cases k <;> norm_num [boolInd_true, boolInd_false]
  have h := hasUniformTimeAvg_of_periodic
    (s := fun t ↦ boolInd (lamStar t (starArc k).1.1 && betaStar t (starArc k)))
    (p := 3) (S := 1) (by omega) (fun t ↦ by simp [lamStar, betaStar]) hsum
    (fun t ↦ ⟨boolInd_nonneg _, boolInd_le_one _⟩)
  simpa only [Nat.cast_ofNat] using h

/-- Because `S_4` is a tree, `ker(K) = {0}` at `ρ = 10` (and thus `ker(K)ᗮ = ⊤`). -/
theorem starGraph4_admmKerSub_eq_bot : admmKerSub starGraph4 1 10 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  have h0 := (admmOp_eq_zero_iff starGraph4 (by norm_num : (0 : ℝ) < 10) z).1 hz
  have hleaf : ∀ (j : Fin 4) (hj : j ≠ 0), z ⟨(j, 0), Or.inr ⟨rfl, hj⟩⟩ = 0 := fun j hj ↦ by
    have hi := congrArg (fun v : TotalVec 4 1 ↦ v j) h0.1
    rw [incAdjOp_apply, PiLp.zero_apply] at hi
    have hfilt : Finset.univ.filter (fun e : Arc starGraph4 ↦ e.1.1 = j) =
        {⟨(j, 0), Or.inr ⟨rfl, hj⟩⟩} := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro he; subst he
        rcases (starGraph4_adj_iff u v).1 huv with ⟨hu0, _⟩ | ⟨hv0, _⟩
        · exact absurd hu0 hj
        · subst hv0; rfl
      · intro he; exact congrArg (fun a : Arc starGraph4 ↦ a.1.1) he
    rwa [hfilt, Finset.sum_singleton] at hi
  apply PiLp.ext; rintro ⟨⟨u, v⟩, huv⟩
  rcases (starGraph4_adj_iff u v).1 huv with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
  · subst hu0
    have hsw := congrArg (fun w : DualSpace starGraph4 1 ↦ w ⟨(0, v), huv⟩) h0.2
    rw [swapOp_apply, PiLp.neg_apply,
      show arcSwap ⟨(0, v), huv⟩ = ⟨(v, 0), Or.inr ⟨rfl, hv0⟩⟩ from Subtype.ext (arcSwap_fst _),
      hleaf v hv0] at hsw
    exact neg_eq_zero.1 hsw.symm
  · subst hv0; exact hleaf u hu0

/-! ### 2. Pure-Integer 6×6 Matrix `M₃` and Certified Elimination Determinant Bounds -/

/-- `341 * K` with exact integer entries (`341 = 11 * 31`). -/
private def starKZ (i j : Fin 6) : ℤ :=
  match i, j with
  | 0, 0 => 341 | 0, 3 => -279 | 1, 1 => 341 | 1, 4 => -279 | 2, 2 => 341 | 2, 5 => -279
  | 3, 0 => 121 | 3, 1 => -220 | 3, 2 => -220 | 3, 3 => 341
  | 4, 0 => -220 | 4, 1 => 121 | 4, 2 => -220 | 4, 4 => 341
  | 5, 0 => -220 | 5, 1 => -220 | 5, 2 => 121 | 5, 5 => 341
  | _, _ => 0

/-- `6820 * T(a, b)` with exact integer entries (`6820 = 20 * 341`). -/
private def starStepZ (a b : Fin 6) (i j : Fin 6) : ℤ :=
  (if i = j then 6820 else 0) - (if i = a ∨ i = b then 19 * starKZ i j else 0)

private def matMul6Z (A B : Fin 6 → Fin 6 → ℤ) (i j : Fin 6) : ℤ :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j +
    A i 3 * B 3 j + A i 4 * B 4 j + A i 5 * B 5 j

private def listOfMat6Z (A : Fin 6 → Fin 6 → ℤ) : List (List ℤ) :=
  (List.finRange 6).map fun i ↦ (List.finRange 6).map fun j ↦ A i j

private def mat6ZOfList (rows : List (List ℤ)) (i j : Fin 6) : ℤ :=
  (rows.getD i.1 []).getD j.1 0

private def starT0Z : Fin 6 → Fin 6 → ℤ := starStepZ 1 5
private def starT1Z : Fin 6 → Fin 6 → ℤ := starStepZ 3 2
private def starT2Z : Fin 6 → Fin 6 → ℤ := starStepZ 0 4
private def starM3ZList : List (List ℤ) :=
  listOfMat6Z (matMul6Z starT2Z (mat6ZOfList (listOfMat6Z (matMul6Z starT1Z starT0Z))))
private def starM3Z : Fin 6 → Fin 6 → ℤ := mat6ZOfList starM3ZList

private def shiftStarM3Z (c : ℤ) (i j : Fin 6) : ℤ :=
  (if i = j then c * 6820 ^ 3 else 0) - starM3Z i j

private def elimStep6Z (p : Fin 6) (st : List (List ℤ) × List (List ℤ)) :
    List (List ℤ) × List (List ℤ) :=
  let P := mat6ZOfList st.1; let U := mat6ZOfList st.2
  let piv := U p p; let a : ℤ := (piv.natAbs : ℤ)
  (listOfMat6Z fun i j ↦ if p.1 < i.1 then
      let b : ℤ := if 0 ≤ piv then U i p else -U i p
      let g : ℤ := (Int.gcd a b : ℤ)
      (a / g) * P i j - (b / g) * P p j
    else P i j,
   listOfMat6Z fun i j ↦ if p.1 < i.1 then
      let b : ℤ := if 0 ≤ piv then U i p else -U i p
      let g : ℤ := (Int.gcd a b : ℤ)
      (a / g) * U i j - (b / g) * U p j
    else U i j)

private def elim6Z (A : Fin 6 → Fin 6 → ℤ) : List (List ℤ) × List (List ℤ) :=
  let s0 : List (List ℤ) × List (List ℤ) :=
    (listOfMat6Z fun i j ↦ if i = j then 1 else 0, listOfMat6Z A)
  elimStep6Z 4 (elimStep6Z 3 (elimStep6Z 2 (elimStep6Z 1 (elimStep6Z 0 s0))))

private lemma matMul6Z_eq_matrix_mul (A B : Fin 6 → Fin 6 → ℤ) :
    Matrix.of A * Matrix.of B = Matrix.of (matMul6Z A B) := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.of_apply, matMul6Z]

private lemma mul_det_of_elim6Z (A P U : Fin 6 → Fin 6 → ℤ)
    (hPA : ∀ i j : Fin 6, matMul6Z P A i j = U i j)
    (hP : ∀ i j : Fin 6, i.1 < j.1 → P i j = 0)
    (hU : ∀ i j : Fin 6, j.1 < i.1 → U i j = 0) :
    (P 0 0 * P 1 1 * P 2 2 * P 3 3 * P 4 4 * P 5 5) * (Matrix.of A).det =
      U 0 0 * U 1 1 * U 2 2 * U 3 3 * U 4 4 * U 5 5 := by
  have hmul : Matrix.of P * Matrix.of A = Matrix.of U := by
    rw [matMul6Z_eq_matrix_mul]; ext i j; exact hPA i j
  have hP_det : (Matrix.of P).det = ∏ i : Fin 6, P i i := by
    simpa using Matrix.det_of_isLowerTriangular (Matrix.of P) (fun i j hij ↦ hP i j hij)
  have hU_det : (Matrix.of U).det = ∏ i : Fin 6, U i i := by
    simpa using Matrix.det_of_isUpperTriangular (M := Matrix.of U) (fun i j hij ↦ hU i j hij)
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hP_det, hU_det] at hdet
  simpa [Fin.prod_univ_six, mul_assoc] using hdet

private lemma starM3Z_eq_prod :
    Matrix.of starM3Z = Matrix.of starT2Z * (Matrix.of starT1Z * Matrix.of starT0Z) := by
  rw [matMul6Z_eq_matrix_mul, matMul6Z_eq_matrix_mul]; ext i j
  have h : ∀ i j : Fin 6, starM3Z i j = matMul6Z starT2Z (matMul6Z starT1Z starT0Z) i j := by
    decide
  exact h i j

private lemma starM3Z_det_neg1_lt : (Matrix.of (shiftStarM3Z (-1))).det < 0 := by
  let PU := elim6Z (shiftStarM3Z (-1))
  let P := mat6ZOfList PU.1; let U := mat6ZOfList PU.2
  have hmul := mul_det_of_elim6Z (shiftStarM3Z (-1)) P U (by decide) (by decide) (by decide)
  have hPpos : 0 < P 0 0 * P 1 1 * P 2 2 * P 3 3 * P 4 4 * P 5 5 := by decide
  have hUneg : U 0 0 * U 1 1 * U 2 2 * U 3 3 * U 4 4 * U 5 5 < 0 := by decide
  nlinarith

private lemma starM3Z_det_neg2_gt : 0 < (Matrix.of (shiftStarM3Z (-2))).det := by
  let PU := elim6Z (shiftStarM3Z (-2))
  let P := mat6ZOfList PU.1; let U := mat6ZOfList PU.2
  have hmul := mul_det_of_elim6Z (shiftStarM3Z (-2)) P U (by decide) (by decide) (by decide)
  have hPpos : 0 < P 0 0 * P 1 1 * P 2 2 * P 3 3 * P 4 4 * P 5 5 := by decide
  have hUpos : 0 < U 0 0 * U 1 1 * U 2 2 * U 3 3 * U 4 4 * U 5 5 := by decide
  nlinarith

noncomputable section

private def starKR : Matrix (Fin 6) (Fin 6) ℝ :=
  (341 : ℝ)⁻¹ • (Matrix.of starKZ).map Int.cast

private def starStepR (a b : Fin 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  (6820 : ℝ)⁻¹ • (Matrix.of (starStepZ a b)).map Int.cast

private def starT0R : Matrix (Fin 6) (Fin 6) ℝ := starStepR 1 5
private def starT1R : Matrix (Fin 6) (Fin 6) ℝ := starStepR 3 2
private def starT2R : Matrix (Fin 6) (Fin 6) ℝ := starStepR 0 4
private def starM3R : Matrix (Fin 6) (Fin 6) ℝ :=
  ((6820 : ℝ) ^ 3)⁻¹ • (Matrix.of starM3Z).map Int.cast

private lemma starM3R_eq_mul : starM3R = starT2R * (starT1R * starT0R) := by
  have hmap : ((Int.castRingHom ℝ).mapMatrix (Matrix.of starM3Z)) =
      ((Int.castRingHom ℝ).mapMatrix (Matrix.of starT2Z)) *
        (((Int.castRingHom ℝ).mapMatrix (Matrix.of starT1Z)) *
          ((Int.castRingHom ℝ).mapMatrix (Matrix.of starT0Z))) := by
    rw [starM3Z_eq_prod, map_mul, map_mul]
  change ((6820 : ℝ) ^ 3)⁻¹ • ((Int.castRingHom ℝ).mapMatrix (Matrix.of starM3Z)) =
    ((6820 : ℝ)⁻¹ • ((Int.castRingHom ℝ).mapMatrix (Matrix.of starT2Z))) *
      (((6820 : ℝ)⁻¹ • ((Int.castRingHom ℝ).mapMatrix (Matrix.of starT1Z))) *
        ((6820 : ℝ)⁻¹ • ((Int.castRingHom ℝ).mapMatrix (Matrix.of starT0Z))))
  rw [hmap, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul]
  congr 1; norm_num

private lemma starM3R_det_shift (c : ℤ) :
    ((6820 : ℝ) ^ 3) ^ 6 * (((c : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - starM3R).det) =
      ((Matrix.of (shiftStarM3Z c)).det : ℝ) := by
  have hmat : ((6820 : ℝ) ^ 3) • ((c : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - starM3R) =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of (shiftStarM3Z c)) := by
    ext i j
    by_cases h : i = j
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, h, ↓reduceIte,
        starM3R, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        eq_intCast, shiftStarM3Z, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, h, ↓reduceIte,
        starM3R, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        eq_intCast, shiftStarM3Z, Int.cast_sub, Int.cast_zero]
      ring
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det (Int.castRingHom ℝ)] at hdet
  exact hdet

private lemma starM3R_det_neg1_lt :
    (((-1 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - starM3R).det) < 0 := by
  have h := starM3R_det_shift (-1)
  have hZ : ((Matrix.of (shiftStarM3Z (-1))).det : ℝ) < 0 := by
    exact_mod_cast starM3Z_det_neg1_lt
  have hpos : (0 : ℝ) < ((6820 : ℝ) ^ 3) ^ 6 := by positivity
  simp only [Int.cast_neg, Int.cast_one] at h; nlinarith

private lemma starM3R_det_neg2_gt :
    0 < (((-2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - starM3R).det) := by
  have h := starM3R_det_shift (-2)
  have hZ : (0 : ℝ) < ((Matrix.of (shiftStarM3Z (-2))).det : ℝ) := by
    exact_mod_cast starM3Z_det_neg2_gt
  have hpos : (0 : ℝ) < ((6820 : ℝ) ^ 3) ^ 6 := by positivity
  simp only [Int.cast_neg, Int.cast_ofNat] at h; nlinarith

private lemma exists_eigenvector_lt_neg_one {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ)
    (h1 : ((-1 : ℝ) • (1 : Matrix m m ℝ) - A).det < 0)
    (h2 : 0 < ((-2 : ℝ) • (1 : Matrix m m ℝ) - A).det) :
    ∃ l : ℝ, l < -1 ∧ ∃ v : m → ℝ, v ≠ 0 ∧ A *ᵥ v = l • v := by
  let p : ℝ → ℝ := fun c ↦ (c • (1 : Matrix m m ℝ) - A).det
  have hp_cont : Continuous p :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have h0_mem : (0 : ℝ) ∈ p '' Set.Icc (-2 : ℝ) (-1 : ℝ) :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1) hp_cont.continuousOn
      ⟨le_of_lt h1, le_of_lt h2⟩
  rcases h0_mem with ⟨l, hl_mem, hl_zero⟩
  have hl_lt : l < -1 := lt_of_le_of_ne hl_mem.2 (fun heq ↦ by rw [heq] at hl_zero; linarith)
  rcases Matrix.exists_mulVec_eq_zero_iff.2 hl_zero with ⟨v, hv, hAv⟩
  refine ⟨l, hl_lt, v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hAv
  exact (sub_eq_zero.1 hAv).symm

/-! ### 3. Algebraic Vector Embeddings and Exact Boundary-Layer Matrix Representation -/

private def starWeightR : Fin 4 → ℝ | 0 => 1 / 31 | _ => 1 / 11

private def starIncAdjR : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 3 | 2, 4 | 3, 5 => 1
    | _, _ => 0

private def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c]
private lemma vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by
  apply PiLp.ext; intro j; fin_cases j; rfl
private lemma vec1_sub (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by
  apply PiLp.ext; intro j; fin_cases j; rfl
private lemma vec1_smul (c a : ℝ) : c • vec1 a = vec1 (c * a) := by
  apply PiLp.ext; intro j; fin_cases j; rfl

private def diagVec (c : ℝ) : DualVec 1 := WithLp.toLp 2 (vec1 c, vec1 c)
private lemma diagVec_add (a b : ℝ) : diagVec a + diagVec b = diagVec (a + b) := by
  apply WithLp.ofLp_injective
  simp only [WithLp.ofLp_add, diagVec, WithLp.ofLp_toLp, Prod.mk_add_mk, vec1_add]
private lemma diagVec_sub (a b : ℝ) : diagVec a - diagVec b = diagVec (a - b) := by
  apply WithLp.ofLp_injective
  simp only [WithLp.ofLp_sub, diagVec, WithLp.ofLp_toLp, Prod.mk_sub_mk, vec1_sub]
private lemma diagVec_smul (c a : ℝ) : c • diagVec a = diagVec (c * a) := by
  apply WithLp.ofLp_injective
  simp only [WithLp.ofLp_smul, diagVec, WithLp.ofLp_toLp, Prod.smul_mk, vec1_smul]
private lemma norm_sq_diagVec (c : ℝ) : ‖diagVec c‖ ^ 2 = 2 * c ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖vec1 c‖ ^ 2 + ‖vec1 c‖ ^ 2 = 2 * c ^ 2
  rw [norm_sq_fin1]; change c ^ 2 + c ^ 2 = 2 * c ^ 2; ring

private def diagDual (w : Fin 6 → ℝ) : DualSpace starGraph4 1 :=
  WithLp.toLp 2 fun e ↦ diagVec (w (starIdx e))
private lemma diagDual_apply (w : Fin 6 → ℝ) (e : Arc starGraph4) :
    diagDual w e = diagVec (w (starIdx e)) := by rfl

private def stateFromVec (x : Fin 4 → ℝ) : StateSpace 4 1 :=
  WithLp.toLp 2 fun i ↦ vec1 (x i)
private lemma stateFromVec_apply (x : Fin 4 → ℝ) (i : Fin 4) :
    stateFromVec x i = vec1 (x i) := by rfl

private lemma starGraph4_agentWeight (i : Fin 4) :
    agentWeight starGraph4 10 i = starWeightR i := by
  have hd : ∀ j : Fin 4, starGraph4.degree j = match j with | 0 => 3 | _ => 1 := by decide
  rw [agentWeight_def, hd i]
  fin_cases i <;> (simp only [starWeightR]; norm_num)

private lemma incAdjOp_diagDual (w : Fin 6 → ℝ) (i : Fin 4) :
    incAdjOp starGraph4 (diagDual w) i = diagVec ((starIncAdjR *ᵥ w) i) := by
  have hfilt : ∀ j : Fin 4, Finset.univ.filter (fun e : Arc starGraph4 ↦ e.1.1 = j) =
      match j with
      | 0 => {starArc 0, starArc 1, starArc 2}
      | 1 => {starArc 3}
      | 2 => {starArc 4}
      | 3 => {starArc 5} := fun j ↦ by fin_cases j <;> decide
  rw [incAdjOp_apply, hfilt i]
  fin_cases i
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [diagDual_apply, starIdx_starArc, diagVec_add]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, starIncAdjR, Matrix.of_apply,
      Fin.zero_eta]
    ring
  · rw [Finset.sum_singleton, diagDual_apply, starIdx_starArc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, starIncAdjR, Matrix.of_apply,
      Fin.mk_one]
    ring
  · rw [Finset.sum_singleton, diagDual_apply, starIdx_starArc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, starIncAdjR, Matrix.of_apply,
      Fin.reduceFinMk]
    ring
  · rw [Finset.sum_singleton, diagDual_apply, starIdx_starArc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, starIncAdjR, Matrix.of_apply,
      Fin.reduceFinMk]
    ring

private lemma incXAdjOp_diagDual (w : Fin 6 → ℝ) (i : Fin 4) :
    incXAdjOp starGraph4 (diagDual w) i = vec1 ((starIncAdjR *ᵥ w) i) := by
  rw [incXAdjOp_apply, incAdjOp_diagDual]; rfl

private lemma incGAdjOp_diagDual (w : Fin 6 → ℝ) (i : Fin 4) :
    incGAdjOp starGraph4 (diagDual w) i = vec1 ((starIncAdjR *ᵥ w) i) := by
  rw [incGAdjOp_apply, incAdjOp_diagDual]; rfl

private lemma starKR_mulVec_entry (w : Fin 6 → ℝ) (k : Fin 6) :
    w k + w (starIdx (arcSwap (starArc k))) -
      (2 * 10 : ℝ) * (starWeightR (starArc k).1.2 * (starIncAdjR *ᵥ w) (starArc k).1.2) =
      (starKR *ᵥ w) k := by
  have hsw : ∀ m : Fin 6, starIdx (arcSwap (starArc m)) =
      match m with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 := fun m ↦ by
    fin_cases m <;> simp [starIdx, arcSwap_fst, starArc]
  rw [hsw k]
  fin_cases k <;>
    (simp only [starArc, starWeightR, starKR, starKZ, starIncAdjR, Matrix.mulVec, dotProduct,
       Fin.sum_univ_six, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
     norm_num; ring)

private lemma admmOp_diagDual (w : Fin 6 → ℝ) :
    admmOp starGraph4 10 (diagDual w) = diagDual (starKR *ᵥ w) := by
  apply PiLp.ext; intro e
  rw [← starArc_starIdx e]; generalize starIdx e = k
  rw [admmOp_apply, diagDual_apply, diagDual_apply, diagDual_apply, starIdx_starArc,
    starGraph4_agentWeight, incAdjOp_diagDual, diagVec_add, diagVec_smul, diagVec_smul,
    diagVec_sub, starKR_mulVec_entry]

private lemma starStepR_mulVec (a b : Fin 6) (w : Fin 6 → ℝ) (k : Fin 6) :
    (starStepR a b *ᵥ w) k =
      w k - if k = a ∨ k = b then (19 / 20 : ℝ) * (starKR *ᵥ w) k else 0 := by
  simp only [Matrix.mulVec, dotProduct, starStepR, starKR, starStepZ, Matrix.smul_apply,
    Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h : k = a ∨ k = b
  · simp only [h, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, mul_sub, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · simp only [apply_ite (Int.cast (R := ℝ)), Int.cast_ofNat, Int.cast_zero,
        mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · simp only [h, ↓reduceIte, sub_zero, apply_ite (Int.cast (R := ℝ)), Int.cast_ofNat,
      Int.cast_zero, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    ring

private lemma bl_step_diagDual_of_pair (a b : Fin 6) (psi : Arc starGraph4 → Bool)
    (hpsi : ∀ k : Fin 6, psi (starArc k) = decide (k = a ∨ k = b)) (w : Fin 6 → ℝ) :
    diagDual w - (19 / 20 : ℝ) • linkActOp starGraph4 psi (admmOp starGraph4 10 (diagDual w)) =
      diagDual (starStepR a b *ᵥ w) := by
  rw [admmOp_diagDual]
  apply PiLp.ext; intro e
  rw [← starArc_starIdx e]; generalize starIdx e = k
  rw [PiLp.sub_apply, PiLp.smul_apply, linkActOp_apply, diagDual_apply, diagDual_apply,
    diagDual_apply, starIdx_starArc, hpsi k, diagVec_smul, diagVec_smul, diagVec_sub,
    starStepR_mulVec]
  congr 1
  by_cases h : k = a ∨ k = b
  · simp only [h, decide_true, boolInd_true, ↓reduceIte, one_mul]
  · simp only [h, decide_false, boolInd_false, ↓reduceIte, zero_mul, mul_zero]

private lemma bl_step_diagDual (t : ℕ) (w : Fin 6 → ℝ) :
    let psi : Arc starGraph4 → Bool := fun e ↦ lamStar t e.1.1 && betaStar t e
    diagDual w - (19 / 20 : ℝ) • linkActOp starGraph4 psi (admmOp starGraph4 10 (diagDual w)) =
      diagDual ((match t % 3 with | 0 => starT0R | 1 => starT1R | _ => starT2R) *ᵥ w) := by
  intro psi
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · rw [hm]
    exact bl_step_diagDual_of_pair 1 5 psi
      (fun k ↦ by simpa [psi, lamStar_apply, hm] using betaStar_starArc t k) w
  · rw [hm]
    exact bl_step_diagDual_of_pair 3 2 psi
      (fun k ↦ by simpa [psi, lamStar_apply, hm] using betaStar_starArc t k) w
  · rw [hm]
    exact bl_step_diagDual_of_pair 0 4 psi
      (fun k ↦ by simpa [psi, lamStar_apply, hm] using betaStar_starArc t k) w

/-! ### 4. Disproof of Literal Lemma 5 on `S_4` -/

/-- Counterexample 3a (`README.md#formalization-notes`): disproof of literal Lemma 5 for arbitrary
`α ∈ (0, 1)`.
On `S_4` with `(lamStar, betaStar)`, `ρ = 10`, and `α = 19 / 20 ∈ (0, 1)`, the projected
boundary-layer dynamics `eq:bl_ralgo` on `admmOrthSub starGraph4 1 10` has an exponentially
diverging trajectory (hence is neither globally exponentially stable nor even bounded). -/
theorem counterexample_lemma5_star4 :
    let psi : ℕ → Arc starGraph4 → Bool := fun t e ↦ lamStar t e.1.1 && betaStar t e
    let F_bl : admmOrthSub starGraph4 1 10 → ℕ → admmOrthSub starGraph4 1 10 :=
      fun w t ↦ w - (19 / 20 : ℝ) • projM starGraph4 10
        (linkActOp starGraph4 (psi t) (admmOp starGraph4 10 (basisM starGraph4 10 w)))
    starGraph4.Connected ∧ HasNetworkImperfections starGraph4 lamStar betaStar ∧
      HasUniformLinkAverages starGraph4 lamStar betaStar ∧ admmKerSub starGraph4 1 10 = ⊥ ∧
      (∃ w₀ : admmOrthSub starGraph4 1 10, ∀ B : ℝ, ∃ k : ℕ, B < ‖tvFlow F_bl 0 w₀ k‖) ∧
      ¬ (∃ κ₁ > 0, ∃ κ₂ > 0, ∀ t₀ w₀ k,
          ‖tvFlow F_bl t₀ w₀ k‖ ≤ κ₁ * ‖w₀‖ * Real.exp (-κ₂ * (k : ℝ))) := by
  intro psi F_bl
  have hker := starGraph4_admmKerSub_eq_bot
  have hproj_id : ∀ z : DualSpace starGraph4 1,
      basisM starGraph4 10 (projM starGraph4 10 z) = z := fun z ↦ by
    have hdecomp := basisB_projB_add_basisM_projM starGraph4 10 z
    have hB0 : basisB starGraph4 10 (projB starGraph4 10 z) = 0 := by
      rw [basisB_apply]
      exact (Submodule.eq_bot_iff _).1 hker (projB starGraph4 10 z).1 (projB starGraph4 10 z).2
    rwa [hB0, zero_add] at hdecomp
  rcases exists_eigenvector_lt_neg_one starM3R starM3R_det_neg1_lt starM3R_det_neg2_gt with
    ⟨l, hl, v, hv, hMv⟩
  let w₀ : admmOrthSub starGraph4 1 10 := projM starGraph4 10 (diagDual v)
  have h3step : ∀ k : ℕ,
      basisM starGraph4 10 (tvFlow F_bl 0 w₀ (3 * k)) = diagDual ((l ^ k) • v) := fun k ↦ by
    induction k with
    | zero => simp only [Nat.mul_zero, tvFlow_zero, pow_zero, one_smul, w₀, hproj_id]
    | succ k ih =>
      have hsb : ∀ (u : admmOrthSub starGraph4 1 10) (t : ℕ),
          basisM starGraph4 10 (F_bl u t) = basisM starGraph4 10 u -
            (19 / 20 : ℝ) • linkActOp starGraph4 (psi t)
              (admmOp starGraph4 10 (basisM starGraph4 10 u)) := fun u t ↦ by
        simp only [F_bl, map_sub, map_smul, hproj_id]
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, tvFlow_succ, tvFlow_succ, tvFlow_succ,
        hsb, hsb, hsb, ih]
      have hm0 : (0 + 3 * k) % 3 = 0 := by omega
      have hm1 : (0 + (3 * k + 1)) % 3 = 1 := by omega
      have hm2 : (0 + (3 * k + 1 + 1)) % 3 = 2 := by omega
      rw [bl_step_diagDual, hm0, bl_step_diagDual, hm1, bl_step_diagDual, hm2]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      change diagDual ((starT2R * (starT1R * starT0R)) *ᵥ (l ^ k • v)) = _
      rw [← starM3R_eq_mul, Matrix.mulVec_smul, hMv, smul_smul, ← pow_succ]
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 6, v idx ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hunb : ∀ B : ℝ, ∃ k : ℕ, B < ‖tvFlow F_bl 0 w₀ k‖ := fun B ↦ by
    have hpos : 0 < |v idx| := abs_pos.2 hidx
    have hl_gt : 1 < |l| := by rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((max B 0) / (|v idx| * (|l| - 1)))
    refine ⟨3 * k, ?_⟩
    rw [← (basisM starGraph4 10).norm_map, h3step k]
    have hge : |l| ^ k * |v idx| ≤ ‖diagDual ((l ^ k) • v)‖ := by
      have hsq : (|l| ^ k * |v idx|) ^ 2 ≤ ‖diagDual ((l ^ k) • v)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have h1 := Finset.single_le_sum
          (f := fun e : Arc starGraph4 ↦ ‖diagDual ((l ^ k) • v) e‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (starArc idx))
        have h2 : ‖diagDual ((l ^ k) • v) (starArc idx)‖ ^ 2 = 2 * (|l| ^ k * |v idx|) ^ 2 := by
          rw [diagDual_apply, starIdx_starArc, norm_sq_diagVec, Pi.smul_apply, smul_eq_mul,
            mul_pow, mul_pow, ← abs_pow, sq_abs, sq_abs]
        linarith [sq_nonneg (|l| ^ k * |v idx|)]
      nlinarith [norm_nonneg (diagDual ((l ^ k) • v)), pow_nonneg (abs_nonneg l) k]
    have hbern : 1 + (k : ℝ) * (|l| - 1) ≤ |l| ^ k := by
      simpa using one_add_mul_le_pow_real (x := |l| - 1) (by linarith) k
    have hgt : max B 0 < (k : ℝ) * (|v idx| * (|l| - 1)) :=
      (div_lt_iff₀ (mul_pos hpos (by linarith))).1 hk
    nlinarith [le_max_left B 0]
  refine ⟨starGraph4_connected, starGraph4_hasNetworkImperfections,
    starGraph4_hasUniformLinkAverages, hker, ⟨w₀, hunb⟩, ?_⟩
  rintro ⟨κ₁, hκ₁, κ₂, hκ₂, hges⟩
  rcases hunb (κ₁ * ‖w₀‖) with ⟨k, hk⟩
  have h1 := hges 0 w₀ k
  have hexp : Real.exp (-κ₂ * (k : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [mul_nonneg (le_of_lt hκ₁) (norm_nonneg w₀)]

/-! ### 5. 10×10 Block Matrix `R₃(γ)` and Disproof of Literal Theorem 3 -/

private def starAR (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - γ + (γ / 2) * starWeightR i else 0

private def starBR (γ : ℝ) : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ (γ / 2) * starWeightR i * starIncAdjR i j

private def starCR (a b : Fin 6) : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun k i ↦
    if (k = a ∨ k = b) ∧ (starArc k).1.2 = i then 19 * starWeightR i else 0

private def starStep10 (γ : ℝ) (a b : Fin 6) (T : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ :=
  Matrix.fromBlocks (starAR γ) (starBR γ) (starCR a b) T

private def starR3 (γ : ℝ) : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ :=
  starStep10 γ 0 4 starT2R * (starStep10 γ 3 2 starT1R * starStep10 γ 1 5 starT0R)

private lemma starR3_zero_det_shift (c : ℝ) :
    (c • (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) - starR3 0).det =
      (c - 1) ^ 4 * (c • (1 : Matrix (Fin 6) (Fin 6) ℝ) - starM3R).det := by
  have hA0 : starAR 0 = 1 := by
    ext i j; by_cases h : i = j <;> simp [starAR, Matrix.one_apply, h]
  have hB0 : starBR 0 = 0 := by ext i j; simp [starBR]
  have hR0 : starR3 0 = Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0
      (starCR 0 4 + starT2R * (starCR 3 2 + starT1R * starCR 1 5)) starM3R := by
    simp only [starR3, starStep10, hA0, hB0, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, starM3R_eq_mul]
  have hblk : c • (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) - starR3 0 =
      Matrix.fromBlocks ((c - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) 0
        (-(starCR 0 4 + starT2R * (starCR 3 2 + starT1R * starCR 1 5)))
        (c • (1 : Matrix (Fin 6) (Fin 6) ℝ) - starM3R) := by
    rw [hR0, ← Matrix.fromBlocks_one]
    ext (i | i) (j | j)
    · by_cases h : i = j <;> simp [h]
    · simp
    · simp
    · by_cases h : i = j <;> simp [h]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one]

private lemma continuous_starR3 : Continuous starR3 := by
  have hstep : ∀ a b T, Continuous fun γ ↦ starStep10 γ a b T := fun a b T ↦ by
    refine continuous_matrix fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · simp only [starStep10, Matrix.fromBlocks_apply₁₁, starAR, Matrix.of_apply]
      split_ifs <;> fun_prop
    · simp only [starStep10, Matrix.fromBlocks_apply₁₂, starBR, Matrix.of_apply]; fun_prop
    · exact continuous_const
    · exact continuous_const
  exact (hstep 0 4 starT2R).mul ((hstep 3 2 starT1R).mul (hstep 1 5 starT0R))

private lemma starAR_mulVec (γ : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    (starAR γ *ᵥ x) i = (1 - γ + (γ / 2) * starWeightR i) * x i := by
  simp only [Matrix.mulVec, dotProduct, starAR, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma starBR_mulVec (γ : ℝ) (w : Fin 6 → ℝ) (i : Fin 4) :
    (starBR γ *ᵥ w) i = (γ / 2) * starWeightR i * (starIncAdjR *ᵥ w) i := by
  simp only [Matrix.mulVec, dotProduct, starBR, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]

private lemma starCR_mulVec (a b : Fin 6) (x : Fin 4 → ℝ) (k : Fin 6) :
    (starCR a b *ᵥ x) k =
      if k = a ∨ k = b then 19 * starWeightR (starArc k).1.2 * x (starArc k).1.2 else 0 := by
  simp only [Matrix.mulVec, dotProduct, starCR, Matrix.of_apply]
  by_cases h : k = a ∨ k = b
  · simp only [h, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [h, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

private lemma ratg_step_from_pair (γ : ℝ) (a b : Fin 6) (beta : Arc starGraph4 → Bool)
    (hbeta : ∀ k : Fin 6, beta (starArc k) = decide (k = a ∨ k = b))
    (v : Fin 4 ⊕ Fin 6 → ℝ) :
    let g : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let S : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ := starStep10 γ a b (starStepR a b)
    ratgLocalStep starGraph4 g γ (1 / 2) (19 / 20) 10 (lamStar 0) beta
      (stateFromVec (v ∘ Sum.inl), diagDual (v ∘ Sum.inr)) =
      (stateFromVec ((S *ᵥ v) ∘ Sum.inl), diagDual ((S *ᵥ v) ∘ Sum.inr)) := by
  intro g S
  rw [ratgLocalStep_eq_ratgAggStep]
  refine Prod.ext ?_ ?_
  · rw [ratgAggStep_fst]
    apply PiLp.ext; intro i
    rw [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      agentActOp_apply, agentActOp_apply, lamStar_apply, boolInd_true, one_smul, one_smul,
      PiLp.sub_apply, scaleOp_apply, scaleOp_apply, PiLp.add_apply, PiLp.add_apply,
      stackGrad_apply, stateFromVec_apply, stateFromVec_apply, incXAdjOp_diagDual,
      incGAdjOp_diagDual, starGraph4_agentWeight]
    dsimp only [g]
    rw [vec1_add, vec1_smul, vec1_sub, vec1_smul, vec1_add, vec1_smul, vec1_sub]
    congr 1
    simp only [S, starStep10, Function.comp_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    change _ = (starAR γ *ᵥ (v ∘ Sum.inl)) i + (starBR γ *ᵥ (v ∘ Sum.inr)) i
    rw [starAR_mulVec, starBR_mulVec]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]; ring
  · rw [ratgAggStep_snd, admmOp_diagDual]
    apply PiLp.ext; intro e
    rw [← starArc_starIdx e]; generalize starIdx e = k
    rw [PiLp.sub_apply, PiLp.smul_apply, linkActOp_apply, PiLp.sub_apply, PiLp.smul_apply,
      swapOp_apply, incOp_apply, dualScaleOp_apply, stackPair_apply, arcSwap_fst,
      lamStar_apply, Bool.true_and, hbeta k, diagDual_apply, diagDual_apply, diagDual_apply,
      starIdx_starArc, stateFromVec_apply, starGraph4_agentWeight]
    dsimp only [g]
    change diagVec _ - (19 / 20 : ℝ) • boolInd (decide (k = a ∨ k = b)) •
        (diagVec _ - (2 * 10 : ℝ) • starWeightR (starArc k).1.2 •
          diagVec ((v ∘ Sum.inl) (starArc k).1.2)) = _
    rw [diagVec_smul, diagVec_smul, diagVec_sub, diagVec_smul, diagVec_smul, diagVec_sub]
    congr 1
    simp only [S, starStep10, Function.comp_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    change _ = (starCR a b *ᵥ (v ∘ Sum.inl)) k + (starStepR a b *ᵥ (v ∘ Sum.inr)) k
    rw [starCR_mulVec, starStepR_mulVec]
    by_cases h : k = a ∨ k = b
    · simp only [h, decide_true, boolInd_true, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct,
        Function.comp_apply]
      ring
    · simp only [h, decide_false, boolInd_false, ↓reduceIte, zero_mul, mul_zero, sub_zero,
        zero_add, Function.comp_apply]

private lemma ratg_step_from_matrix (γ : ℝ) (t : ℕ) (v : Fin 4 ⊕ Fin 6 → ℝ) :
    let g : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    let S : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ :=
      match t % 3 with
      | 0 => starStep10 γ 1 5 starT0R
      | 1 => starStep10 γ 3 2 starT1R
      | _ => starStep10 γ 0 4 starT2R
    ratgLocalStep starGraph4 g γ (1 / 2) (19 / 20) 10 (lamStar t) (betaStar t)
      (stateFromVec (v ∘ Sum.inl), diagDual (v ∘ Sum.inr)) =
      (stateFromVec ((S *ᵥ v) ∘ Sum.inl), diagDual ((S *ᵥ v) ∘ Sum.inr)) := by
  intro g S
  have hlam : lamStar t = lamStar 0 := rfl
  rw [hlam]
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · simp only [S, hm, starT0R]
    exact ratg_step_from_pair γ 1 5 (betaStar t)
      (fun k ↦ by simpa [hm] using betaStar_starArc t k) v
  · simp only [S, hm, starT1R]
    exact ratg_step_from_pair γ 3 2 (betaStar t)
      (fun k ↦ by simpa [hm] using betaStar_starArc t k) v
  · simp only [S, hm, starT2R]
    exact ratg_step_from_pair γ 0 4 (betaStar t)
      (fun k ↦ by simpa [hm] using betaStar_starArc t k) v

/-- Counterexample 3b (`README.md#formalization-notes`): disproof of literal Theorem 3 for arbitrary
`α ∈ (0, 1)`.
On `S_4` with `f_i(x) = (1/2) ‖x‖²`, `g_i(x) = x`, `(lamStar, betaStar)`, `ρ = 10`,
`α = 19 / 20 ∈ (0, 1)`, and `δ = 1 / 2 ∈ (0, 4 * μ / (N * L²))`, there exists `γ₀ > 0` such
that for EVERY `γ ∈ (0, γ₀)`, the R-ATG algorithm has an exponentially diverging primal
trajectory. -/
theorem counterexample_theorem3_star4 :
    let f : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let g : Fin 4 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    starGraph4.Connected ∧ IsProblemSetup f g 4 1 ∧ IsMinOn (aggObj f) Set.univ 0 ∧
      HasNetworkImperfections starGraph4 lamStar betaStar ∧
      HasUniformLinkAverages starGraph4 lamStar betaStar ∧
      (∃ γ₀ > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀, ∃ x₀ z₀, ∀ B : ℝ, ∃ t i,
        B < ‖(ratgTraj starGraph4 g γ (1 / 2) (19 / 20) 10 lamStar betaStar x₀ z₀ t).1 i - 0‖) ∧
      ¬ (∃ γbar > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar, ∃ c₁ > 0, ∃ c₂ > 0, ∀ x₀ z₀ t i,
          ‖(ratgTraj starGraph4 g γ (1 / 2) (19 / 20) 10 lamStar betaStar x₀ z₀ t).1 i - 0‖ ≤
            c₁ * Real.exp (-c₂ * (t : ℝ))) := by
  intro f g
  have hprob := isProblemSetup_half_sq (N := 4) (by omega)
  have hd1_0 :
      ((-1 : ℝ) • (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) - starR3 0).det < 0 := by
    rw [starR3_zero_det_shift]; exact mul_neg_of_pos_of_neg (by norm_num) starM3R_det_neg1_lt
  have hd2_0 :
      0 < ((-2 : ℝ) • (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) - starR3 0).det := by
    rw [starR3_zero_det_shift]; exact mul_pos (by norm_num) starM3R_det_neg2_gt
  have hev1 : ∀ᶠ γ in nhds (0 : ℝ),
      ((-1 : ℝ) • (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) - starR3 γ).det < 0 :=
    ((continuous_const.sub continuous_starR3).matrix_det).continuousAt.eventually
      (isOpen_Iio.mem_nhds hd1_0)
  have hev2 : ∀ᶠ γ in nhds (0 : ℝ),
      0 < ((-2 : ℝ) • (1 : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ) - starR3 γ).det :=
    ((continuous_const.sub continuous_starR3).matrix_det).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hd2_0)
  rcases Metric.eventually_nhds_iff.1 (hev1.and hev2) with ⟨γ₀, hγ₀, hball⟩
  have hdiv : ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀, ∃ x₀ z₀, ∀ B : ℝ, ∃ t i,
      B < ‖(ratgTraj starGraph4 g γ (1 / 2) (19 / 20) 10 lamStar betaStar x₀ z₀ t).1 i - 0‖ := by
    intro γ hγ
    rcases hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hγ.1]; exact hγ.2) with ⟨hd1, hd2⟩
    rcases exists_eigenvector_lt_neg_one (starR3 γ) hd1 hd2 with ⟨l, hl, v, hv, hRv⟩
    let x₀ := stateFromVec (v ∘ Sum.inl); let z₀ := diagDual (v ∘ Sum.inr)
    let v1 := starStep10 γ 1 5 starT0R *ᵥ v; let v2 := starStep10 γ 3 2 starT1R *ᵥ v1
    have h3k : ∀ k : ℕ,
        ratgTraj starGraph4 g γ (1 / 2) (19 / 20) 10 lamStar betaStar x₀ z₀ (3 * k) =
          (stateFromVec (((l ^ k) • v) ∘ Sum.inl), diagDual (((l ^ k) • v) ∘ Sum.inr)) :=
      fun k ↦ by
        induction k with
        | zero => simp [x₀, z₀]
        | succ k ih =>
          rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, ratgTraj_succ, ratgTraj_succ,
            ratgTraj_succ, ih]
          have hm0 : (3 * k) % 3 = 0 := by omega
          have hm1 : (3 * k + 1) % 3 = 1 := by omega
          have hm2 : (3 * k + 1 + 1) % 3 = 2 := by omega
          rw [ratg_step_from_matrix, hm0, ratg_step_from_matrix, hm1, ratg_step_from_matrix, hm2]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          change (stateFromVec ((starR3 γ *ᵥ (l ^ k • v)) ∘ Sum.inl),
            diagDual ((starR3 γ *ᵥ (l ^ k • v)) ∘ Sum.inr)) = _
          rw [Matrix.mulVec_smul, hRv, smul_smul, ← pow_succ]
    have hobs : ∃ r : Fin 3, ∃ i : Fin 4,
        (match r with | 0 => v | 1 => v1 | 2 => v2) (Sum.inl i) ≠ 0 := by
      by_contra hall; push Not at hall
      have hx0 : ∀ i : Fin 4, v (Sum.inl i) = 0 := hall 0
      have hx1 : ∀ i : Fin 4, v1 (Sum.inl i) = 0 := hall 1
      have hx2 : ∀ i : Fin 4, v2 (Sum.inl i) = 0 := hall 2
      have hinc_of : ∀ (u : Fin 4 ⊕ Fin 6 → ℝ) (a b : Fin 6) (T : Matrix (Fin 6) (Fin 6) ℝ),
          (∀ i, u (Sum.inl i) = 0) → (∀ i, (starStep10 γ a b T *ᵥ u) (Sum.inl i) = 0) →
          u (Sum.inr 3) = 0 ∧ u (Sum.inr 4) = 0 ∧ u (Sum.inr 5) = 0 ∧
            u (Sum.inr 0) + u (Sum.inr 1) + u (Sum.inr 2) = 0 := fun u a b T hu0 hu1 ↦ by
        have hrow : ∀ i : Fin 4,
            (γ / 2) * starWeightR i * (∑ j : Fin 6, starIncAdjR i j * u (Sum.inr j)) = 0 :=
          fun i ↦ by
            have hi := hu1 i
            simp only [starStep10, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, hu0, mul_zero,
              Finset.sum_const_zero, zero_add, starBR, Matrix.of_apply, mul_assoc,
              ← Finset.mul_sum] at hi
            rw [← mul_assoc] at hi; exact hi
        have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
        simp only [starWeightR, Fin.sum_univ_six, starIncAdjR, Matrix.of_apply] at h0 h1 h2 h3
        exact ⟨by nlinarith [hγ.1], by nlinarith [hγ.1], by nlinarith [hγ.1],
          by nlinarith [hγ.1]⟩
      have hw0 := hinc_of v 1 5 starT0R hx0 hx1
      have hw1 := hinc_of v1 3 2 starT1R hx1 hx2
      have hv1_inr : ∀ k : Fin 6, v1 (Sum.inr k) = (starT0R *ᵥ (v ∘ Sum.inr)) k := fun k ↦ by
        simp only [v1, starStep10, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hx0, mul_zero,
          Finset.sum_const_zero, zero_add, Function.comp_apply]
      have hv1_0 : v1 (Sum.inr 0) = v (Sum.inr 0) := by
        rw [hv1_inr, starT0R, starStepR_mulVec]
        simp only [Fin.reduceEq, or_self, ↓reduceIte, sub_zero, Function.comp_apply]
      have hv1_1 : v1 (Sum.inr 1) = (1 / 20 : ℝ) * v (Sum.inr 1) := by
        rw [hv1_inr, starT0R, starStepR_mulVec]
        simp only [true_or, ↓reduceIte, starKR, starKZ, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
          Function.comp_apply, hw0.2.1]
        norm_num; ring
      have hv1_2 : v1 (Sum.inr 2) = v (Sum.inr 2) := by
        rw [hv1_inr, starT0R, starStepR_mulVec]
        simp only [Fin.reduceEq, or_self, ↓reduceIte, sub_zero, Function.comp_apply]
      have hv1_5 : v1 (Sum.inr 5) = -(19 / 20 : ℝ) * v (Sum.inr 2) := by
        rw [hv1_inr, starT0R, starStepR_mulVec]
        simp only [or_true, ↓reduceIte, starKR, starKZ, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
          Function.comp_apply, hw0.2.2.1]
        norm_num; linarith [hw0.2.2.2]
      have hz2 : v (Sum.inr 2) = 0 := by linarith [hw1.2.2.1, hv1_5]
      have hz1 : v (Sum.inr 1) = 0 := by
        linarith [hw0.2.2.2, hw1.2.2.2, hv1_0, hv1_1, hv1_2, hz2]
      have hz0 : v (Sum.inr 0) = 0 := by linarith [hw0.2.2.2, hz1, hz2]
      apply hv; ext (i | j)
      · exact hx0 i
      · fin_cases j <;> simp [hz0, hz1, hz2, hw0.1, hw0.2.1, hw0.2.2.1]
    refine ⟨x₀, z₀, fun B ↦ ?_⟩
    rcases hobs with ⟨r, i, hri⟩
    set c : ℝ := (match r with | 0 => v | 1 => v1 | 2 => v2) (Sum.inl i)
    have hc_pos : 0 < |c| := abs_pos.2 hri
    have hl_gt : 1 < |l| := by rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((max B 0) / (|c| * (|l| - 1)))
    refine ⟨3 * k + r.1, i, ?_⟩
    have hval : (ratgTraj starGraph4 g γ (1 / 2) (19 / 20) 10 lamStar betaStar x₀ z₀
        (3 * k + r.1)).1 i = vec1 (l ^ k * c) := by
      fin_cases r
      · simp only [Nat.add_zero, h3k k, stateFromVec_apply, Function.comp_apply,
          Pi.smul_apply, smul_eq_mul, c]
      · rw [ratgTraj_succ, h3k k, ratg_step_from_matrix]
        have hm0 : (3 * k) % 3 = 0 := by omega
        simp only [hm0, Matrix.mulVec_smul, stateFromVec_apply, Function.comp_apply,
          Pi.smul_apply, smul_eq_mul, v1, c]
      · rw [show 3 * k + 2 = 3 * k + 1 + 1 by omega, ratgTraj_succ, ratgTraj_succ, h3k k,
          ratg_step_from_matrix]
        have hm0 : (3 * k) % 3 = 0 := by omega
        have hm1 : (3 * k + 1) % 3 = 1 := by omega
        simp only [hm0]; rw [ratg_step_from_matrix]
        simp only [hm1, Matrix.mulVec_smul, stateFromVec_apply, Function.comp_apply,
          Pi.smul_apply, smul_eq_mul, v2, v1, c]
    rw [hval, sub_zero, norm_fin1]
    simp only [vec1, WithLp.ofLp_toLp, Matrix.cons_val_zero, abs_mul, abs_pow]
    have hbern : 1 + (k : ℝ) * (|l| - 1) ≤ |l| ^ k := by
      simpa using one_add_mul_le_pow_real (x := |l| - 1) (by linarith) k
    have hgt : max B 0 < (k : ℝ) * (|c| * (|l| - 1)) :=
      (div_lt_iff₀ (mul_pos hc_pos (by linarith))).1 hk
    nlinarith [le_max_left B 0]
  refine ⟨starGraph4_connected, by simpa only [Nat.cast_ofNat] using hprob.1, hprob.2,
    starGraph4_hasNetworkImperfections, starGraph4_hasUniformLinkAverages, ⟨γ₀, hγ₀, hdiv⟩, ?_⟩
  rintro ⟨γbar, hγbar, hall⟩
  set γ : ℝ := min (γ₀ / 2) (γbar / 2)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
  rcases hall γ ⟨hγ_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hγbar)⟩ with
    ⟨c₁, hc₁, c₂, hc₂, hbound⟩
  rcases hdiv γ ⟨hγ_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hγ₀)⟩ with ⟨x₀, z₀, hunb⟩
  rcases hunb c₁ with ⟨t, i, ht⟩
  have h1 := hbound x₀ z₀ t i
  have hexp : Real.exp (-c₂ * (t : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) t]
  nlinarith

end

end

end Papers.arxiv_2309_14142
