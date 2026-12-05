module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyhaneh Aghaei Saem, Ali Hamed Moosavian,
   "Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions",
   arXiv:2301.11420, https://arxiv.org/abs/2301.11420. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11420.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lieb-Robinson Lightcone Bound and Repaired Stirling Estimate (Section 3)

This module formalizes Section 3 of Reyhaneh Aghaei Saem and Ali Hamed Moosavian,
*Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions*
(`arXiv:2301.11420`, `main.tex:146-173`).

## Main definitions

* `Papers.arxiv_2301_11420.epsilonLR`: the repaired Stirling-form single-region Lieb-Robinson
  error bound `√(2 / (π L)) * |A| * ‖O_A‖ * (4 e g (Δ - 1) T / (ℏ L)) ^ L`.
* `Papers.arxiv_2301_11420.epsilonLRLiteral`: the literal formula printed in eq. (10)
  (`main.tex:167`) after correcting the typo `δ → Δ` and setting `ℏ = 1` (which omits the
  Stirling factor `e` inside the logarithm).

## Main results

* `Papers.arxiv_2301_11420.lieb_robinson_poisson_bound`: exact Poisson-tail Lieb-Robinson
  bound proved from first principles under standard Lean axioms.
* `Papers.arxiv_2301_11420.lieb_robinson_bound`: unconditional repaired Stirling-form
  Lieb-Robinson bound valid for all `L ≥ 1`, `Δ ≥ 2`, `T ≥ 0`, `g ≥ 0`, `ℏ > 0`, and nonempty `A`.
* `Papers.arxiv_2301_11420.lieb_robinson_bound_exp`: exponential form matching eq. (10)
  (`main.tex:167`) with the repaired Stirling factor `4 e g (Δ - 1) / ℏ`.
* `Papers.arxiv_2301_11420.global_to_local_product_error`: telescoping `n * ε^{(LR)}(L, T)`
  error bound for tensor-product observables (`main.tex:104`).
-/

public section

open Set Finset intervalIntegral Filter
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2301_11420

/-- The repaired Stirling-form Lieb-Robinson bound for a region `A` of size `cardA` and
observable norm `normO`:
`√(2 / (π * L)) * cardA * normO * (4 * exp 1 * g * (Δ - 1) * T / (ℏ * L)) ^ L`. -/
noncomputable def epsilonLR (ℏ g T : ℝ) (Δ L cardA : ℕ) (normO : ℝ) : ℝ :=
  Real.sqrt (2 / (Real.pi * (L : ℝ))) * (cardA : ℝ) * normO *
    (4 * Real.exp 1 * g * ((Δ : ℝ) - 1) * T / (ℏ * (L : ℝ))) ^ L

/-- The literal formula printed in eq. (10) (`main.tex:167`) after fixing the typo `δ → Δ` and
taking `ℏ = 1` (without the Stirling factor `e`):
`√(2 / π) * cardA * normO * exp(-L (log L - log T - log(4 g (Δ - 1))) - (1/2) log L)`. -/
noncomputable def epsilonLRLiteral (g T : ℝ) (Δ L cardA : ℕ) (normO : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (cardA : ℝ) * normO *
    Real.exp (-(L : ℝ) * (Real.log (L : ℝ) - Real.log T - Real.log (4 * g * ((Δ : ℝ) - 1))) -
      (1 / 2 : ℝ) * Real.log (L : ℝ))

/-- Nonnegativity of `epsilonLR`. -/
theorem epsilonLR_nonneg {ℏ g T normO : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hO : 0 ≤ normO) {Δ L cardA : ℕ} (hΔ : 1 ≤ Δ) :
    0 ≤ epsilonLR ℏ g T Δ L cardA normO := by
  unfold epsilonLR
  have hΔ1 : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  positivity

/-- Formula for `epsilonLR` at unit region size and unit observable norm. -/
theorem epsilonLR_one_one (ℏ g T : ℝ) (Δ L : ℕ) :
    epsilonLR ℏ g T Δ L 1 1 =
      Real.sqrt (2 / (Real.pi * (L : ℝ))) *
        (4 * Real.exp 1 * g * ((Δ : ℝ) - 1) * T / (ℏ * (L : ℝ))) ^ L := by
  simp [epsilonLR]

private theorem exp_lr_formula {C T : ℝ} {L : ℕ} (hC : 0 < C) (hT : 0 < T) (hL : 1 ≤ L) :
    Real.sqrt (2 / Real.pi) *
        Real.exp (-(L : ℝ) * (Real.log (L : ℝ) - Real.log T - Real.log C) -
          (1 / 2 : ℝ) * Real.log (L : ℝ)) =
      Real.sqrt (2 / (Real.pi * (L : ℝ))) * (C * T / (L : ℝ)) ^ L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hbase_pos : 0 < C * T / (L : ℝ) := by positivity
  have hlog : -(Real.log (L : ℝ) - Real.log T - Real.log C) = Real.log (C * T / (L : ℝ)) := by
    rw [Real.log_div (by positivity) (ne_of_gt hLpos), Real.log_mul (ne_of_gt hC) (ne_of_gt hT)]
    ring
  have hfirst : Real.exp (-(L : ℝ) * (Real.log (L : ℝ) - Real.log T - Real.log C)) =
      (C * T / (L : ℝ)) ^ L := by
    have hmul : -(L : ℝ) * (Real.log (L : ℝ) - Real.log T - Real.log C) =
        (L : ℝ) * Real.log (C * T / (L : ℝ)) := by rw [← hlog]; ring
    rw [hmul, mul_comm, Real.exp_mul, Real.exp_log hbase_pos, Real.rpow_natCast]
  have hsecond : Real.exp ((1 / 2 : ℝ) * Real.log (L : ℝ)) = Real.sqrt (L : ℝ) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hLpos, Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (2 / (Real.pi * (L : ℝ))) =
      Real.sqrt (2 / Real.pi) * (Real.sqrt (L : ℝ))⁻¹ := by
    rw [div_mul_eq_div_div, Real.sqrt_div (by positivity), div_eq_mul_inv]
  rw [Real.exp_sub, hfirst, hsecond, hsqrt, div_eq_mul_inv]
  ring

/-- Equivalence between `epsilonLR` and the exponential form of eq. (10) (`main.tex:167`)
with the repaired Stirling factor `4 e g (Δ - 1) / ℏ`. -/
theorem epsilonLR_eq_exp {ℏ g T normO : ℝ} (hℏ : 0 < ℏ) (hg : 0 < g) (hT : 0 < T)
    {Δ L cardA : ℕ} (hΔ : 2 ≤ Δ) (hL : 1 ≤ L) :
    epsilonLR ℏ g T Δ L cardA normO =
      Real.sqrt (2 / Real.pi) * (cardA : ℝ) * normO *
        Real.exp (-(L : ℝ) * (Real.log (L : ℝ) - Real.log T -
          Real.log (4 * Real.exp 1 * g * ((Δ : ℝ) - 1) / ℏ)) -
          (1 / 2 : ℝ) * Real.log (L : ℝ)) := by
  have hΔ1 : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have h := exp_lr_formula (C := 4 * Real.exp 1 * g * ((Δ : ℝ) - 1) / ℏ) (by positivity) hT hL
  have hbase : 4 * Real.exp 1 * g * ((Δ : ℝ) - 1) / ℏ * T / (L : ℝ) =
      4 * Real.exp 1 * g * ((Δ : ℝ) - 1) * T / (ℏ * (L : ℝ)) := by ring
  rw [hbase] at h
  unfold epsilonLR
  linear_combination -((cardA : ℝ) * normO) * h

/-- Polynomial form of `epsilonLRLiteral` for positive parameters. -/
theorem epsilonLRLiteral_eq_pow {g T normO : ℝ} (hg : 0 < g) (hT : 0 < T)
    {Δ L cardA : ℕ} (hΔ : 2 ≤ Δ) (hL : 1 ≤ L) :
    epsilonLRLiteral g T Δ L cardA normO =
      Real.sqrt (2 / (Real.pi * (L : ℝ))) * (cardA : ℝ) * normO *
        (4 * g * ((Δ : ℝ) - 1) * T / (L : ℝ)) ^ L := by
  have hΔ1 : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have h := exp_lr_formula (C := 4 * g * ((Δ : ℝ) - 1)) (by positivity) hT hL
  unfold epsilonLRLiteral
  linear_combination (cardA : ℝ) * normO * h

/-! ### Graph-combinatorial degree and distance lemmas -/

section GraphBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem card_adj_edges_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (G.edgeFinset.filter fun e' ↦ e' ≠ e ∧ ¬Disjoint e'.toFinset e.toFinset).card ≤
      2 * (Δ - 1) := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    let su := (G.incidenceFinset u).erase s(u, v)
    let sv := (G.incidenceFinset v).erase s(u, v)
    have hsub : G.edgeFinset.filter (fun e' ↦ e' ≠ s(u, v) ∧ ¬Disjoint e'.toFinset s(u, v).toFinset)
        ⊆ su ∪ sv := by
      intro e' he'
      obtain ⟨he'G, he'ne, hnd⟩ := Finset.mem_filter.mp he'
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hw1, hw2⟩ := hnd
      have hwu : w = u ∨ w = v := by simpa [Sym2.mem_toFinset] using hw2
      have hwe' : w ∈ e' := Sym2.mem_toFinset.mp hw1
      rw [Finset.mem_union]
      rcases hwu with rfl | rfl
      · exact Or.inl (Finset.mem_erase.mpr ⟨he'ne,
          G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp he'G, hwe'⟩⟩)
      · exact Or.inr (Finset.mem_erase.mpr ⟨he'ne,
          G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp he'G, hwe'⟩⟩)
    have hmem_u : s(u, v) ∈ G.incidenceFinset u :=
      G.mem_incidenceFinset.mpr ⟨huv, by simp⟩
    have hmem_v : s(u, v) ∈ G.incidenceFinset v :=
      G.mem_incidenceFinset.mpr ⟨huv, by simp⟩
    have hcu : su.card ≤ Δ - 1 := by
      rw [Finset.card_erase_of_mem hmem_u, G.card_incidenceFinset_eq_degree u]
      exact Nat.sub_le_sub_right (hΔ u) 1
    have hcv : sv.card ≤ Δ - 1 := by
      rw [Finset.card_erase_of_mem hmem_v, G.card_incidenceFinset_eq_degree v]
      exact Nat.sub_le_sub_right (hΔ v) 1
    calc
      (G.edgeFinset.filter fun e' ↦ e' ≠ s(u, v) ∧ ¬Disjoint e'.toFinset s(u, v).toFinset).card
        ≤ (su ∪ sv).card := Finset.card_le_card hsub
      _ ≤ su.card + sv.card := Finset.card_union_le su sv
      _ ≤ (Δ - 1) + (Δ - 1) := Nat.add_le_add hcu hcv
      _ = 2 * (Δ - 1) := by omega

private theorem card_edges_intersecting_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (A : Finset V) :
    (G.edgeFinset.filter fun e ↦ ¬Disjoint e.toFinset A).card ≤ A.card * Δ := by
  classical
  have hsub : G.edgeFinset.filter (fun e ↦ ¬Disjoint e.toFinset A) ⊆
      A.biUnion fun a ↦ G.incidenceFinset a := by
    intro e he
    obtain ⟨heG, hnd⟩ := Finset.mem_filter.mp he
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨a, hae, haA⟩ := hnd
    exact Finset.mem_biUnion.mpr ⟨a, haA,
      G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp heG, Sym2.mem_toFinset.mp hae⟩⟩
  calc
    (G.edgeFinset.filter fun e ↦ ¬Disjoint e.toFinset A).card
      ≤ (A.biUnion fun a ↦ G.incidenceFinset a).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, (G.incidenceFinset a).card := Finset.card_biUnion_le
    _ = ∑ a ∈ A, G.degree a := Finset.sum_congr rfl fun a _ ↦ G.card_incidenceFinset_eq_degree a
    _ ≤ ∑ _a ∈ A, Δ := Finset.sum_le_sum fun a _ ↦ hΔ a
    _ = A.card * Δ := by simp

private theorem le_edist_of_not_subset_graphBall (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {L : ℕ}
    {e : Sym2 V} (he : e ∈ G.edgeFinset) (hnot : ¬e.toFinset ⊆ graphBall G L A)
    {v a : V} (hv : v ∈ e.toFinset) (ha : a ∈ A) :
    (L : ℕ∞) ≤ G.edist a v := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := by simpa using G.mem_edgeFinset.mp he
    have hnot_ball : x ∉ graphBall G L A ∨ y ∉ graphBall G L A := by
      by_contra hall
      push Not at hall
      apply hnot
      intro w hw
      have hwx : w = x ∨ w = y := by simpa [Sym2.mem_toFinset] using hw
      rcases hwx with rfl | rfl
      · exact hall.1
      · exact hall.2
    have h_of_out : ∀ {p q : V}, G.Adj p q → p ∉ graphBall G L A →
        (L : ℕ∞) ≤ G.edist a p ∧ (L : ℕ∞) ≤ G.edist a q := by
      intro p q hpq hp_out
      have hgt : (L : ℕ∞) < G.edist a p := by
        by_contra hle
        push Not at hle
        exact hp_out (mem_graphBall_iff.mpr ⟨a, ha, hle⟩)
      have htri : G.edist a p ≤ G.edist a q + G.edist q p := G.edist_triangle
      have hed : G.edist q p = 1 := G.edist_eq_one_iff_adj.mpr hpq.symm
      rw [hed] at htri
      refine ⟨le_of_lt hgt, ?_⟩
      cases hq : G.edist a q with
      | top => exact le_top
      | coe d =>
        rw [hq] at htri
        have hlt : (L : ℕ∞) < (d : ℕ∞) + 1 := lt_of_lt_of_le hgt htri
        have hnat : L < d + 1 := by exact_mod_cast hlt
        exact_mod_cast (show L ≤ d by omega)
    have hvu : v = x ∨ v = y := by simpa [Sym2.mem_toFinset] using hv
    rcases hnot_ball with hx | hy
    · have hpair := h_of_out hxy hx
      rcases hvu with rfl | rfl <;> [exact hpair.1; exact hpair.2]
    · have hpair := h_of_out hxy.symm hy
      rcases hvu with rfl | rfl <;> [exact hpair.2; exact hpair.1]

private theorem edist_step_of_not_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {k : ℕ}
    {e₀ e : Sym2 V} (he : e ∈ G.edgeFinset) (hnd : ¬Disjoint e.toFinset e₀.toFinset)
    (hdist : ∀ v ∈ e₀.toFinset, ∀ a ∈ A, ((k + 1 : ℕ) : ℕ∞) < G.edist a v) :
    ∀ v ∈ e.toFinset, ∀ a ∈ A, (k : ℕ∞) < G.edist a v := by
  classical
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨u, hue, hue₀⟩ := hnd
  intro v hv a ha
  have hu_gt : ((k + 1 : ℕ) : ℕ∞) < G.edist a u := hdist u hue₀ a ha
  by_cases hvu : v = u
  · subst hvu
    exact lt_trans (by exact_mod_cast Nat.lt_succ_self k) hu_gt
  · have hadj : G.Adj u v := by
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := by simpa using G.mem_edgeFinset.mp he
        have hux : u = x ∨ u = y := by simpa [Sym2.mem_toFinset] using hue
        have hvx : v = x ∨ v = y := by simpa [Sym2.mem_toFinset] using hv
        rcases hux with rfl | rfl <;> rcases hvx with rfl | rfl
        · exact absurd rfl hvu
        · exact hxy
        · exact hxy.symm
        · exact absurd rfl hvu
    have htri : G.edist a u ≤ G.edist a v + G.edist v u := G.edist_triangle
    rw [G.edist_eq_one_iff_adj.mpr hadj.symm] at htri
    cases hv_d : G.edist a v with
    | top => exact WithTop.coe_lt_top k
    | coe d =>
      rw [hv_d] at htri
      have hlt : ((k + 1 : ℕ) : ℕ∞) < (d : ℕ∞) + 1 := lt_of_lt_of_le hu_gt htri
      have hnat : k + 1 < d + 1 := by exact_mod_cast hlt
      exact_mod_cast (show k < d by omega)

end GraphBounds

/-! ### Exact Poisson-tail and Repaired Stirling Lieb-Robinson Bounds -/

section LiebRobinsonProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private def comm {R : Type*} [Ring R] (X Y : R) : R := X * Y - Y * X

private theorem continuous_finset_sum_lr {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum_lr {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [hfun]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_lr {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum_lr s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_scaled_pow_div_factorial (α t : ℝ) (k : ℕ) :
    ∫ τ in (0 : ℝ)..t, (α * τ) ^ k / (k ! : ℝ) = α ^ k * t ^ (k + 1) / ((k + 1)! : ℝ) := by
  have hrew : (fun τ : ℝ ↦ (α * τ) ^ k / (k ! : ℝ)) =
      fun τ ↦ (α ^ k / (k ! : ℝ)) * τ ^ k := by ext τ; rw [mul_pow]; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, Nat.factorial_succ]
  push_cast
  field_simp

private theorem integral_neumann_rhs (N : ℕ) (a : ℕ → ℝ) (c D M t : ℝ) :
    ∫ τ in (0 : ℝ)..t,
        ((∑ k ∈ Finset.range N, a k * (c * τ) ^ k / (k ! : ℝ)) +
          M * (D * c * τ) ^ N / (N ! : ℝ)) =
      (∑ k ∈ Finset.range N, a k * c ^ k * t ^ (k + 1) / ((k + 1)! : ℝ)) +
        M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ) := by
  have hi1 : IntervalIntegrable
      (fun τ : ℝ ↦ ∑ k ∈ Finset.range N, a k * (c * τ) ^ k / (k ! : ℝ))
      MeasureTheory.volume 0 t :=
    (continuous_finset_sum_lr _ fun k _ ↦
      (continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _
      ).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable
      (fun τ : ℝ ↦ M * (D * c * τ) ^ N / (N ! : ℝ))
      MeasureTheory.volume 0 t :=
    ((continuous_const.mul ((continuous_const.mul continuous_id).pow N)).div_const _
      ).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral_finset_sum_lr]
  · congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrew : (fun τ : ℝ ↦ a k * (c * τ) ^ k / (k ! : ℝ)) =
          fun τ ↦ a k * ((c * τ) ^ k / (k ! : ℝ)) := by ext τ; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_scaled_pow_div_factorial c t k]; ring
    · have hrew : (fun τ : ℝ ↦ M * (D * c * τ) ^ N / (N ! : ℝ)) =
          fun τ ↦ M * ((D * c * τ) ^ N / (N ! : ℝ)) := by ext τ; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_scaled_pow_div_factorial (D * c) t N]
      ring
  · intro k _
    exact ((continuous_const.mul
      ((continuous_const.mul continuous_id).pow k)).div_const _).intervalIntegrable 0 t

private theorem neumann_iterate_bound {α : Type*}
    (edges : Finset α) (adj : α → Finset α)
    (hadj_sub : ∀ e₀ ∈ edges, ∀ e ∈ adj e₀, e ∈ edges)
    (phi : α → ℝ → ℝ) (b : α → ℝ) {T c D M : ℝ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hcard : ∀ e₀ ∈ edges, ((adj e₀).card : ℝ) ≤ D)
    (hcont : ∀ e, Continuous (phi e))
    (hbound : ∀ e ∈ edges, ∀ t, phi e t ≤ M)
    (hineq : ∀ e₀ ∈ edges, ∀ t ∈ Icc 0 T,
      phi e₀ t ≤ b e₀ + c * ∑ e ∈ adj e₀, ∫ τ in (0 : ℝ)..t, phi e τ) :
    ∀ N : ℕ, ∀ e₀ ∈ edges, ∀ t ∈ Icc 0 T,
      phi e₀ t ≤
        (∑ k ∈ Finset.range N,
          (Nat.rec b (fun _ prev e ↦ ∑ e' ∈ adj e, prev e') k e₀) * (c * t) ^ k / (k ! : ℝ)) +
        M * (D * c * t) ^ N / (N ! : ℝ) := by
  classical
  let iterB : ℕ → α → ℝ := Nat.rec b fun _ prev e₀ ↦ ∑ e ∈ adj e₀, prev e
  intro N
  induction N with
  | zero => intro e₀ he₀ t _; simpa using hbound e₀ he₀ t
  | succ N ih =>
    intro e₀ he₀ t ht
    have hsum_int : ∀ e ∈ adj e₀,
        ∫ τ in (0 : ℝ)..t, phi e τ ≤
          (∑ k ∈ Finset.range N, iterB k e * c ^ k * t ^ (k + 1) / ((k + 1)! : ℝ)) +
            M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ) := by
      intro e he
      have hrhs_cont : Continuous fun τ : ℝ ↦
          (∑ k ∈ Finset.range N, iterB k e * (c * τ) ^ k / (k ! : ℝ)) +
            M * (D * c * τ) ^ N / (N ! : ℝ) :=
        (continuous_finset_sum_lr _ fun k _ ↦
          (continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _).add
          ((continuous_const.mul ((continuous_const.mul continuous_id).pow N)).div_const _)
      exact (intervalIntegral.integral_mono_on ht.1 ((hcont e).intervalIntegrable 0 t)
        (hrhs_cont.intervalIntegrable 0 t) fun τ hτ ↦
          ih e (hadj_sub e₀ he₀ e he) τ ⟨hτ.1, hτ.2.trans ht.2⟩).trans_eq
        (integral_neumann_rhs N (fun k ↦ iterB k e) c D M t)
    have htot := Finset.sum_le_sum hsum_int
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at htot
    have hcard_le := hcard e₀ he₀
    have hrem_nn : 0 ≤ M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ) := by
      have ht0 : 0 ≤ t := ht.1; positivity
    have hrem_le :
        c * ((adj e₀).card * (M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ))) ≤
          M * (D * c * t) ^ (N + 1) / ((N + 1)! : ℝ) :=
      (by gcongr : c * ((adj e₀).card * (M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ))) ≤
        c * (D * (M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ)))).trans_eq
        (by rw [mul_pow (D * c) t (N + 1), pow_succ (D * c) N]; ring)
    have hmain_eq : b e₀ + c * ∑ k ∈ Finset.range N,
          ∑ e ∈ adj e₀, iterB k e * c ^ k * t ^ (k + 1) / ((k + 1)! : ℝ) =
        ∑ k ∈ Finset.range (N + 1), iterB k e₀ * (c * t) ^ k / (k ! : ℝ) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [iterB, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ ↦ by rw [mul_pow, pow_succ c k]; ring
    calc
      phi e₀ t ≤ b e₀ + c * ∑ e ∈ adj e₀, ∫ τ in (0 : ℝ)..t, phi e τ := hineq e₀ he₀ t ht
      _ ≤ b e₀ + c * ((∑ k ∈ Finset.range N, ∑ e ∈ adj e₀,
            iterB k e * c ^ k * t ^ (k + 1) / ((k + 1)! : ℝ)) +
          (adj e₀).card * (M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ))) := by gcongr
      _ = (b e₀ + c * ∑ k ∈ Finset.range N, ∑ e ∈ adj e₀,
            iterB k e * c ^ k * t ^ (k + 1) / ((k + 1)! : ℝ)) +
          c * ((adj e₀).card * (M * (D * c) ^ N * t ^ (N + 1) / ((N + 1)! : ℝ))) := by ring
      _ ≤ (∑ k ∈ Finset.range (N + 1), iterB k e₀ * (c * t) ^ k / (k ! : ℝ)) +
          M * (D * c * t) ^ (N + 1) / ((N + 1)! : ℝ) := by rw [hmain_eq]; gcongr

private theorem norm_comm_le {B : Type*} [NormedRing B] (X Y : B) :
    ‖comm X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  calc
    ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖X‖ * ‖Y‖ := by ring

private theorem comm_eq_zero_of_commute {R : Type*} [Ring R] {X Y : R} (h : Commute X Y) :
    comm X Y = 0 :=
  sub_eq_zero.mpr h.eq

private theorem comm_sum_left {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → R) (Y : R) :
    comm (∑ i ∈ s, f i) Y = ∑ i ∈ s, comm (f i) Y := by
  simp only [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem comm_smul_left {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (c : ℂ) (X Y : R) :
    comm (c • X) Y = c • comm X Y := by
  simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem jacobi_cancel {R : Type*} [Ring R] {D A X B : R} (hDB : D * B = B * D) :
    -(D * comm X B) + comm (comm (D + A) X) B + comm X B * D = comm (comm A X) B := by
  have hsub : comm (D + A) X = comm D X + comm A X := by simp only [comm]; noncomm_ring
  rw [hsub]
  have h1 : comm (comm D X + comm A X) B = comm (comm D X) B + comm (comm A X) B := by
    simp only [comm]; noncomm_ring
  rw [h1]
  have h2 : -(D * comm X B) + comm (comm D X) B + comm X B * D = 0 := by
    simp only [comm]
    have hstep : -(D * (X * B - B * X)) + ((D * X - X * D) * B - B * (D * X - X * D)) +
        (X * B - B * X) * D = (D * B - B * D) * X - X * (D * B - B * D) := by noncomm_ring
    rw [hstep, hDB, sub_self, zero_mul, mul_zero, sub_self]
  calc
    -(D * comm X B) + (comm (comm D X) B + comm (comm A X) B) + comm X B * D
      = (-(D * comm X B) + comm (comm D X) B + comm X B * D) + comm (comm A X) B := by abel
    _ = comm (comm A X) B := by rw [h2, zero_add]

private theorem continuous_edgeOp_sum {G : SimpleGraph V} (H : LocalHamiltonian G)
    (s : Finset (Sym2 V)) (hs : ∀ e ∈ s, e ∈ G.edgeSet) :
    Continuous fun t ↦ ∑ e ∈ s, H.edgeOp e t := by
  refine continuous_finset_sum_lr s fun e he ↦ ?_
  have hfun : H.edgeOp e = fun t ↦ (H.coeff e t : ℂ) • embedOp e.toFinset (H.term e) :=
    funext (H.edgeOp_eq e)
  rw [hfun]
  exact (Complex.continuous_ofReal.comp (H.continuous_coeff e (hs e he))).smul continuous_const

private theorem lieb_robinson_comm_ineq {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : LocalHamiltonian G) {ℏ g T : ℝ} (hℏ : 0 < ℏ)
    (A : Finset V) (L : ℕ) (O_A : QubitOp A)
    {X : ℝ → QubitOp V} (hX_cont : Continuous X) (hX_T : X T = embedOp A O_A)
    (hX_deriv : ∀ s, HasDerivAt X (comm (schrodingerGenerator ℏ (H.localTotal A L) s) (X s)) s)
    (maxCoeff : Sym2 V → ℝ) (hbar : Sym2 V → QubitOp V)
    (hhbar_def : ∀ e, hbar e = (maxCoeff e : ℂ) • embedOp e.toFinset (H.term e))
    (hbar_norm : ∀ {e}, e ∈ G.edgeFinset → ‖hbar e‖ ≤ g)
    (hcomm_edge_le : ∀ {e}, e ∈ G.edgeFinset → ∀ r ∈ Icc 0 T, ∀ Y : QubitOp V,
      ‖comm (H.edgeOp e r) Y‖ ≤ ‖comm (hbar e) Y‖)
    {b : Sym2 V → ℝ}
    (hphi_zero_le : ∀ {e}, e ∈ G.edgeFinset → ‖comm (embedOp A O_A) (hbar e)‖ ≤ b e)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let adjLocal : Finset (Sym2 V) :=
      (LocalHamiltonian.localEdges G A L).filter fun e ↦ e ≠ e₀ ∧ ¬Disjoint e.toFinset e₀.toFinset
    ‖comm (X (T - t)) (hbar e₀)‖ ≤
      b e₀ + (2 * g / ℏ) * ∑ e ∈ adjLocal, ∫ τ in (0 : ℝ)..t, ‖comm (X (T - τ)) (hbar e)‖ := by
  classical
  intro adjLocal
  let phi : Sym2 V → ℝ → ℝ := fun e r ↦ ‖comm (X (T - r)) (hbar e)‖
  have hphi_cont (e : Sym2 V) : Continuous (phi e) := by
    have hXt : Continuous fun r ↦ X (T - r) := hX_cont.comp (continuous_const.sub continuous_id)
    exact ((hXt.mul continuous_const).sub (continuous_const.mul hXt)).norm
  let disjLocal : Finset (Sym2 V) :=
    (LocalHamiltonian.localEdges G A L).filter fun e ↦ e = e₀ ∨ Disjoint e.toFinset e₀.toFinset
  let Hdisj : ℝ → QubitOp V := fun s ↦ ∑ e ∈ disjLocal, H.edgeOp e s
  let Hadj : ℝ → QubitOp V := fun s ↦ ∑ e ∈ adjLocal, H.edgeOp e s
  have hsplitH (s : ℝ) : H.localTotal A L s = Hdisj s + Hadj s := by
    simp only [H.localTotal_eq_sum, Hdisj, Hadj, disjLocal]
    have hadj_eq : adjLocal = (LocalHamiltonian.localEdges G A L).filter
        fun e ↦ ¬(e = e₀ ∨ Disjoint e.toFinset e₀.toFinset) := by
      ext e; simp [adjLocal, not_or]
    rw [hadj_eq]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hHdisj_cont : Continuous Hdisj := continuous_edgeOp_sum H disjLocal fun e he ↦
    G.mem_edgeFinset.mp (LocalHamiltonian.mem_localEdges_iff.mp (Finset.mem_filter.mp he).1).1
  have hHadj_cont : Continuous Hadj := continuous_edgeOp_sum H adjLocal fun e he ↦
    G.mem_edgeFinset.mp (LocalHamiltonian.mem_localEdges_iff.mp (Finset.mem_filter.mp he).1).1
  have hHdisj_herm (s : ℝ) : IsSelfAdjoint (Hdisj s) := by
    simp only [Hdisj, IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun e he ↦ (H.isSelfAdjoint_edgeOp
      (G.mem_edgeFinset.mp (LocalHamiltonian.mem_localEdges_iff.mp (Finset.mem_filter.mp he).1).1)
      s).star_eq
  have hdisj_comm (s : ℝ) :
      schrodingerGenerator ℏ Hdisj s * hbar e₀ = hbar e₀ * schrodingerGenerator ℏ Hdisj s := by
    have hHcomm : Commute (Hdisj s) (hbar e₀) := by
      refine Commute.sum_left _ _ _ fun e he ↦ ?_
      rcases (Finset.mem_filter.mp he).2 with rfl | hdisj
      · rw [H.edgeOp_eq, hhbar_def]
        exact ((Commute.refl (embedOp e.toFinset (H.term e))).smul_left _).smul_right _
      · rw [H.edgeOp_eq, hhbar_def]
        exact ((embedOp_commute_of_disjoint hdisj (H.term e) (H.term e₀)).smul_left _).smul_right _
    rw [schrodingerGenerator_eq]
    exact (hHcomm.smul_left _).eq
  let W : ℝ → QubitOp V := dysonEvolution ℏ Hdisj
  have hW_cont : Continuous W := continuous_dysonEvolution ℏ hHdisj_cont
  have hW_unit (s : ℝ) : W s ∈ unitary (QubitOp V) :=
    dysonEvolution_mem_unitary ℏ hHdisj_cont hHdisj_herm s
  let q : ℝ → QubitOp V := fun s ↦ star (W s) * comm (X s) (hbar e₀) * W s
  let q' : ℝ → QubitOp V := fun s ↦
    star (W s) * comm (comm (schrodingerGenerator ℏ Hadj s) (X s)) (hbar e₀) * W s
  have hq_deriv (s : ℝ) : HasDerivAt q (q' s) s := by
    have hcommX' : HasDerivAt (fun r ↦ comm (X r) (hbar e₀))
        (comm (comm (schrodingerGenerator ℏ (H.localTotal A L) s) (X s)) (hbar e₀)) s :=
      ((hX_deriv s).mul_const (hbar e₀)).sub ((hX_deriv s).const_mul (hbar e₀))
    refine (((hasDerivAt_star_dysonEvolution ℏ hHdisj_cont hHdisj_herm s).mul hcommX').mul
      (hasDerivAt_dysonEvolution ℏ hHdisj_cont s)).congr_deriv ?_
    have hpL_split : schrodingerGenerator ℏ (H.localTotal A L) s =
        schrodingerGenerator ℏ Hdisj s + schrodingerGenerator ℏ Hadj s := by
      simp [schrodingerGenerator_eq, hsplitH s, smul_add]
    rw [hpL_split]
    have hjac := jacobi_cancel (X := X s) (A := schrodingerGenerator ℏ Hadj s) (hdisj_comm s)
    calc
      -(star (W s) * schrodingerGenerator ℏ Hdisj s) * comm (X s) (hbar e₀) * W s +
          star (W s) * comm (comm (schrodingerGenerator ℏ Hdisj s +
            schrodingerGenerator ℏ Hadj s) (X s)) (hbar e₀) * W s +
          star (W s) * comm (X s) (hbar e₀) * (schrodingerGenerator ℏ Hdisj s * W s)
        = star (W s) * (-(schrodingerGenerator ℏ Hdisj s * comm (X s) (hbar e₀)) +
            comm (comm (schrodingerGenerator ℏ Hdisj s +
              schrodingerGenerator ℏ Hadj s) (X s)) (hbar e₀) +
            comm (X s) (hbar e₀) * schrodingerGenerator ℏ Hdisj s) * W s := by noncomm_ring
      _ = q' s := by rw [hjac]
  have hq'_cont : Continuous q' := by
    have hpA := continuous_schrodingerGenerator ℏ hHadj_cont
    have hc1 : Continuous fun s ↦ comm (schrodingerGenerator ℏ Hadj s) (X s) :=
      (hpA.mul hX_cont).sub (hX_cont.mul hpA)
    have hc2 : Continuous fun s ↦ comm (comm (schrodingerGenerator ℏ Hadj s) (X s)) (hbar e₀) :=
      (hc1.mul continuous_const).sub (continuous_const.mul hc1)
    exact ((continuous_star.comp hW_cont).mul hc2).mul hW_cont
  have hftc : ∫ s in (T - t)..T, q' s = q T - q (T - t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hq_deriv s)
      (hq'_cont.intervalIntegrable (T - t) T)
  have hq_norm (s : ℝ) : ‖q s‖ = ‖comm (X s) (hbar e₀)‖ := by
    simp only [q]
    rw [CStarRing.norm_mul_mem_unitary _ (hW_unit s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hW_unit s))]
  have hq'_bound : ∀ s ∈ Icc (T - t) T,
      ‖q' s‖ ≤ (2 * g / ℏ) * ∑ e ∈ adjLocal, phi e (T - s) := by
    intro s hs
    have hsIcc : s ∈ Icc 0 T := ⟨by linarith [hs.1, ht.2], hs.2⟩
    have hq'_eq : ‖q' s‖ = ‖comm (comm (schrodingerGenerator ℏ Hadj s) (X s)) (hbar e₀)‖ := by
      simp only [q']
      rw [CStarRing.norm_mul_mem_unitary _ (hW_unit s),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hW_unit s))]
    rw [hq'_eq]
    have hc_le : ‖comm (schrodingerGenerator ℏ Hadj s) (X s)‖ ≤
        (1 / ℏ) * ∑ e ∈ adjLocal, phi e (T - s) := by
      rw [schrodingerGenerator_eq, comm_smul_left, norm_smul, norm_neg, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℏ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [comm_sum_left]
      calc
        ‖∑ e ∈ adjLocal, comm (H.edgeOp e s) (X s)‖
          ≤ ∑ e ∈ adjLocal, ‖comm (H.edgeOp e s) (X s)‖ := norm_sum_le _ _
        _ ≤ ∑ e ∈ adjLocal, ‖comm (hbar e) (X s)‖ :=
          Finset.sum_le_sum fun e he ↦ hcomm_edge_le
            (LocalHamiltonian.mem_localEdges_iff.mp (Finset.mem_filter.mp he).1).1 s hsIcc (X s)
        _ = ∑ e ∈ adjLocal, phi e (T - s) := Finset.sum_congr rfl fun e _ ↦ by
          have hrev : comm (hbar e) (X s) = -comm (X s) (hbar e) := by simp only [comm]; abel
          have hTs : T - (T - s) = s := by ring
          simp only [phi, hTs, hrev, norm_neg]
    calc
      ‖comm (comm (schrodingerGenerator ℏ Hadj s) (X s)) (hbar e₀)‖
        ≤ 2 * ‖comm (schrodingerGenerator ℏ Hadj s) (X s)‖ * ‖hbar e₀‖ := norm_comm_le _ _
      _ ≤ 2 * ((1 / ℏ) * ∑ e ∈ adjLocal, phi e (T - s)) * g := by
        have h1 : 2 * ‖comm (schrodingerGenerator ℏ Hadj s) (X s)‖ * ‖hbar e₀‖ ≤
            2 * ((1 / ℏ) * ∑ e ∈ adjLocal, phi e (T - s)) * ‖hbar e₀‖ := by gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left (hbar_norm he₀) (by
          have : 0 ≤ ∑ e ∈ adjLocal, phi e (T - s) := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          positivity))
      _ = (2 * g / ℏ) * ∑ e ∈ adjLocal, phi e (T - s) := by ring
  have hbound_cont : Continuous fun s ↦ (2 * g / ℏ) * ∑ e ∈ adjLocal, phi e (T - s) :=
    continuous_const.mul (continuous_finset_sum_lr _ fun e _ ↦
      (hphi_cont e).comp (continuous_const.sub continuous_id))
  have hint_le : ‖∫ s in (T - t)..T, q' s‖ ≤
      ∫ s in (T - t)..T, (2 * g / ℏ) * ∑ e ∈ adjLocal, phi e (T - s) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith [ht.1])
      (MeasureTheory.ae_of_all _ fun s hs ↦ hq'_bound s ⟨le_of_lt hs.1, hs.2⟩)
      (hbound_cont.intervalIntegrable (T - t) T)
  have hint_rewrite :
      ∫ s in (T - t)..T, (2 * g / ℏ) * ∑ e ∈ adjLocal, phi e (T - s) =
        (2 * g / ℏ) * ∑ e ∈ adjLocal, ∫ τ in (0 : ℝ)..t, phi e τ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_lr]
    · exact congrArg ((2 * g / ℏ) * ·) (Finset.sum_congr rfl fun e _ ↦ by
        have hsub := intervalIntegral.integral_comp_sub_left (f := phi e) (a := T - t) (b := T) T
        rw [sub_self, sub_sub_cancel] at hsub
        exact hsub)
    · intro e _
      exact ((hphi_cont e).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have htri : ‖q (T - t)‖ ≤ ‖q T‖ + ‖q T - q (T - t)‖ := by
    have h1 : q (T - t) = q T - (q T - q (T - t)) := by abel
    calc
      ‖q (T - t)‖ = ‖q T - (q T - q (T - t))‖ := congrArg norm h1
      _ ≤ ‖q T‖ + ‖q T - q (T - t)‖ := norm_sub_le _ _
  calc
    phi e₀ t = ‖q (T - t)‖ := (hq_norm (T - t)).symm
    _ ≤ ‖q T‖ + ‖q T - q (T - t)‖ := htri
    _ = ‖comm (embedOp A O_A) (hbar e₀)‖ + ‖∫ s in (T - t)..T, q' s‖ := by
      rw [hq_norm T, hX_T, hftc]
    _ ≤ b e₀ + (2 * g / ℏ) * ∑ e ∈ adjLocal, ∫ τ in (0 : ℝ)..t, phi e τ := by
      rw [← hint_rewrite]; exact add_le_add (hphi_zero_le he₀) hint_le

private theorem lieb_robinson_tail_limit {α : Type*}
    (edges boundaryEdges : Finset α) (hsub : boundaryEdges ⊆ edges)
    (phi : α → ℝ → ℝ) (iterB : ℕ → α → ℝ)
    {ℏ T c D Mphi x C0 normO : ℝ} {Δ L : ℕ}
    (hℏ : 0 < ℏ) (hT : 0 ≤ T) (hc : 0 ≤ c) (hD : 0 < D) (hC0 : 0 ≤ C0)
    (hO : 0 ≤ normO) (hΔD : (Δ : ℝ) / D ≤ 1) (hx_eq : D * c * T = x)
    (hMphi_c : (1 / ℏ) * Mphi = c * normO)
    (hphi_cont : ∀ e, Continuous (phi e))
    (hiterB_nn : ∀ k e, 0 ≤ iterB k e)
    (hneumann : ∀ N : ℕ, ∀ e₀ ∈ edges, ∀ t ∈ Icc 0 T,
      phi e₀ t ≤ (∑ k ∈ Finset.range N, iterB k e₀ * (c * t) ^ k / (k ! : ℝ)) +
        Mphi * (D * c * t) ^ N / (N ! : ℝ))
    (hvanish : ∀ k < L, ∀ e₀ ∈ boundaryEdges, iterB k e₀ = 0)
    (hiterB_sum : ∀ k : ℕ, ∑ e₀ ∈ edges, iterB k e₀ ≤ D ^ k * (C0 * (Δ : ℝ) * Mphi)) :
    (1 / ℏ) * ∑ e₀ ∈ boundaryEdges, ∫ t in (0 : ℝ)..T, phi e₀ t ≤
      C0 * normO * ∑' m : ℕ, if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0 := by
  have hxnn : 0 ≤ x := by rw [← hx_eq]; positivity
  have hterm_summable : Summable fun m : ℕ ↦ if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0 :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_pow_div_factorial x)
  have hpartial_le : ∀ N : ℕ,
      (1 / ℏ) * ∑ e₀ ∈ boundaryEdges, ∫ t in (0 : ℝ)..T, phi e₀ t ≤
        C0 * normO * (∑' m : ℕ, if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0) +
        (1 / ℏ) * (boundaryEdges.card : ℝ) * Mphi * T * (x ^ N / ((N + 1)! : ℝ)) := by
    intro N
    have heach : ∀ e₀ ∈ boundaryEdges, ∫ t in (0 : ℝ)..T, phi e₀ t ≤
        (∑ k ∈ Finset.range N, iterB k e₀ * c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ)) +
          Mphi * (D * c) ^ N * T ^ (N + 1) / ((N + 1)! : ℝ) := by
      intro e₀ he₀
      have hrhs_cont : Continuous fun t : ℝ ↦
          (∑ k ∈ Finset.range N, iterB k e₀ * (c * t) ^ k / (k ! : ℝ)) +
            Mphi * (D * c * t) ^ N / (N ! : ℝ) :=
        (continuous_finset_sum_lr _ fun k _ ↦
          (continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _).add
          ((continuous_const.mul ((continuous_const.mul continuous_id).pow N)).div_const _)
      exact (intervalIntegral.integral_mono_on hT ((hphi_cont e₀).intervalIntegrable 0 T)
        (hrhs_cont.intervalIntegrable 0 T) fun t ht ↦ hneumann N e₀ (hsub he₀) t ht).trans_eq
        (integral_neumann_rhs N (fun k ↦ iterB k e₀) c D Mphi T)
    have hsum_all := Finset.sum_le_sum heach
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at hsum_all
    have hmain_bound :
        (1 / ℏ) * ∑ k ∈ Finset.range N, ∑ e₀ ∈ boundaryEdges,
            iterB k e₀ * c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ) ≤
          C0 * normO *
            ∑ k ∈ Finset.range N, if L ≤ k then x ^ (k + 1) / ((k + 1)! : ℝ) else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hkL : L ≤ k
      · rw [ite_eq_left hkL]
        have hsub_sum : ∑ e₀ ∈ boundaryEdges, iterB k e₀ ≤ ∑ e₀ ∈ edges, iterB k e₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ hiterB_nn k _)
        have hfactor_nn : 0 ≤ c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ) := by positivity
        calc
          (1 / ℏ) * ∑ e₀ ∈ boundaryEdges, iterB k e₀ * c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ)
            = (1 / ℏ) * ((∑ e₀ ∈ boundaryEdges, iterB k e₀) *
                (c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ))) := by
              rw [Finset.sum_mul]; exact congrArg ((1 / ℏ) * ·)
                (Finset.sum_congr rfl fun _ _ ↦ by ring)
          _ ≤ (1 / ℏ) * ((D ^ k * (C0 * (Δ : ℝ) * Mphi)) *
                (c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ))) := by
              gcongr; exact hsub_sum.trans (hiterB_sum k)
          _ = C0 * normO * ((Δ : ℝ) / D) * (x ^ (k + 1) / ((k + 1)! : ℝ)) := by
              have hDne : D ≠ 0 := ne_of_gt hD
              rw [← hx_eq, mul_pow (D * c) T (k + 1), mul_pow D c (k + 1), pow_succ D k,
                pow_succ c k]
              have h1 : (1 / ℏ) * (D ^ k * (C0 * (Δ : ℝ) * Mphi) *
                  (c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ))) =
                  C0 * ((1 / ℏ) * Mphi) * (Δ : ℝ) *
                    (D ^ k * c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ)) := by ring
              rw [h1, hMphi_c]
              field_simp [hDne]
          _ ≤ C0 * normO * 1 * (x ^ (k + 1) / ((k + 1)! : ℝ)) := by gcongr
          _ = C0 * normO * (x ^ (k + 1) / ((k + 1)! : ℝ)) := by ring
      · rw [ite_eq_right hkL, mul_zero]
        have hzero :
            ∑ e₀ ∈ boundaryEdges, iterB k e₀ * c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ) = 0 :=
          Finset.sum_eq_zero fun e₀ he₀ ↦ by
            simp [hvanish k (Nat.lt_of_not_ge hkL) e₀ he₀]
        rw [hzero, mul_zero]
    have hsum_le_tsum :
        (∑ k ∈ Finset.range N, if L ≤ k then x ^ (k + 1) / ((k + 1)! : ℝ) else 0) ≤
          ∑' m : ℕ, if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0 := by
      have hshift :
          (∑ k ∈ Finset.range N, if L ≤ k then x ^ (k + 1) / ((k + 1)! : ℝ) else 0) =
            ∑ m ∈ (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩,
              if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_le_add_iff_right]
      rw [hshift]
      exact Summable.sum_le_tsum _ (fun m _ ↦ by split_ifs <;> positivity) hterm_summable
    have hrem_eq :
        (1 / ℏ) * ((boundaryEdges.card : ℝ) *
            (Mphi * (D * c) ^ N * T ^ (N + 1) / ((N + 1)! : ℝ))) =
          (1 / ℏ) * (boundaryEdges.card : ℝ) * Mphi * T * (x ^ N / ((N + 1)! : ℝ)) := by
      rw [← hx_eq, mul_pow (D * c) T N, pow_succ T N]; ring
    calc
      (1 / ℏ) * ∑ e₀ ∈ boundaryEdges, ∫ t in (0 : ℝ)..T, phi e₀ t
        ≤ (1 / ℏ) * ((∑ k ∈ Finset.range N, ∑ e₀ ∈ boundaryEdges,
              iterB k e₀ * c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ)) +
            (boundaryEdges.card : ℝ) * (Mphi * (D * c) ^ N * T ^ (N + 1) / ((N + 1)! : ℝ))) := by
          gcongr
      _ = (1 / ℏ) * (∑ k ∈ Finset.range N, ∑ e₀ ∈ boundaryEdges,
              iterB k e₀ * c ^ k * T ^ (k + 1) / ((k + 1)! : ℝ)) +
            (1 / ℏ) * ((boundaryEdges.card : ℝ) *
              (Mphi * (D * c) ^ N * T ^ (N + 1) / ((N + 1)! : ℝ))) := by ring
      _ ≤ C0 * normO * (∑' m : ℕ, if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0) +
          (1 / ℏ) * (boundaryEdges.card : ℝ) * Mphi * T * (x ^ N / ((N + 1)! : ℝ)) := by
        rw [hrem_eq]
        exact add_le_add
          (hmain_bound.trans (mul_le_mul_of_nonneg_left hsum_le_tsum (by positivity))) le_rfl
  have hrem_tendsto :
      Tendsto (fun N : ℕ ↦ (1 / ℏ) * (boundaryEdges.card : ℝ) * Mphi * T *
          (x ^ N / ((N + 1)! : ℝ))) atTop (𝓝 0) := by
    have ht2 : Tendsto (fun N : ℕ ↦ x ^ N / ((N + 1)! : ℝ)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun N ↦ div_le_div_of_nonneg_left (pow_nonneg hxnn N)
          (Nat.cast_pos.mpr (Nat.factorial_pos N))
          (by exact_mod_cast Nat.factorial_le (Nat.le_succ N)))
        (Real.summable_pow_div_factorial x).tendsto_atTop_zero
    simpa using ht2.const_mul ((1 / ℏ) * (boundaryEdges.card : ℝ) * Mphi * T)
  simpa using ge_of_tendsto (tendsto_const_nhds.add hrem_tendsto) (Eventually.of_forall hpartial_le)

/-- **Exact Poisson-tail Lieb-Robinson bound** (Section 3, `main.tex:148-169`):
For any geometrically 2-local time-dependent Hermitian Hamiltonian `H` on a finite graph `G`
of maximum degree at most `Δ` (`Δ ≥ 2`) with edge norms bounded by `g` on `[0, T]`, and any
observable `O_A` supported on `A`,
`‖U†(T) O_A U(T) - V_A†(T) O_A V_A(T)‖ ≤ |A| ‖O_A‖ ∑_{m ≥ L + 1} (4 g (Δ - 1) T / ℏ)^m / m!`. -/
theorem lieb_robinson_poisson_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalHamiltonian G) {ℏ g T : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hnorm : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    (A : Finset V) (L : ℕ) (O_A : QubitOp A) :
    ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T -
        star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖ ≤
      (A.card : ℝ) * ‖O_A‖ *
        ∑' m : ℕ, if L + 1 ≤ m then
          (4 * g * ((Δ : ℝ) - 1) * T / ℏ) ^ m / (m ! : ℝ)
        else 0 := by
  classical
  -- Step 1: Set up global/local evolutions and the time-reversed Heisenberg operator `X`.
  let U : ℝ → QubitOp V := H.globalEvolution ℏ
  let Vloc : ℝ → QubitOp V := H.localEvolution ℏ A L
  let Oemb : QubitOp V := embedOp A O_A
  let X : ℝ → QubitOp V := fun s ↦ Vloc s * star (Vloc T) * Oemb * Vloc T * star (Vloc s)
  let pG : ℝ → QubitOp V := schrodingerGenerator ℏ H.total
  let pL : ℝ → QubitOp V := schrodingerGenerator ℏ (H.localTotal A L)
  have hU_cont : Continuous U := by
    have hU_eq : U = dysonEvolution ℏ H.total := by funext r; exact H.globalEvolution_eq ℏ r
    rw [hU_eq]
    exact continuous_dysonEvolution ℏ H.continuous_total
  have hV_cont : Continuous Vloc := by
    have hV_eq : Vloc = dysonEvolution ℏ (H.localTotal A L) := by
      funext r; exact H.localEvolution_eq ℏ A L r
    rw [hV_eq]
    exact continuous_dysonEvolution ℏ (H.continuous_localTotal A L)
  have hU_unit (s : ℝ) : U s ∈ unitary (QubitOp V) := by
    rw [show U s = dysonEvolution ℏ H.total s from H.globalEvolution_eq ℏ s]
    exact dysonEvolution_mem_unitary ℏ H.continuous_total H.isSelfAdjoint_total s
  have hV_unit (s : ℝ) : Vloc s ∈ unitary (QubitOp V) := by
    rw [show Vloc s = dysonEvolution ℏ (H.localTotal A L) s from H.localEvolution_eq ℏ A L s]
    exact dysonEvolution_mem_unitary ℏ (H.continuous_localTotal A L)
      (H.isSelfAdjoint_localTotal A L) s
  have hX_cont : Continuous X :=
    (((hV_cont.mul continuous_const).mul continuous_const).mul continuous_const).mul
      (continuous_star.comp hV_cont)
  have hX_norm (s : ℝ) : ‖X s‖ = ‖O_A‖ := by
    simp only [X, Oemb]
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hV_unit s)),
      CStarRing.norm_mul_mem_unitary _ (hV_unit T),
      mul_assoc (Vloc s) (star (Vloc T)) (embedOp A O_A),
      CStarRing.norm_mem_unitary_mul _ (hV_unit s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hV_unit T)),
      norm_embedOp]
  have hX_T : X T = Oemb := by
    simp only [X, mul_assoc]
    rw [Unitary.mul_star_self_of_mem (hV_unit T), mul_one,
      ← mul_assoc (Vloc T) (star (Vloc T)), Unitary.mul_star_self_of_mem (hV_unit T), one_mul]
  have hX_0 : X 0 = star (Vloc T) * Oemb * Vloc T := by
    simp [X, Vloc]
  have hX_deriv (s : ℝ) : HasDerivAt X (comm (pL s) (X s)) s := by
    have hV_eq : Vloc = dysonEvolution ℏ (H.localTotal A L) := by
      funext r; exact H.localEvolution_eq ℏ A L r
    have hV' : HasDerivAt Vloc (pL s * Vloc s) s := by
      rw [hV_eq]; exact hasDerivAt_dysonEvolution ℏ (H.continuous_localTotal A L) s
    have hVstar' : HasDerivAt (fun r ↦ star (Vloc r)) (-(star (Vloc s) * pL s)) s := by
      rw [hV_eq]
      exact hasDerivAt_star_dysonEvolution ℏ (H.continuous_localTotal A L)
        (H.isSelfAdjoint_localTotal A L) s
    let C : QubitOp V := star (Vloc T) * Oemb * Vloc T
    have hX_eq : X = fun r ↦ Vloc r * C * star (Vloc r) := by
      ext r; simp only [X, C, mul_assoc]
    rw [hX_eq]
    have h1 := (hV'.mul_const C).mul hVstar'
    refine h1.congr_deriv ?_
    simp only [comm, C, pL]
    noncomm_ring
  -- Step 2: Construct time-independent dominating edge operators `hbar e`.
  have hneIcc : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  let maxCoeff : Sym2 V → ℝ := fun e ↦
    if he : e ∈ G.edgeFinset then
      |H.coeff e (Classical.choose
        (isCompact_Icc.exists_isMaxOn hneIcc
          (H.continuous_coeff e (G.mem_edgeFinset.mp he)).abs.continuousOn))|
    else 0
  have hmax_ge : ∀ {e}, e ∈ G.edgeFinset → ∀ r ∈ Icc 0 T, |H.coeff e r| ≤ maxCoeff e := by
    intro e he r hr
    simp only [maxCoeff, dite_eq_left he]
    exact (Classical.choose_spec
      (isCompact_Icc.exists_isMaxOn hneIcc
        (H.continuous_coeff e (G.mem_edgeFinset.mp he)).abs.continuousOn)).2 hr
  let hbar : Sym2 V → QubitOp V := fun e ↦ (maxCoeff e : ℂ) • embedOp e.toFinset (H.term e)
  have hbar_norm : ∀ {e}, e ∈ G.edgeFinset → ‖hbar e‖ ≤ g := by
    intro e he
    simp only [hbar, maxCoeff, dite_eq_left he, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_abs, norm_embedOp]
    have hr₀ := (Classical.choose_spec
      (isCompact_Icc.exists_isMaxOn hneIcc
        (H.continuous_coeff e (G.mem_edgeFinset.mp he)).abs.continuousOn)).1
    have hn := hnorm e he _ hr₀
    rwa [H.norm_edgeOp] at hn
  have hcomm_edge_le : ∀ {e}, e ∈ G.edgeFinset → ∀ r ∈ Icc 0 T, ∀ Y : QubitOp V,
      ‖comm (H.edgeOp e r) Y‖ ≤ ‖comm (hbar e) Y‖ := by
    intro e he r hr Y
    simp only [H.edgeOp_eq, hbar, comm_smul_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hge := hmax_ge he r hr
    have hnonneg : 0 ≤ maxCoeff e := le_trans (abs_nonneg _) hge
    rw [abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right hge (norm_nonneg _)
  -- Step 3: Define `phi e t = ‖comm (X (T - t)) (hbar e)‖` and establish the integral inequality.
  let phi : Sym2 V → ℝ → ℝ := fun e t ↦ ‖comm (X (T - t)) (hbar e)‖
  let b : Sym2 V → ℝ := fun e ↦ if ¬Disjoint e.toFinset A then 2 * g * ‖O_A‖ else 0
  let adjLocal : Sym2 V → Finset (Sym2 V) := fun e₀ ↦
    (LocalHamiltonian.localEdges G A L).filter fun e ↦ e ≠ e₀ ∧ ¬Disjoint e.toFinset e₀.toFinset
  let Mphi : ℝ := 2 * g * ‖O_A‖
  have hphi_cont (e : Sym2 V) : Continuous (phi e) := by
    have hXt : Continuous fun t ↦ X (T - t) := hX_cont.comp (continuous_const.sub continuous_id)
    exact ((hXt.mul continuous_const).sub (continuous_const.mul hXt)).norm
  have hphi_bound : ∀ {e}, e ∈ G.edgeFinset → ∀ t, phi e t ≤ Mphi := by
    intro e he t
    calc
      phi e t ≤ 2 * ‖X (T - t)‖ * ‖hbar e‖ := norm_comm_le _ _
      _ = 2 * ‖O_A‖ * ‖hbar e‖ := by rw [hX_norm]
      _ ≤ 2 * ‖O_A‖ * g := by gcongr; exact hbar_norm he
      _ = Mphi := by simp only [Mphi]; ring
  have hphi_zero_le : ∀ {e}, e ∈ G.edgeFinset → ‖comm Oemb (hbar e)‖ ≤ b e := by
    intro e he
    by_cases hnd : ¬Disjoint e.toFinset A
    · simp only [b, ite_eq_left hnd]
      calc
        ‖comm Oemb (hbar e)‖ ≤ 2 * ‖Oemb‖ * ‖hbar e‖ := norm_comm_le _ _
        _ = 2 * ‖O_A‖ * ‖hbar e‖ := by simp [Oemb]
        _ ≤ 2 * ‖O_A‖ * g := by gcongr; exact hbar_norm he
        _ = 2 * g * ‖O_A‖ := by ring
    · simp only [b, ite_eq_right hnd]
      push Not at hnd
      have hcomm0 : Commute Oemb (hbar e) := by
        simp only [Oemb, hbar]
        exact (embedOp_commute_of_disjoint hnd.symm O_A (H.term e)).smul_right _
      rw [comm_eq_zero_of_commute hcomm0, norm_zero]
  have hphi_ineq : ∀ {e₀}, e₀ ∈ G.edgeFinset → ∀ t ∈ Icc 0 T,
      phi e₀ t ≤ b e₀ + (2 * g / ℏ) * ∑ e ∈ adjLocal e₀, ∫ τ in (0 : ℝ)..t, phi e τ :=
    fun he₀ t ht ↦ lieb_robinson_comm_ineq H hℏ A L O_A hX_cont hX_T hX_deriv maxCoeff hbar
      (fun _ ↦ rfl) hbar_norm hcomm_edge_le hphi_zero_le he₀ ht
  -- Step 4: Neumann iteration of `hphi_ineq`.
  let c : ℝ := 2 * g / ℏ
  let D : ℝ := 2 * ((Δ : ℝ) - 1)
  have hc_nn : 0 ≤ c := by positivity
  have hD_pos : 0 < D := by
    have h2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
    simp only [D]; linarith
  have hMphi_nn : 0 ≤ Mphi := by positivity
  let iterB : ℕ → Sym2 V → ℝ := Nat.rec b fun _ prev e₀ ↦ ∑ e ∈ adjLocal e₀, prev e
  have hiterB_zero (e : Sym2 V) : iterB 0 e = b e := rfl
  have hiterB_succ (k : ℕ) (e₀ : Sym2 V) : iterB (k + 1) e₀ = ∑ e ∈ adjLocal e₀, iterB k e := rfl
  have hiterB_nn : ∀ k e, 0 ≤ iterB k e := by
    intro k
    induction k with
    | zero =>
      intro e; simp only [hiterB_zero, b]
      split_ifs <;> positivity
    | succ k ih =>
      intro e; rw [hiterB_succ]
      exact Finset.sum_nonneg fun e' _ ↦ ih e'
  have hadj_card : ∀ {e₀}, e₀ ∈ G.edgeFinset → ((adjLocal e₀).card : ℝ) ≤ D := by
    intro e₀ he₀
    have hsub : adjLocal e₀ ⊆
        G.edgeFinset.filter fun e ↦ e ≠ e₀ ∧ ¬Disjoint e.toFinset e₀.toFinset := by
      intro e he
      obtain ⟨heL, hcond⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(LocalHamiltonian.mem_localEdges_iff.mp heL).1, hcond⟩
    have hnat : (adjLocal e₀).card ≤ 2 * (Δ - 1) :=
      (Finset.card_le_card hsub).trans (card_adj_edges_le G hΔ he₀)
    have hcast : ((2 * (Δ - 1) : ℕ) : ℝ) = D := by
      have h1 : 1 ≤ Δ := le_trans (by decide) hΔ2
      simp only [D, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hnat
  have hneumann : ∀ N : ℕ, ∀ {e₀}, e₀ ∈ G.edgeFinset → ∀ t ∈ Icc 0 T,
      phi e₀ t ≤ (∑ k ∈ Finset.range N, iterB k e₀ * (c * t) ^ k / (k ! : ℝ)) +
        Mphi * (D * c * t) ^ N / (N ! : ℝ) := by
    have hnb := neumann_iterate_bound G.edgeFinset adjLocal
      (fun _ _ e he ↦ (LocalHamiltonian.mem_localEdges_iff.mp (Finset.mem_filter.mp he).1).1)
      phi b hc_nn hMphi_nn (le_of_lt hD_pos) (fun _ he ↦ hadj_card he) hphi_cont
      (fun _ he ↦ hphi_bound he) (fun _ he ↦ hphi_ineq he)
    exact fun N _ he₀ t ht ↦ hnb N _ he₀ t ht
  -- Step 5: Vanishing of `iterB k e₀` for `k < L` on boundary edges, and total sum bound.
  have hiterB_vanish : ∀ k : ℕ, ∀ e₀ ∈ G.edgeFinset,
      (∀ v ∈ e₀.toFinset, ∀ a ∈ A, (k : ℕ∞) < G.edist a v) → iterB k e₀ = 0 := by
    intro k
    induction k with
    | zero =>
      intro e₀ _ hdist
      simp only [hiterB_zero, b]
      have hdisj : Disjoint e₀.toFinset A := by
        rw [Finset.disjoint_left]
        intro v hv hvA
        have hlt := hdist v hv v hvA
        simp at hlt
      simp [hdisj]
    | succ k ih =>
      intro e₀ _ hdist
      rw [hiterB_succ]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have heG : e ∈ G.edgeFinset :=
        (LocalHamiltonian.mem_localEdges_iff.mp (Finset.mem_filter.mp he).1).1
      have hnd : ¬Disjoint e.toFinset e₀.toFinset := (Finset.mem_filter.mp he).2.2
      exact ih e heG (edist_step_of_not_disjoint G heG hnd hdist)
  have hiterB_sum : ∀ k : ℕ,
      ∑ e₀ ∈ G.edgeFinset, iterB k e₀ ≤ D ^ k * ((A.card : ℝ) * (Δ : ℝ) * Mphi) := by
    intro k
    induction k with
    | zero =>
      simp only [hiterB_zero, pow_zero, one_mul]
      have hsum_b : ∑ e ∈ G.edgeFinset, b e =
          ((G.edgeFinset.filter fun e ↦ ¬Disjoint e.toFinset A).card : ℝ) * Mphi := by
        simp only [b, Mphi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_b]
      have hcard : ((G.edgeFinset.filter fun e ↦ ¬Disjoint e.toFinset A).card : ℝ) ≤
          (A.card : ℝ) * (Δ : ℝ) := by
        exact_mod_cast card_edges_intersecting_le G hΔ A
      exact mul_le_mul_of_nonneg_right hcard hMphi_nn
    | succ k ih =>
      have hswap : ∑ e₀ ∈ G.edgeFinset, iterB (k + 1) e₀ ≤
          D * ∑ e ∈ G.edgeFinset, iterB k e := by
        simp_rw [hiterB_succ]
        have hle1 : ∑ e₀ ∈ G.edgeFinset, ∑ e ∈ adjLocal e₀, iterB k e ≤
            ∑ e₀ ∈ G.edgeFinset, ∑ e ∈ G.edgeFinset,
              if e ≠ e₀ ∧ ¬Disjoint e.toFinset e₀.toFinset then iterB k e else 0 := by
          refine Finset.sum_le_sum fun e₀ _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ hiterB_nn k _)
          intro e he
          obtain ⟨heL, hcond⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨(LocalHamiltonian.mem_localEdges_iff.mp heL).1, hcond⟩
        refine hle1.trans ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hsymm : (G.edgeFinset.filter fun e₀ ↦ e ≠ e₀ ∧ ¬Disjoint e.toFinset e₀.toFinset) =
            (G.edgeFinset.filter fun e₀ ↦ e₀ ≠ e ∧ ¬Disjoint e₀.toFinset e.toFinset) := by
          ext e₀
          simp only [Finset.mem_filter, ne_comm, disjoint_comm]
        rw [← Finset.sum_filter, hsymm, Finset.sum_const, nsmul_eq_mul]
        have hcard_e : ((G.edgeFinset.filter fun e₀ ↦
            e₀ ≠ e ∧ ¬Disjoint e₀.toFinset e.toFinset).card : ℝ) ≤ D := by
          have h1 : 1 ≤ Δ := le_trans (by decide) hΔ2
          have hcast : ((2 * (Δ - 1) : ℕ) : ℝ) = D := by
            simp only [D, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one]
          rw [← hcast]
          exact_mod_cast card_adj_edges_le G hΔ he
        exact mul_le_mul_of_nonneg_right hcard_e (hiterB_nn k e)
      calc
        ∑ e₀ ∈ G.edgeFinset, iterB (k + 1) e₀ ≤ D * ∑ e ∈ G.edgeFinset, iterB k e := hswap
        _ ≤ D * (D ^ k * ((A.card : ℝ) * (Δ : ℝ) * Mphi)) := by gcongr
        _ = D ^ (k + 1) * ((A.card : ℝ) * (Δ : ℝ) * Mphi) := by rw [pow_succ']; ring
  -- Step 6: Duhamel reduction of `U†(T) O_A U(T) - V_A†(T) O_A V_A(T)` to boundary edges.
  let F : ℝ → QubitOp V := fun s ↦ star (U s) * X s * U s
  let boundaryEdges : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ ¬e.toFinset ⊆ graphBall G L A
  have hF_deriv (s : ℝ) :
      HasDerivAt F (star (U s) * comm (pL s - pG s) (X s) * U s) s := by
    have hU_eq : U = dysonEvolution ℏ H.total := by funext r; exact H.globalEvolution_eq ℏ r
    have hU' : HasDerivAt U (pG s * U s) s := by
      rw [hU_eq]; exact hasDerivAt_dysonEvolution ℏ H.continuous_total s
    have hUstar' : HasDerivAt (fun r ↦ star (U r)) (-(star (U s) * pG s)) s := by
      rw [hU_eq]
      exact hasDerivAt_star_dysonEvolution ℏ H.continuous_total H.isSelfAdjoint_total s
    have h1 := (hUstar'.mul (hX_deriv s)).mul hU'
    refine h1.congr_deriv ?_
    simp only [comm, pG, pL]
    noncomm_ring
  have hF'_cont : Continuous fun s ↦ star (U s) * comm (pL s - pG s) (X s) * U s := by
    have hpdiff : Continuous fun s ↦ pL s - pG s :=
      (continuous_schrodingerGenerator ℏ (H.continuous_localTotal A L)).sub
        (continuous_schrodingerGenerator ℏ H.continuous_total)
    have hcomm : Continuous fun s ↦ comm (pL s - pG s) (X s) :=
      (hpdiff.mul hX_cont).sub (hX_cont.mul hpdiff)
    exact ((continuous_star.comp hU_cont).mul hcomm).mul hU_cont
  have hF_ftc : ∫ s in (0 : ℝ)..T, star (U s) * comm (pL s - pG s) (X s) * U s = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      (hF'_cont.intervalIntegrable 0 T)
  have hF'_bound : ∀ s ∈ Icc 0 T,
      ‖star (U s) * comm (pL s - pG s) (X s) * U s‖ ≤
        (1 / ℏ) * ∑ e ∈ boundaryEdges, phi e (T - s) := by
    intro s hs
    rw [CStarRing.norm_mul_mem_unitary _ (hU_unit s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hU_unit s))]
    have hdiffH : H.localTotal A L s - H.total s = -∑ e ∈ boundaryEdges, H.edgeOp e s := by
      have htot := Finset.sum_filter_add_sum_filter_not G.edgeFinset
        (fun e : Sym2 V ↦ e.toFinset ⊆ graphBall G L A) (fun e ↦ H.edgeOp e s)
      have hloc_eq : LocalHamiltonian.localEdges G A L =
          G.edgeFinset.filter fun e ↦ e.toFinset ⊆ graphBall G L A := by
        ext e; simp [LocalHamiltonian.mem_localEdges_iff]
      rw [H.localTotal_eq_sum, H.total_eq_sum, hloc_eq, ← htot]
      simp only [boundaryEdges]
      abel
    have hpdiff : pL s - pG s = (Complex.I / (ℏ : ℂ)) • ∑ e ∈ boundaryEdges, H.edgeOp e s := by
      calc
        pL s - pG s = (-(Complex.I / (ℏ : ℂ))) • (H.localTotal A L s - H.total s) := by
          simp only [pL, pG, schrodingerGenerator_eq, smul_sub]
        _ = (Complex.I / (ℏ : ℂ)) • ∑ e ∈ boundaryEdges, H.edgeOp e s := by
          rw [hdiffH, smul_neg, neg_smul, neg_neg]
    rw [hpdiff]
    have hsmul_comm :
        comm ((Complex.I / (ℏ : ℂ)) • ∑ e ∈ boundaryEdges, H.edgeOp e s) (X s) =
          (Complex.I / (ℏ : ℂ)) • comm (∑ e ∈ boundaryEdges, H.edgeOp e s) (X s) := by
      simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [hsmul_comm, norm_smul, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hℏ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [comm_sum_left]
    calc
      ‖∑ e ∈ boundaryEdges, comm (H.edgeOp e s) (X s)‖
        ≤ ∑ e ∈ boundaryEdges, ‖comm (H.edgeOp e s) (X s)‖ := norm_sum_le _ _
      _ ≤ ∑ e ∈ boundaryEdges, ‖comm (hbar e) (X s)‖ :=
        Finset.sum_le_sum fun e he ↦ hcomm_edge_le (Finset.mem_filter.mp he).1 s hs (X s)
      _ = ∑ e ∈ boundaryEdges, phi e (T - s) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hrev : comm (hbar e) (X s) = -comm (X s) (hbar e) := by simp only [comm]; abel
        have hTs : T - (T - s) = s := by ring
        simp only [phi, hTs, hrev, norm_neg]
  have hLHS_le_int :
      ‖star (U T) * Oemb * U T - star (Vloc T) * Oemb * Vloc T‖ ≤
        (1 / ℏ) * ∑ e₀ ∈ boundaryEdges, ∫ t in (0 : ℝ)..T, phi e₀ t := by
    have hFT : F T = star (U T) * Oemb * U T := by simp [F, hX_T]
    have hF0 : F 0 = star (Vloc T) * Oemb * Vloc T := by
      simp [F, U, hX_0]
    rw [← hFT, ← hF0, ← hF_ftc]
    have hcont_rhs : Continuous fun s ↦ (1 / ℏ) * ∑ e ∈ boundaryEdges, phi e (T - s) :=
      continuous_const.mul (continuous_finset_sum_lr _ fun e _ ↦
        (hphi_cont e).comp (continuous_const.sub continuous_id))
    have hint1 : ‖∫ s in (0 : ℝ)..T, star (U s) * comm (pL s - pG s) (X s) * U s‖ ≤
        ∫ s in (0 : ℝ)..T, (1 / ℏ) * ∑ e ∈ boundaryEdges, phi e (T - s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hT ?_
        (hcont_rhs.intervalIntegrable 0 T)
      exact MeasureTheory.ae_of_all _ fun s hs ↦ hF'_bound s ⟨le_of_lt hs.1, hs.2⟩
    refine hint1.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_lr]
    · exact congrArg ((1 / ℏ) * ·) (Finset.sum_congr rfl fun e _ ↦ by
        have hsub := intervalIntegral.integral_comp_sub_left (f := phi e) (a := 0) (b := T) T
        rw [sub_self, sub_zero] at hsub
        exact hsub)
    · intro e _
      exact ((hphi_cont e).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 T
  -- Step 7: Plug the `N`-th Neumann bound into `hLHS_le_int` and let `N → ∞`.
  refine hLHS_le_int.trans (lieb_robinson_tail_limit G.edgeFinset boundaryEdges
    (Finset.filter_subset _ _) phi iterB hℏ hT hc_nn hD_pos
    (Nat.cast_nonneg A.card) (norm_nonneg O_A)
    (by have h2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
        rw [div_le_one hD_pos]; simp only [D]; linarith)
    (by simp only [D, c]; ring) (by simp only [Mphi, c]; ring) hphi_cont hiterB_nn
    (fun N _ he₀ t ht ↦ hneumann N he₀ t ht)
    (fun k hklt e₀ he₀ ↦ by
      obtain ⟨he₀G, hnot⟩ := Finset.mem_filter.mp he₀
      exact hiterB_vanish k e₀ he₀G fun v hv a ha ↦
        lt_of_lt_of_le (by exact_mod_cast hklt)
          (le_edist_of_not_subset_graphBall G he₀G hnot hv ha))
    hiterB_sum)

/-- Stirling comparison lemma: for every `L ≥ 1` and every `x ≥ 0`,
`min 2 (∑_{m ≥ L + 1} x^m / m!) ≤ √(2 / (π L)) * (e x / L)^L`. -/
theorem poisson_tail_min_two_le_stirling {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    min (2 : ℝ) (∑' m : ℕ, if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0) ≤
      Real.sqrt (2 / (Real.pi * (L : ℝ))) * (Real.exp 1 * x / (L : ℝ)) ^ L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  by_cases hsmall : x ≤ (2 / 3 : ℝ) * ((L : ℝ) + 1)
  · refine (min_le_right _ _).trans ?_
    -- Reindex `m = L + 1 + r` and dominate by a geometric series of ratio `2/3`.
    have hshift :
        (∑' m : ℕ, if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0) =
          ∑' r : ℕ, x ^ (L + 1 + r) / (((L + 1 + r)! : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun r : ℕ ↦ L + 1 + r) := fun _ _ h ↦ by dsimp at h; omega
      have htsum := hinj.tsum_eq (f := fun m : ℕ ↦ if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0)
        fun m hm ↦ by
          have hge : L + 1 ≤ m := by
            by_contra hlt
            exact hm (by simp [hlt])
          exact ⟨m - (L + 1), by dsimp; omega⟩
      rw [← htsum]
      refine tsum_congr fun r ↦ ?_
      simp
    rw [hshift]
    have hterm_le : ∀ r : ℕ,
        x ^ (L + 1 + r) / (((L + 1 + r)! : ℕ) : ℝ) ≤
          (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) * (2 / 3 : ℝ) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep : x / ((L + 1 + r + 1 : ℕ) : ℝ) ≤ 2 / 3 := by
          have hden : (0 : ℝ) < (L + 1 + r + 1 : ℕ) := by positivity
          rw [div_le_iff₀ hden]
          have hge : (L : ℝ) + 1 ≤ ((L + 1 + r + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith
        have hrew : x ^ (L + 1 + (r + 1)) / (((L + 1 + (r + 1))! : ℕ) : ℝ) =
            (x ^ (L + 1 + r) / (((L + 1 + r)! : ℕ) : ℝ)) *
              (x / ((L + 1 + r + 1 : ℕ) : ℝ)) := by
          have hadd : L + 1 + (r + 1) = (L + 1 + r) + 1 := by omega
          rw [hadd, pow_succ, Nat.factorial_succ]
          push_cast
          field_simp
        rw [hrew, pow_succ]
        calc
          (x ^ (L + 1 + r) / (((L + 1 + r)! : ℕ) : ℝ)) * (x / ((L + 1 + r + 1 : ℕ) : ℝ))
            ≤ ((x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) * (2 / 3 : ℝ) ^ r) * (2 / 3 : ℝ) :=
              mul_le_mul ih hstep (by positivity) (by positivity)
          _ = (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) * ((2 / 3 : ℝ) ^ r * (2 / 3 : ℝ)) := by ring
    have hsum_geom : Summable fun r : ℕ ↦ (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) * (2 / 3 : ℝ) ^ r :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_lhs : Summable fun r : ℕ ↦ x ^ (L + 1 + r) / (((L + 1 + r)! : ℕ) : ℝ) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsum_geom
    have hle1 : (∑' r : ℕ, x ^ (L + 1 + r) / (((L + 1 + r)! : ℕ) : ℝ)) ≤
        3 * (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) := by
      calc
        (∑' r : ℕ, x ^ (L + 1 + r) / (((L + 1 + r)! : ℕ) : ℝ))
          ≤ ∑' r : ℕ, (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) * (2 / 3 : ℝ) ^ r :=
            hsum_lhs.tsum_le_tsum hterm_le hsum_geom
        _ = (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) * ∑' r : ℕ, (2 / 3 : ℝ) ^ r := tsum_mul_left
        _ = (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) * (1 - 2 / 3)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 3 * (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) := by norm_num; ring
    have hle2 : 3 * (x ^ (L + 1) / (((L + 1)! : ℕ) : ℝ)) ≤ 2 * (x ^ L / (L ! : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hratio : 3 * (x / ((L : ℝ) + 1)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      calc
        3 * (x ^ L * x / (((L : ℝ) + 1) * (L ! : ℝ)))
          = (3 * (x / ((L : ℝ) + 1))) * (x ^ L / (L ! : ℝ)) := by field_simp
        _ ≤ 2 * (x ^ L / (L ! : ℝ)) := mul_le_mul_of_nonneg_right hratio (by positivity)
    have hstir := Stirling.le_factorial_stirling L
    have hstir_pos : 0 < Real.sqrt (2 * Real.pi * (L : ℝ)) * ((L : ℝ) / Real.exp 1) ^ L := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hle3 : 2 * (x ^ L / (L ! : ℝ)) ≤
        Real.sqrt (2 / (Real.pi * (L : ℝ))) * (Real.exp 1 * x / (L : ℝ)) ^ L := by
      have hdiv : x ^ L / (L ! : ℝ) ≤
          x ^ L / (Real.sqrt (2 * Real.pi * (L : ℝ)) * ((L : ℝ) / Real.exp 1) ^ L) :=
        div_le_div_of_nonneg_left (pow_nonneg hx L) hstir_pos hstir
      have hsimp :
          2 * (x ^ L / (Real.sqrt (2 * Real.pi * (L : ℝ)) * ((L : ℝ) / Real.exp 1) ^ L)) =
            Real.sqrt (2 / (Real.pi * (L : ℝ))) * (Real.exp 1 * x / (L : ℝ)) ^ L := by
        have hsqrt_eq : 2 / Real.sqrt (2 * Real.pi * (L : ℝ)) =
            Real.sqrt (2 / (Real.pi * (L : ℝ))) := by
          have hpi : 0 < Real.pi := Real.pi_pos
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_div (by norm_num)]
          congr 1
          field_simp
          norm_num
        have hpow_eq : x ^ L / ((L : ℝ) / Real.exp 1) ^ L = (Real.exp 1 * x / (L : ℝ)) ^ L := by
          rw [← div_pow, div_div_eq_mul_div, mul_comm]
        calc
          2 * (x ^ L / (Real.sqrt (2 * Real.pi * (L : ℝ)) * ((L : ℝ) / Real.exp 1) ^ L))
            = (2 / Real.sqrt (2 * Real.pi * (L : ℝ))) * (x ^ L / ((L : ℝ) / Real.exp 1) ^ L) := by
              ring
          _ = Real.sqrt (2 / (Real.pi * (L : ℝ))) * (Real.exp 1 * x / (L : ℝ)) ^ L := by
              rw [hsqrt_eq, hpow_eq]
      rw [← hsimp]
      exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    exact (hle1.trans hle2).trans hle3
  · push Not at hsmall
    refine (min_le_left _ _).trans ?_
    have hexp_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hbase_nn : 0 ≤ Real.exp 1 * x / (L : ℝ) := by positivity
    rw [← sq_le_sq₀ (by norm_num) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      ← pow_mul]
    have hden_pos : 0 < Real.pi * (L : ℝ) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have hgoal : 2 * Real.pi * (L : ℝ) ≤ (Real.exp 1 * x / (L : ℝ)) ^ (L * 2) := by
      have h8 : 2 * Real.pi * (L : ℝ) ≤ 8 * (L : ℝ) := by nlinarith
      refine h8.trans ?_
      match L, hL with
      | 1, _ =>
        simp only [Nat.cast_one, div_one, mul_one, one_mul]
        have hx1 : (4 / 3 : ℝ) < x := by linarith
        have h1 : (3.6 : ℝ) < Real.exp 1 * x := by nlinarith
        nlinarith
      | 2, _ =>
        simp only [Nat.cast_ofNat]
        have hx2 : (2 : ℝ) < x := by linarith
        have h1 : (2.7 : ℝ) < Real.exp 1 * x / 2 := by nlinarith
        have h2 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1 * x / 2) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) (le_of_lt h1) 4
        norm_num at h2 ⊢
        linarith
      | L' + 3, _ =>
        have hL3 : 3 ≤ L' + 3 := by omega
        have hbase_gt : (1.8 : ℝ) < Real.exp 1 * x / ((L' + 3 : ℕ) : ℝ) := by
          rw [lt_div_iff₀ (by positivity)]
          have h1 : (2 / 3 : ℝ) * (((L' + 3 : ℕ) : ℝ) + 1) < x := hsmall
          have h2 : (2 / 3 : ℝ) * ((L' + 3 : ℕ) : ℝ) < x := by linarith
          nlinarith
        have hsq_gt : (3 : ℝ) ≤ (Real.exp 1 * x / ((L' + 3 : ℕ) : ℝ)) ^ 2 := by nlinarith
        have hpow_ge : (3 : ℝ) ^ (L' + 3) ≤
            (Real.exp 1 * x / ((L' + 3 : ℕ) : ℝ)) ^ ((L' + 3) * 2) := by
          rw [mul_comm (L' + 3) 2, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) hsq_gt (L' + 3)
        have h8_le : ∀ n : ℕ, 3 ≤ n → 8 * (n : ℝ) ≤ (3 : ℝ) ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ihm =>
            have h3m : (8 : ℝ) ≤ (3 : ℝ) ^ m := by
              have : (8 : ℝ) ≤ 8 * (m : ℝ) := by
                have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
                linarith
              exact this.trans ihm
            push_cast
            rw [pow_succ]
            linarith
        exact (h8_le (L' + 3) hL3).trans hpow_ge
    linarith

/-- **Repaired Lieb-Robinson bound** (Section 3, eqs. (9)–(10), `main.tex:161-169`):
Unconditionally for all `L ≥ 1`, `Δ ≥ 2`, `T ≥ 0`, `g ≥ 0`, `ℏ > 0`, and nonempty `A`,
`‖U†(T) O_A U(T) - V_A†(T) O_A V_A(T)‖ ≤ epsilonLR ℏ g T Δ L A.card ‖O_A‖`. -/
theorem lieb_robinson_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalHamiltonian G) {ℏ g T : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hnorm : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {A : Finset V} (hA : A.Nonempty) {L : ℕ} (hL : 1 ≤ L) (O_A : QubitOp A) :
    ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T -
        star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖ ≤
      epsilonLR ℏ g T Δ L A.card ‖O_A‖ := by
  have hU : H.globalEvolution ℏ T ∈ unitary (QubitOp V) := by
    rw [H.globalEvolution_eq]
    exact dysonEvolution_mem_unitary ℏ H.continuous_total H.isSelfAdjoint_total T
  have hV : H.localEvolution ℏ A L T ∈ unitary (QubitOp V) := by
    rw [H.localEvolution_eq]
    exact dysonEvolution_mem_unitary ℏ (H.continuous_localTotal A L)
      (H.isSelfAdjoint_localTotal A L) T
  have htriv :
      ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T -
          star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖ ≤
        (A.card : ℝ) * ‖O_A‖ * 2 := by
    have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
    calc
      ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T -
          star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖
        ≤ ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T‖ +
          ‖star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖ :=
          norm_sub_le _ _
      _ = ‖O_A‖ + ‖O_A‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ hU,
          CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU), norm_embedOp,
          CStarRing.norm_mul_mem_unitary _ hV,
          CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hV), norm_embedOp]
      _ = 1 * ‖O_A‖ * 2 := by ring
      _ ≤ (A.card : ℝ) * ‖O_A‖ * 2 := by gcongr
  have hpois := lieb_robinson_poisson_bound hΔ2 hΔ H hℏ hg hT hnorm A L O_A
  set x : ℝ := 4 * g * ((Δ : ℝ) - 1) * T / ℏ
  have hx_nn : 0 ≤ x := by
    have h2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
    have hΔ1 : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by linarith
    positivity
  have hmin :
      ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T -
          star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖ ≤
        (A.card : ℝ) * ‖O_A‖ *
          min 2 (∑' m : ℕ, if L + 1 ≤ m then x ^ m / (m ! : ℝ) else 0) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min htriv hpois
  have hstir := poisson_tail_min_two_le_stirling hL hx_nn
  calc
    ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T -
        star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖
      ≤ (A.card : ℝ) * ‖O_A‖ *
          (Real.sqrt (2 / (Real.pi * (L : ℝ))) * (Real.exp 1 * x / (L : ℝ)) ^ L) :=
        hmin.trans (mul_le_mul_of_nonneg_left hstir (by positivity))
    _ = epsilonLR ℏ g T Δ L A.card ‖O_A‖ := by
      simp only [epsilonLR, x]
      have harg : Real.exp 1 * (4 * g * ((Δ : ℝ) - 1) * T / ℏ) / (L : ℝ) =
          4 * Real.exp 1 * g * ((Δ : ℝ) - 1) * T / (ℏ * (L : ℝ)) := by ring
      rw [harg]
      ring

/-- Exponential form of `lieb_robinson_bound`, matching eq. (10) (`main.tex:167`) with the
repaired Stirling constant `4 e g (Δ - 1) / ℏ`. -/
theorem lieb_robinson_bound_exp {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalHamiltonian G) {ℏ g T : ℝ} (hℏ : 0 < ℏ) (hg : 0 < g) (hT : 0 < T)
    (hnorm : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {A : Finset V} (hA : A.Nonempty) {L : ℕ} (hL : 1 ≤ L) (O_A : QubitOp A) :
    ‖star (H.globalEvolution ℏ T) * embedOp A O_A * H.globalEvolution ℏ T -
        star (H.localEvolution ℏ A L T) * embedOp A O_A * H.localEvolution ℏ A L T‖ ≤
      Real.sqrt (2 / Real.pi) * (A.card : ℝ) * ‖O_A‖ *
        Real.exp (-(L : ℝ) * (Real.log (L : ℝ) - Real.log T -
          Real.log (4 * Real.exp 1 * g * ((Δ : ℝ) - 1) / ℏ)) -
          (1 / 2 : ℝ) * Real.log (L : ℝ)) := by
  rw [← epsilonLR_eq_exp hℏ hg hT hΔ2 hL]
  exact lieb_robinson_bound hΔ2 hΔ H hℏ (le_of_lt hg) (le_of_lt hT) hnorm hA hL O_A

/-- Single-site Lieb-Robinson bound for `embedSingle v (O v)`. -/
theorem lieb_robinson_single_site {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalHamiltonian G) {ℏ g T : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hnorm : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    (v : V) {L : ℕ} (hL : 1 ≤ L) (Ov : SingleQubitOp) :
    ‖star (H.globalEvolution ℏ T) * embedSingle v Ov * H.globalEvolution ℏ T -
        star (H.localEvolution ℏ {v} L T) * embedSingle v Ov * H.localEvolution ℏ {v} L T‖ ≤
      epsilonLR ℏ g T Δ L 1 ‖Ov‖ := by
  let Ov' : QubitOp ({v} : Finset V) := embedSingle ⟨v, Finset.mem_singleton_self v⟩ Ov
  have hOv'_eq : embedOp {v} Ov' = embedSingle v Ov :=
    embedOp_embedSingle {v} ⟨v, Finset.mem_singleton_self v⟩ Ov
  have hb := lieb_robinson_bound hΔ2 hΔ H hℏ hg hT hnorm (Finset.singleton_nonempty v) hL Ov'
  simpa only [Finset.card_singleton, hOv'_eq, Ov', norm_embedSingle] using hb

/-- **Telescoping global-to-local product error (`main.tex:104`)**:
Replacing each global Heisenberg single-qubit factor `U†(T) O_v U(T)` in the tensor product
`U†(T) (⨂_v O_v) U(T)` with its lightcone-localized version `V_v†(T) O_v V_v(T)` along any
ordering `l` of `V` incurs operator-norm error at most `n * ε^{(LR)}(L, T)` when `‖O_v‖ ≤ 1`. -/
theorem global_to_local_product_error {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalHamiltonian G) {ℏ g T : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hnorm : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {L : ℕ} (hL : 1 ≤ L) (O : V → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1)
    (l : List V) (hl : l.Nodup) (hmem : ∀ v : V, v ∈ l) :
    ‖star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T -
        (l.map fun v ↦ star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) *
          H.localEvolution ℏ {v} L T).prod‖ ≤
      (Fintype.card V : ℝ) * epsilonLR ℏ g T Δ L 1 1 := by
  have hU : H.globalEvolution ℏ T ∈ unitary (QubitOp V) := by
    rw [H.globalEvolution_eq]
    exact dysonEvolution_mem_unitary ℏ H.continuous_total H.isSelfAdjoint_total T
  -- Telescope `U† (∏_v O_v) U = ∏_v (U† O_v U)`.
  have hconj_prod : ∀ (xs : List V),
      star (H.globalEvolution ℏ T) * (xs.map fun v ↦ embedSingle v (O v)).prod *
          H.globalEvolution ℏ T =
        (xs.map fun v ↦ star (H.globalEvolution ℏ T) * embedSingle v (O v) *
          H.globalEvolution ℏ T).prod := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one, Unitary.star_mul_self_of_mem hU]
    | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← ih]
      simp only [mul_assoc]
      rw [← mul_assoc (H.globalEvolution ℏ T) (star (H.globalEvolution ℏ T)),
        Unitary.mul_star_self_of_mem hU, one_mul]
  rw [tensorObservable_eq_list_prod O l hl hmem, hconj_prod l]
  have ha : ∀ v ∈ l,
      ‖star (H.globalEvolution ℏ T) * embedSingle v (O v) * H.globalEvolution ℏ T‖ ≤ 1 := by
    intro v _
    rw [CStarRing.norm_mul_mem_unitary _ hU,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU), norm_embedSingle]
    exact hO v
  have hb : ∀ v ∈ l,
      ‖star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) *
          H.localEvolution ℏ {v} L T‖ ≤ 1 := by
    intro v _
    have hVv : H.localEvolution ℏ {v} L T ∈ unitary (QubitOp V) := by
      rw [H.localEvolution_eq]
      exact dysonEvolution_mem_unitary ℏ (H.continuous_localTotal {v} L)
        (H.isSelfAdjoint_localTotal {v} L) T
    rw [CStarRing.norm_mul_mem_unitary _ hVv,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hVv), norm_embedSingle]
    exact hO v
  have htel := norm_list_prod_sub_le l
    (fun v ↦ star (H.globalEvolution ℏ T) * embedSingle v (O v) * H.globalEvolution ℏ T)
    (fun v ↦ star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) *
      H.localEvolution ℏ {v} L T) ha hb
  have hsum_le :
      (l.map fun v ↦
        ‖star (H.globalEvolution ℏ T) * embedSingle v (O v) * H.globalEvolution ℏ T -
          star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) *
            H.localEvolution ℏ {v} L T‖).sum ≤
        (l.length : ℝ) * epsilonLR ℏ g T Δ L 1 1 := by
    have hconst : (l.length : ℝ) * epsilonLR ℏ g T Δ L 1 1 =
        (l.map fun _ ↦ epsilonLR ℏ g T Δ L 1 1).sum := by
      simp [List.sum_replicate, nsmul_eq_mul]
    rw [hconst]
    have hpt : ∀ v ∈ l,
        ‖star (H.globalEvolution ℏ T) * embedSingle v (O v) * H.globalEvolution ℏ T -
          star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) *
            H.localEvolution ℏ {v} L T‖ ≤ epsilonLR ℏ g T Δ L 1 1 := by
      intro v _
      have h1 := lieb_robinson_single_site hΔ2 hΔ H hℏ hg hT hnorm v hL (O v)
      have hmono : epsilonLR ℏ g T Δ L 1 ‖O v‖ ≤ epsilonLR ℏ g T Δ L 1 1 := by
        simp only [epsilonLR]
        have hΔ1 : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
          linarith
        have hOv := hO v
        gcongr
      exact h1.trans hmono
    clear hconst htel ha hb hconj_prod hl hmem
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hpt v (by simp))
        (ih fun w hw ↦ hpt w (List.mem_cons_of_mem _ hw))
  have hlen : l.length = Fintype.card V := by
    have hto : l.toFinset = Finset.univ := by ext v; simp [hmem v]
    rw [← List.toFinset_card_of_nodup hl, hto, Finset.card_univ]
  rw [hlen] at hsum_le
  exact htel.trans hsum_le

end LiebRobinsonProof

end Papers.arxiv_2301_11420
