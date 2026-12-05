module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding
   Algorithm", arXiv:2310.12629, https://arxiv.org/abs/2310.12629. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12629.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Carr–Vempala Existence, Primal–Dual LP Duality, and Proposition 1 (`arXiv:2310.12629`)

Formalizes the linear programming structure of metarounding from Section 2 (`main.tex:465–466`)
and Section 4.1 (`main.tex:701–850`) of Mitsuboshi, Hatano, and Takimoto (`arXiv:2310.12629`)
under standard Lean axioms, reusing `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`.

## Main results

- `primalFeasible_iff_farkas`: Farkas characterization of feasibility of Problem (`eq:main-primal`).
- `exists_alphaMetarounding_of_relaxApprox`: Carr–Vempala existence theorem (`main.tex:465–466`),
  showing every relax-based $\alpha$-approximation algorithm yields an $\alpha$-metarounding
  distribution for every $x \in \mathrm{relax}(\mathcal{C})$.
- `primal_dual_weak_duality`, `exists_primalOptimal`, `exists_dualOptimal_eq_primalOptimal`:
  strong LP duality and attainment between Problems (`eq:main-primal`) and (`eq:main-dual`).
- `dualFeasible_le_dualBoundM_of_all_pos`, `proposition1_of_all_pos`, `proposition1_of_zero_one`:
  Proposition 1 (`prop:variable-bound`, `main.tex:764–770`) when all $x_i > 0$ or
  $\mathcal{C} \subseteq \{0, 1\}^n$.
- `proposition1_counterexample_nat`: counterexample showing Proposition 1 with bound $M$ fails for
  general $\mathcal{C} \subseteq \mathbb{N}^n$ when $D_\infty > 1$ and some $x_i = 0$.
- `proposition1_repaired_nat`: sharp repair for general $\mathcal{C} \subseteq \mathbb{N}^n$ with
  bound $\max(1, D_\infty) \cdot M$.
-/

public section

namespace Papers.arxiv_2310_12629

open scoped Matrix

/-! ### Farkas Characterization and Carr–Vempala Existence (`main.tex:465–466`) -/

/-- Farkas characterization of feasibility of Problem (`eq:main-primal`, `main.tex:703–712`),
proved via `Matrix.exists_nonneg_mulVec_eq_iff` from `CslibFrontier`. -/
public theorem primalFeasible_iff_farkas {n : ℕ} (C : Finset (Fin n → ℝ)) (x : Fin n → ℝ)
    (β : ℝ) :
    (∃ lam : C → ℝ, IsPrimalFeasible C x β lam) ↔
      ∀ (γ : ℝ) (ℓ : Fin n → ℝ), (∀ i, 0 ≤ ℓ i) → (∀ c ∈ C, γ ≤ ℓ ⬝ᵥ c) →
        γ ≤ β * (ℓ ⬝ᵥ x) := by
  classical
  let A : Matrix (Unit ⊕ Fin n) (C ⊕ Fin n) ℝ := Matrix.of fun r k =>
    match r, k with
    | Sum.inl (), Sum.inl _ => 1
    | Sum.inl (), Sum.inr _ => 0
    | Sum.inr i, Sum.inl c => c.1 i
    | Sum.inr i, Sum.inr j => if i = j then 1 else 0
  let b : (Unit ⊕ Fin n) → ℝ := fun r =>
    match r with
    | Sum.inl () => 1
    | Sum.inr i => β * x i
  have hfeq : (∃ lam : C → ℝ, IsPrimalFeasible C x β lam) ↔
      ∃ z : (C ⊕ Fin n) → ℝ, 0 ≤ z ∧ A *ᵥ z = b := by
    constructor
    · rintro ⟨lam, hlam, hcoord⟩
      let z : (C ⊕ Fin n) → ℝ := Sum.elim lam (fun i => β * x i - expectedComb C lam i)
      refine ⟨z, ?_, ?_⟩
      · intro k
        rcases k with c | i
        · exact hlam.1 c
        · exact sub_nonneg.mpr (hcoord i)
      · ext r
        rcases r with ⟨⟩ | i
        · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, z, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
          exact hlam.2
        · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, z, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          have hsum : ∑ c : C, c.1 i * lam c = expectedComb C lam i := by
            simp only [expectedComb_apply]
            refine Finset.sum_congr rfl fun c _ => mul_comm _ _
          rw [hsum]
          ring
    · rintro ⟨z, hz_nn, hAz⟩
      let lam : C → ℝ := fun c => z (Sum.inl c)
      refine ⟨lam, ⟨fun c => hz_nn (Sum.inl c), ?_⟩, fun i => ?_⟩
      · have h0 := congr_fun hAz (Sum.inl ())
        simpa only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
          one_mul, zero_mul, Finset.sum_const_zero, add_zero] using h0
      · have hi := congr_fun hAz (Sum.inr i)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
        have hsum : ∑ c : C, c.1 i * z (Sum.inl c) = expectedComb C lam i := by
          simp only [expectedComb_apply, lam]
          refine Finset.sum_congr rfl fun c _ => mul_comm _ _
        have hs : 0 ≤ z (Sum.inr i) := hz_nn (Sum.inr i)
        linarith
  rw [hfeq, Matrix.exists_nonneg_mulVec_eq_iff A b]
  constructor
  · intro h γ ℓ hℓ hC
    let y : (Unit ⊕ Fin n) → ℝ := Sum.elim (fun _ => -γ) ℓ
    have hyA : 0 ≤ y ᵥ* A := by
      intro k
      rcases k with c | j
      · change 0 ≤ ∑ r : Unit ⊕ Fin n, y r * A r (Sum.inl c)
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, y, A, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, mul_one]
        have hc := hC c.1 c.2
        have hdot : ∑ i : Fin n, ℓ i * c.1 i = ℓ ⬝ᵥ c.1 := rfl
        linarith
      · change 0 ≤ ∑ r : Unit ⊕ Fin n, y r * A r (Sum.inr j)
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, y, A, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        exact hℓ j
    have hyb := h y hyA
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, y, b, Sum.elim_inl,
      Sum.elim_inr] at hyb
    have hdot : ∑ i : Fin n, ℓ i * (β * x i) = β * (ℓ ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  · intro h y hyA
    let γ : ℝ := -y (Sum.inl ())
    let ℓ : Fin n → ℝ := fun i => y (Sum.inr i)
    have hℓ : ∀ i, 0 ≤ ℓ i := fun j => by
      have hj : (0 : ℝ) ≤ (y ᵥ* A) (Sum.inr j) := hyA (Sum.inr j)
      simpa only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A,
        Matrix.of_apply, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] using hj
    have hC : ∀ c ∈ C, γ ≤ ℓ ⬝ᵥ c := fun c hc => by
      have hkc : (0 : ℝ) ≤ (y ᵥ* A) (Sum.inl ⟨c, hc⟩) := hyA (Sum.inl ⟨c, hc⟩)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A,
        Matrix.of_apply, mul_one] at hkc
      have hdot : ∑ i : Fin n, y (Sum.inr i) * c i = ℓ ⬝ᵥ c := rfl
      have hdef : (default : Unit) = () := rfl
      rw [hdef] at hkc
      simp only [γ]
      linarith
    have hle := h γ ℓ hℓ hC
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, b]
    have hdot : ∑ i : Fin n, y (Sum.inr i) * (β * x i) = β * (ℓ ⬝ᵥ x) := by
      simp only [dotProduct, ℓ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only [γ] at hle
    linarith

/-- Carr–Vempala existence theorem (`main.tex:465–466`): the existence of a relax-based
`α`-approximation algorithm `B` for `(C, relaxC)` implies the existence of an `α`-metarounding
distribution for every `x ∈ relaxC`. -/
public theorem exists_alphaMetarounding_of_relaxApprox {n : ℕ} {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    {x : Fin n → ℝ} (hx : x ∈ relaxC) :
    ∃ lam : C → ℝ, IsAlphaMetaroundingDist C α x lam := by
  have hfeas : ∃ lam : C → ℝ, IsPrimalFeasible C x α lam := by
    rw [primalFeasible_iff_farkas]
    intro γ ℓ hℓ hC
    have hmem : B ℓ ∈ C := hB.mem_comb hℓ
    have h1 : γ ≤ ℓ ⬝ᵥ B ℓ := hC (B ℓ) hmem
    have h2 : B ℓ ⬝ᵥ ℓ ≤ α * (x ⬝ᵥ ℓ) := hB.dotProduct_le hℓ hx
    rw [dotProduct_comm ℓ (B ℓ)] at h1
    rw [dotProduct_comm ℓ x]
    linarith
  obtain ⟨lam, hlam⟩ := hfeas
  exact ⟨lam, isAlphaMetaroundingDist_iff_coord.mpr hlam⟩

/-! ### Primal–Dual Weak and Strong LP Duality (`eq:main-primal`, `eq:main-dual`) -/

/-- Weak LP duality between Problems (`eq:main-primal`) and (`eq:main-dual`): every dual feasible
`γ` is at most every primal feasible `β`. -/
public theorem primal_dual_weak_duality {n : ℕ} {C : Finset (Fin n → ℝ)} {x : Fin n → ℝ}
    {β γ : ℝ} {lam : C → ℝ} {ℓ : Fin n → ℝ}
    (hp : IsPrimalFeasible C x β lam) (hd : IsDualFeasible C x γ ℓ) :
    γ ≤ β := by
  have h1 : γ ≤ ℓ ⬝ᵥ expectedComb C lam := by
    rw [dotProduct_expectedComb]
    calc
      γ = (∑ c : C, lam c) * γ := by rw [hp.1.2, one_mul]
      _ = ∑ c : C, lam c * γ := Finset.sum_mul _ _ _
      _ ≤ ∑ c : C, lam c * (ℓ ⬝ᵥ c.1) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hd.1 c.1 c.2) (hp.1.1 c)
  have h2 : ℓ ⬝ᵥ expectedComb C lam ≤ β := by
    calc
      ℓ ⬝ᵥ expectedComb C lam = ∑ i : Fin n, ℓ i * expectedComb C lam i := rfl
      _ ≤ ∑ i : Fin n, ℓ i * (β * x i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp.2 i) (hd.2.2 i)
      _ = β * (ℓ ⬝ᵥ x) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = β := by rw [hd.2.1, mul_one]
  linarith

/-- Attainment of an optimal solution `(βStar, lamStar)` to Problem (`eq:main-primal`) whenever
it is feasible, `C ⊂ ℝ≥0^n`, `x ≥ 0`, and `x` has at least one positive entry. -/
public theorem exists_primalOptimal {n : ℕ} {C : Finset (Fin n → ℝ)} {x : Fin n → ℝ}
    (hC_nn : ∀ c ∈ C, ∀ i, 0 ≤ c i) (hx_nn : ∀ i, 0 ≤ x i) (hx_pos : ∃ i₀, 0 < x i₀)
    (hfeas : ∃ β₀ lam₀, IsPrimalFeasible C x β₀ lam₀) :
    ∃ βStar lamStar, IsPrimalOptimal C x βStar lamStar := by
  classical
  obtain ⟨i₀, hi₀⟩ := hx_pos
  let P : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ 0)
  have hP_ne : P.Nonempty := ⟨i₀, by simp [P, ne_of_gt hi₀]⟩
  let K : Set (C → ℝ) :=
    {lam | lam ∈ probSimplex C ∧ ∀ i : Fin n, x i = 0 → expectedComb C lam i = 0}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (probSimplex C) := (isCompact_probSimplex C).isClosed
    have h2 : IsClosed {lam : C → ℝ | ∀ i : Fin n, x i = 0 → expectedComb C lam i = 0} := by
      have heq : {lam : C → ℝ | ∀ i : Fin n, x i = 0 → expectedComb C lam i = 0} =
          ⋂ i : Fin n, ⋂ (_ : x i = 0), {lam : C → ℝ | expectedComb C lam i = 0} := by
        ext lam; simp
      rw [heq]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
      have hcont : Continuous (fun lam : C → ℝ => expectedComb C lam i) := by
        simp only [expectedComb_apply]
        fun_prop
      exact isClosed_eq hcont continuous_const
    exact h1.inter h2
  have hK_compact : IsCompact K :=
    (isCompact_probSimplex C).of_isClosed_subset hK_closed (fun _ h => h.1)
  have hfeas_mem_K : ∀ β lam, IsPrimalFeasible C x β lam → lam ∈ K := by
    intro β lam hp
    refine ⟨hp.1, fun i hxi => ?_⟩
    have hle : expectedComb C lam i ≤ 0 := by simpa [hxi] using hp.2 i
    have hge : 0 ≤ expectedComb C lam i :=
      weightedComb_nonneg hp.1 (fun c j => hC_nn c.1 c.2 j) i
    linarith
  obtain ⟨β₀, lam₀, hfeas₀⟩ := hfeas
  have hK_ne : K.Nonempty := ⟨lam₀, hfeas_mem_K β₀ lam₀ hfeas₀⟩
  let obj : (C → ℝ) → ℝ := fun lam => P.sup' hP_ne (fun i => expectedComb C lam i / x i)
  have hobj_cont : Continuous obj := by
    have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        Continuous (fun lam : C → ℝ => s.sup' hs (fun i => expectedComb C lam i / x i)) := by
      intro s
      refine Finset.induction_on s (fun hs => (Finset.not_nonempty_empty hs).elim) ?_
      intro a s ha ih _
      by_cases hs : s.Nonempty
      · have heq : (fun lam : C → ℝ => (insert a s).sup' (Finset.insert_nonempty a s)
              (fun i => expectedComb C lam i / x i)) =
            (fun lam : C → ℝ =>
              max (expectedComb C lam a / x a)
                (s.sup' hs (fun i => expectedComb C lam i / x i))) := by
          ext lam
          exact Finset.sup'_insert hs _
        rw [heq]
        have ha_cont : Continuous (fun lam : C → ℝ => expectedComb C lam a / x a) := by
          simp only [expectedComb_apply]
          fun_prop
        exact ha_cont.max (ih hs)
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have heq : (fun lam : C → ℝ => (insert a (∅ : Finset (Fin n))).sup'
              (Finset.insert_nonempty a ∅) (fun i => expectedComb C lam i / x i)) =
            (fun lam : C → ℝ => expectedComb C lam a / x a) := by
          ext lam
          exact Finset.sup'_singleton (f := fun i => expectedComb C lam i / x i)
        rw [heq]
        simp only [expectedComb_apply]
        fun_prop
    exact hsup P hP_ne
  obtain ⟨lamStar, hlamStar_K, hlamStar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne hobj_cont.continuousOn
  refine ⟨obj lamStar, lamStar, ⟨hlamStar_K.1, fun i => ?_⟩, fun β' lam' hp' => ?_⟩
  · by_cases hxi : x i = 0
    · rw [hlamStar_K.2 i hxi, hxi, mul_zero]
    · have hiP : i ∈ P := by simp [P, hxi]
      have hxpos_i : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hxi)
      have hle : expectedComb C lamStar i / x i ≤ obj lamStar :=
        Finset.le_sup' (f := fun j => expectedComb C lamStar j / x j) hiP
      exact (div_le_iff₀ hxpos_i).1 hle
  · have hlam'_K : lam' ∈ K := hfeas_mem_K β' lam' hp'
    have hmin : obj lamStar ≤ obj lam' := hlamStar_min hlam'_K
    have hobj'_le : obj lam' ≤ β' := by
      dsimp only [obj]
      rw [Finset.sup'_le_iff]
      intro i hi
      have hxi : x i ≠ 0 := (Finset.mem_filter.1 hi).2
      have hxpos_i : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hxi)
      exact (div_le_iff₀ hxpos_i).2 (hp'.2 i)
    linarith

/-- Strong LP duality and dual attainment for Problems (`eq:main-primal`) and (`eq:main-dual`):
given an optimal primal solution `(βStar, lamStar)` with `∃ i₀, 0 < x i₀`, there exists a dual
optimal solution `(βStar, ℓStar)` achieving the exact same optimal value `βStar`. -/
public theorem exists_dualOptimal_eq_primalOptimal {n : ℕ} {C : Finset (Fin n → ℝ)}
    {x : Fin n → ℝ} {βStar : ℝ} {lamStar : C → ℝ}
    (hx_pos : ∃ i₀, 0 < x i₀) (hopt : IsPrimalOptimal C x βStar lamStar) :
    ∃ ℓStar : Fin n → ℝ, IsDualOptimal C x βStar ℓStar := by
  classical
  -- Encode `ℓ ≥ 0, s ≥ 0, ℓ ⬝ᵥ c - s c = βStar, ℓ ⬝ᵥ x = 1` via Farkas.
  let A : Matrix (C ⊕ Unit) (Fin n ⊕ C) ℝ := Matrix.of fun r k =>
    match r, k with
    | Sum.inl c, Sum.inl i => c.1 i
    | Sum.inl c, Sum.inr c' => if c = c' then -1 else 0
    | Sum.inr (), Sum.inl i => x i
    | Sum.inr (), Sum.inr _ => 0
  let b : (C ⊕ Unit) → ℝ := fun r =>
    match r with
    | Sum.inl _ => βStar
    | Sum.inr () => 1
  have hdual_exists : ∃ z : (Fin n ⊕ C) → ℝ, 0 ≤ z ∧ A *ᵥ z = b := by
    rw [Matrix.exists_nonneg_mulVec_eq_iff A b]
    intro y hyA
    let w : C → ℝ := fun c => -y (Sum.inl c)
    let v : ℝ := y (Sum.inr ())
    have hw_nn : ∀ c : C, 0 ≤ w c := fun c => by
      have hc : (0 : ℝ) ≤ (y ᵥ* A) (Sum.inr c) := hyA (Sum.inr c)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A,
        Matrix.of_apply, mul_zero, add_zero, mul_ite, mul_neg, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hc
      exact hc
    have hcoord : ∀ i : Fin n, ∑ c : C, w c * c.1 i ≤ v * x i := fun i => by
      have hi : (0 : ℝ) ≤ (y ᵥ* A) (Sum.inl i) := hyA (Sum.inl i)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A,
        Matrix.of_apply] at hi
      have hdef : (default : Unit) = () := rfl
      rw [hdef] at hi
      have hneg : ∑ c : C, y (Sum.inl c) * c.1 i = -(∑ c : C, w c * c.1 i) := by
        simp only [w, neg_mul, Finset.sum_neg_distrib, neg_neg]
      linarith
    have hyb_eq : y ⬝ᵥ b = v - βStar * (∑ c : C, w c) := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, b, mul_one]
      have hneg : ∑ c : C, y (Sum.inl c) * βStar = -(βStar * ∑ c : C, w c) := by
        simp only [w, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      linarith
    rw [hyb_eq]
    by_cases hS : ∑ c : C, w c = 0
    · rw [hS, mul_zero, sub_zero]
      have hw0 : ∀ c : C, w c = 0 := fun c =>
        (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hw_nn c').mp hS c (Finset.mem_univ c)
      obtain ⟨i₀, hi₀⟩ := hx_pos
      have hc0 := hcoord i₀
      simp only [hw0, zero_mul, Finset.sum_const_zero] at hc0
      nlinarith
    · have hS_pos : 0 < ∑ c : C, w c :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ => hw_nn c) (Ne.symm hS)
      let lam : C → ℝ := fun c => w c / (∑ c' : C, w c')
      have hfeas : IsPrimalFeasible C x (v / ∑ c' : C, w c') lam := by
        refine ⟨⟨fun c => div_nonneg (hw_nn c) (le_of_lt hS_pos), ?_⟩, fun i => ?_⟩
        · simp only [lam, ← Finset.sum_div, div_self (ne_of_gt hS_pos)]
        · simp only [expectedComb_apply, lam, div_mul_eq_mul_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (hcoord i) (le_of_lt hS_pos)
      have hle : βStar ≤ v / ∑ c' : C, w c' := hopt.2 _ lam hfeas
      have hmul := (le_div_iff₀ hS_pos).1 hle
      linarith
  obtain ⟨z, hz_nn, hAz⟩ := hdual_exists
  let ℓStar : Fin n → ℝ := fun i => z (Sum.inl i)
  refine ⟨ℓStar, ⟨fun c hc => ?_, ?_, fun i => hz_nn (Sum.inl i)⟩,
    fun γ' ℓ' hd' => primal_dual_weak_duality hopt.1 hd'⟩
  · have hrow := congr_fun hAz (Sum.inl ⟨c, hc⟩)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
      ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrow
    have hdot : ∑ i : Fin n, c i * z (Sum.inl i) = ℓStar ⬝ᵥ c := by
      simp only [dotProduct, ℓStar]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hs : 0 ≤ z (Sum.inr ⟨c, hc⟩) := hz_nn (Sum.inr ⟨c, hc⟩)
    linarith
  · have hrow := congr_fun hAz (Sum.inr ())
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, add_zero] at hrow
    have hdot : ∑ i : Fin n, x i * z (Sum.inl i) = ℓStar ⬝ᵥ x := by
      simp only [dotProduct, ℓStar]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith

/-! ### Proposition 1 (`prop:variable-bound`, `main.tex:764–848`) and Sharp Repair -/

/-- When all entries of `x` are strictly positive, every dual-feasible vector `ℓ` automatically
satisfies `ℓ i ≤ dualBoundM x` for all `i`. -/
public theorem dualFeasible_le_dualBoundM_of_all_pos {n : ℕ} {C : Finset (Fin n → ℝ)}
    {x : Fin n → ℝ} {γ : ℝ} {ℓ : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hd : IsDualFeasible C x γ ℓ) (i : Fin n) :
    ℓ i ≤ dualBoundM x := by
  have hterm : ℓ i * x i ≤ 1 := by
    calc
      ℓ i * x i ≤ ∑ j : Fin n, ℓ j * x j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hd.2.2 j) (le_of_lt (hx_pos j)))
          (Finset.mem_univ i)
      _ = 1 := hd.2.1
  have h1 : ℓ i ≤ 1 / x i := (le_div_iff₀ (hx_pos i)).2 hterm
  exact le_trans h1 (one_div_le_dualBoundM (ne_of_gt (hx_pos i)))

/-- Proposition 1 (`prop:variable-bound`, `main.tex:764–770`) in the strictly positive regime
`∀ i, 0 < x i` (with `0 < n`). -/
public theorem proposition1_of_all_pos {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → ℝ)}
    {x : Fin n → ℝ} (hC_nn : ∀ c ∈ C, ∀ i, 0 ≤ c i) (hx_pos : ∀ i, 0 < x i)
    (hfeas : ∃ β₀ lam₀, IsPrimalFeasible C x β₀ lam₀) :
    ∃ γStar ℓStar, IsDualOptimal C x γStar ℓStar ∧ ∀ i, ℓStar i ≤ dualBoundM x := by
  have hi₀ : ∃ i₀ : Fin n, 0 < x i₀ := ⟨⟨0, hn⟩, hx_pos ⟨0, hn⟩⟩
  obtain ⟨βStar, lamStar, hopt⟩ :=
    exists_primalOptimal hC_nn (fun i => le_of_lt (hx_pos i)) hi₀ hfeas
  obtain ⟨ℓStar, hdual⟩ := exists_dualOptimal_eq_primalOptimal hi₀ hopt
  exact ⟨βStar, ℓStar, hdual, fun i => dualFeasible_le_dualBoundM_of_all_pos hx_pos hdual.1 i⟩

/-- Sharp repair of Proposition 1 (`prop:variable-bound`, `main.tex:764–770`) for general
nonnegative integer (or `0` / `≥ 1`-valued) combinatorial sets `C ⊂ ℕ^n`: there exists an optimal
dual solution `(γStar, ℓStar)` satisfying `ℓStar i ≤ max 1 (combDiam C) * dualBoundM x`. -/
public theorem proposition1_repaired_nat {n : ℕ} {C : Finset (Fin n → ℝ)} {x : Fin n → ℝ}
    (hC_nat : ∀ c ∈ C, ∀ i, c i = 0 ∨ 1 ≤ c i)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_pos : ∃ i₀, 0 < x i₀)
    (hfeas : ∃ β₀ lam₀, IsPrimalFeasible C x β₀ lam₀) :
    ∃ γStar ℓStar, IsDualOptimal C x γStar ℓStar ∧
      ∀ i, ℓStar i ≤ max 1 (combDiam C) * dualBoundM x := by
  classical
  have hC_nn : ∀ c ∈ C, ∀ i, 0 ≤ c i := fun c hc i => by
    rcases hC_nat c hc i with h0 | h1
    · rw [h0]
    · linarith
  obtain ⟨βStar, lamStar, hopt⟩ := exists_primalOptimal hC_nn hx_nn hx_pos hfeas
  obtain ⟨ℓ₀, hdual₀⟩ := exists_dualOptimal_eq_primalOptimal hx_pos hopt
  have hM_nn : 0 ≤ dualBoundM x := dualBoundM_nonneg hx_nn
  -- Bound `βStar ≤ combDiam C * dualBoundM x` using a vector `cStar` in the support of `lamStar`.
  have hβ_le : βStar ≤ combDiam C * dualBoundM x := by
    have hex_supp : ∃ c : C, 0 < lamStar c := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ c : C, lamStar c ≤ 0 := Finset.sum_nonpos fun c _ => hall c
      linarith [hopt.1.1.2]
    obtain ⟨cStar, hcStar_pos⟩ := hex_supp
    have hcStar_zero : ∀ i : Fin n, x i = 0 → cStar.1 i = 0 := by
      intro i hxi
      have hexp_le : expectedComb C lamStar i ≤ 0 := by simpa [hxi] using hopt.1.2 i
      have hterm_le : lamStar cStar * cStar.1 i ≤ expectedComb C lamStar i := by
        rw [expectedComb_apply]
        exact Finset.single_le_sum (fun c _ => mul_nonneg (hopt.1.1.1 c) (hC_nn c.1 c.2 i))
          (Finset.mem_univ cStar)
      have hc_nn : 0 ≤ cStar.1 i := hC_nn cStar.1 cStar.2 i
      nlinarith
    have hdot_le : ℓ₀ ⬝ᵥ cStar.1 ≤ combDiam C * dualBoundM x := by
      calc
        ℓ₀ ⬝ᵥ cStar.1 = ∑ i : Fin n, ℓ₀ i * cStar.1 i := rfl
        _ ≤ ∑ i : Fin n, combDiam C * dualBoundM x * (ℓ₀ i * x i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hxi : x i = 0
          · simp [hcStar_zero i hxi, hxi]
          · have hxpos_i : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hxi)
            have h1 : 1 ≤ dualBoundM x * x i :=
              (div_le_iff₀ hxpos_i).1 (one_div_le_dualBoundM hxi)
            have hc_le : cStar.1 i ≤ combDiam C := apply_le_combDiam cStar.2 i
            have hℓ_nn : 0 ≤ ℓ₀ i := hdual₀.1.2.2 i
            have hc_nn : 0 ≤ cStar.1 i := hC_nn cStar.1 cStar.2 i
            have hprod : cStar.1 i ≤ combDiam C * (dualBoundM x * x i) := by
              calc
                cStar.1 i = cStar.1 i * 1 := (mul_one _).symm
                _ ≤ combDiam C * (dualBoundM x * x i) :=
                  mul_le_mul hc_le h1 zero_le_one (combDiam_nonneg C)
            calc
              ℓ₀ i * cStar.1 i ≤ ℓ₀ i * (combDiam C * (dualBoundM x * x i)) :=
                mul_le_mul_of_nonneg_left hprod hℓ_nn
              _ = combDiam C * dualBoundM x * (ℓ₀ i * x i) := by ring
        _ = combDiam C * dualBoundM x * (ℓ₀ ⬝ᵥ x) := (Finset.mul_sum _ _ _).symm
        _ = combDiam C * dualBoundM x := by rw [hdual₀.1.2.1, mul_one]
    exact le_trans (hdual₀.1.1 cStar.1 cStar.2) hdot_le
  -- Cap zero-coordinate entries of `ℓ₀` at `max 1 (combDiam C) * dualBoundM x`.
  let M' : ℝ := max 1 (combDiam C) * dualBoundM x
  let ℓStar : Fin n → ℝ := fun i => if x i = 0 then M' else ℓ₀ i
  have hℓ₀_pos_le : ∀ i, x i ≠ 0 → ℓ₀ i ≤ dualBoundM x := fun i hxi => by
    have hxpos_i : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hxi)
    have hterm : ℓ₀ i * x i ≤ 1 := by
      calc
        ℓ₀ i * x i ≤ ∑ j : Fin n, ℓ₀ j * x j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hdual₀.1.2.2 j) (hx_nn j))
            (Finset.mem_univ i)
        _ = 1 := hdual₀.1.2.1
    exact le_trans ((le_div_iff₀ hxpos_i).2 hterm) (one_div_le_dualBoundM hxi)
  have hℓStar_nn : ∀ i, 0 ≤ ℓStar i := fun i => by
    dsimp [ℓStar, M']
    split_ifs
    · exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hM_nn
    · exact hdual₀.1.2.2 i
  have hℓStar_dot_x : ℓStar ⬝ᵥ x = 1 := by
    rw [← hdual₀.1.2.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [ℓStar]
    split_ifs with hxi
    · rw [hxi, mul_zero, mul_zero]
    · rfl
  have hℓStar_feas : IsDualFeasible C x βStar ℓStar := by
    refine ⟨fun c hc => ?_, hℓStar_dot_x, hℓStar_nn⟩
    by_cases hzero : ∀ i : Fin n, x i = 0 → c i = 0
    · have heq : ℓStar ⬝ᵥ c = ℓ₀ ⬝ᵥ c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [ℓStar]
        split_ifs with hxi
        · rw [hzero i hxi, mul_zero, mul_zero]
        · rfl
      rw [heq]
      exact hdual₀.1.1 c hc
    · push Not at hzero
      obtain ⟨i₀, hxi₀, hci₀⟩ := hzero
      have hci₀_ge : 1 ≤ c i₀ := (hC_nat c hc i₀).resolve_left hci₀
      have hterm : ℓStar i₀ * c i₀ ≤ ℓStar ⬝ᵥ c :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hℓStar_nn j) (hC_nn c hc j))
          (Finset.mem_univ i₀)
      have hℓi₀ : ℓStar i₀ = M' := by simp [ℓStar, hxi₀]
      have hM'_ge : combDiam C * dualBoundM x ≤ M' :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn
      have hM'_nn : 0 ≤ M' := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hM_nn
      calc
        βStar ≤ combDiam C * dualBoundM x := hβ_le
        _ ≤ M' := hM'_ge
        _ = M' * 1 := (mul_one M').symm
        _ ≤ M' * c i₀ := mul_le_mul_of_nonneg_left hci₀_ge hM'_nn
        _ = ℓStar i₀ * c i₀ := by rw [hℓi₀]
        _ ≤ ℓStar ⬝ᵥ c := hterm
  refine ⟨βStar, ℓStar, ⟨hℓStar_feas, fun γ' ℓ' hd' => primal_dual_weak_duality hopt.1 hd'⟩,
    fun i => ?_⟩
  dsimp [ℓStar, M']
  split_ifs with hxi
  · exact le_rfl
  · calc
      ℓ₀ i ≤ dualBoundM x := hℓ₀_pos_le i hxi
      _ = 1 * dualBoundM x := (one_mul _).symm
      _ ≤ max 1 (combDiam C) * dualBoundM x := mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn

/-- Proposition 1 (`prop:variable-bound`, `main.tex:764–770`) holds verbatim for binary
combinatorial sets $\mathcal{C} \subseteq \{0, 1\}^n$ (`main.tex:416, 1098`). -/
public theorem proposition1_of_zero_one {n : ℕ} {C : Finset (Fin n → ℝ)} {x : Fin n → ℝ}
    (hC_bin : ∀ c ∈ C, ∀ i, c i = 0 ∨ c i = 1)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_pos : ∃ i₀, 0 < x i₀)
    (hfeas : ∃ β₀ lam₀, IsPrimalFeasible C x β₀ lam₀) :
    ∃ γStar ℓStar, IsDualOptimal C x γStar ℓStar ∧ ∀ i, ℓStar i ≤ dualBoundM x := by
  have hC_nat : ∀ c ∈ C, ∀ i, c i = 0 ∨ 1 ≤ c i := fun c hc i =>
    (hC_bin c hc i).imp_right (fun h => by linarith)
  obtain ⟨γStar, ℓStar, hopt, hle⟩ := proposition1_repaired_nat hC_nat hx_nn hx_pos hfeas
  have hD : combDiam C ≤ 1 := by
    by_cases hne : C.Nonempty
    · rw [combDiam_le_iff hne]
      intro c hc
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rcases hC_bin c hc i with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, combDiam_empty]
      exact zero_le_one
  have hmax : max 1 (combDiam C) = 1 := max_eq_left hD
  refine ⟨γStar, ℓStar, hopt, fun i => ?_⟩
  simpa [hmax] using hle i

/-- Counterexample showing Proposition 1 (`prop:variable-bound`, `main.tex:764–770`) with bound
`M = dualBoundM x` is false for general $\mathcal{C} \subseteq \mathbb{N}^n$ (`main.tex:404`)
when $D_\infty > 1$ and some $x_i = 0$: for $n = 2$, $\mathcal{C} = \{(1, 0), (0, 2)\}$, and
$x = (0, 2) \in \mathcal{C}$, we have $M = 1/2$, the primal and dual optimal value is $1$, and
every optimal dual solution satisfies $\ell^\star_0 \ge 1 > 1/2 = M$. -/
public theorem proposition1_counterexample_nat :
    let c₁ : Fin 2 → ℝ := ![1, 0]
    let c₂ : Fin 2 → ℝ := ![0, 2]
    let C : Finset (Fin 2 → ℝ) := {c₁, c₂}
    let x : Fin 2 → ℝ := ![0, 2]
    (∀ c ∈ C, ∀ i, c i = 0 ∨ 1 ≤ c i) ∧
    x ∈ C ∧
    dualBoundM x = 1 / 2 ∧
    (∃ lam, IsPrimalFeasible C x 1 lam) ∧
    (∃ ℓ, IsDualOptimal C x 1 ℓ) ∧
    ¬∃ γStar ℓStar, IsDualOptimal C x γStar ℓStar ∧ ∀ i, ℓStar i ≤ dualBoundM x := by
  classical
  dsimp only
  set c₁ : Fin 2 → ℝ := ![1, 0]
  set c₂ : Fin 2 → ℝ := ![0, 2]
  set C : Finset (Fin 2 → ℝ) := {c₁, c₂}
  set x : Fin 2 → ℝ := ![0, 2]
  have hc_ne : c₁ ≠ c₂ := by
    intro h
    have h0 := congr_fun h 0
    norm_num [c₁, c₂] at h0
  have hM : dualBoundM x = 1 / 2 := by
    apply le_antisymm
    · refine dualBoundM_le_of_forall (by norm_num) fun i hi => ?_
      fin_cases i
      · exact (hi (by simp [x])).elim
      · norm_num [x]
    · simpa [x] using one_div_le_dualBoundM (x := x) (i := 1) (by norm_num [x])
  have hprimal : ∃ lam, IsPrimalFeasible C x 1 lam := by
    let lam : C → ℝ := fun c => if c.1 = c₂ then 1 else 0
    refine ⟨lam, ⟨fun c => by dsimp [lam]; split_ifs <;> norm_num, ?_⟩, fun i => ?_⟩
    · have hmem : (⟨c₂, by simp [C]⟩ : C) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨c₂, by simp [C]⟩]
      · simp [lam]
      · intro c _ hne
        have : c.1 ≠ c₂ := fun h => hne (Subtype.ext h)
        simp [lam, this]
      · intro h; exact (h hmem).elim
    · have hsum : expectedComb C lam i = c₂ i := by
        simp only [expectedComb_apply]
        rw [Finset.sum_eq_single ⟨c₂, by simp [C]⟩]
        · simp [lam]
        · intro c _ hne
          have : c.1 ≠ c₂ := fun h => hne (Subtype.ext h)
          simp [lam, this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      fin_cases i <;> norm_num [c₂, x]
  have hdual_opt : IsDualOptimal C x 1 ![1, 1 / 2] := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> norm_num [dotProduct, Fin.sum_univ_two, c₁, c₂]
    · norm_num [dotProduct, Fin.sum_univ_two, x]
    · intro i; fin_cases i <;> norm_num
    · intro γ' ℓ' hd'
      obtain ⟨lam, hlam⟩ := hprimal
      exact primal_dual_weak_duality hlam hd'
  refine ⟨?_, by simp [C, c₂], hM, hprimal, ⟨![1, 1 / 2], hdual_opt⟩, ?_⟩
  · intro c hc i
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> fin_cases i <;> norm_num [c₁, c₂]
  · rintro ⟨γStar, ℓStar, hopt, hle⟩
    have hγ_ge : 1 ≤ γStar := hopt.2 1 ![1, 1 / 2] hdual_opt.1
    have hdot1 : γStar ≤ ℓStar ⬝ᵥ c₁ := hopt.1.1 c₁ (by simp [C])
    have hval1 : ℓStar ⬝ᵥ c₁ = ℓStar 0 := by
      simp [dotProduct, Fin.sum_univ_two, c₁]
    have h0_le : ℓStar 0 ≤ 1 / 2 := hM ▸ hle 0
    linarith

end Papers.arxiv_2310_12629
