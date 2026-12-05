module

/- Source paper attribution (adapted work):
   Adapted from: Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen,
   "On Lamperti transformation and characterisations of discrete random fields",
   arXiv:2301.01639 (v1), https://arxiv.org/abs/2301.01639v1.
   Copyright (c) 2023 Marko Voutilainen, Lauri Viitasaari, and Pauliina Ilmonen.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2301_01639.IteratedLimit
public import Papers.arxiv_2301_01639.Operators
public import Papers.arxiv_2301_01639.StripReconstruction

/-!
# Autoregressive Difference-Equation Characterization of Stationary Discrete Random Fields

This module formalizes the stochastic random-field predicates on $\mathbb{Z}^N$, the discrete
Lamperti bijection between stationary and $\Theta$-self-similar random fields, the strip-vanishing
stationary-increment noise construction, and the autoregressive difference-equation
characterization and uniqueness theorem for discrete stationary random fields:

1. **Stochastic Field Predicates & Class $\mathcal{G}_{\Theta}$**: stationarity
   (`IsStationaryDiscreteField`), $\Theta$-self-similarity (`IsSelfSimilarDiscreteField`),
   stationary increments (`IsStationaryIncrementField` and equivalence with arbitrary rectangular
   increments `isStationaryIncrementField_iff_forall_rect`), class $\mathcal{G}_{\Theta}$
   (`MemClassG`, two-dimensional characterization `memClassG_two_iff`, and $L^1$ integrability
   criteria `memClassG_of_integrable_squareIncrement`, `memClassG_of_integrable_corners`,
   `memClassG_of_integrable`).
2. **Discrete Lamperti Theorem & Self-Similar Strip Noise**: bijection between stationary and
   $\Theta$-self-similar fields (`IsStationaryDiscreteField.discreteLamperti`,
   `IsSelfSimilarDiscreteField.discreteLampertiInv`,
   `isSelfSimilarDiscreteField_discreteLamperti_iff`) and stationary increments of
   `selfSimilarNoise Θ Y` (`IsSelfSimilarDiscreteField.isStationaryIncrementField_selfSimilarNoise`,
   `IsSelfSimilarDiscreteField.selfSimilarNoise_spec`).
3. **AR(1)-Type Characterization, Permutation Invariance & Uniqueness**: permutation-invariant
   iterated-limit representations (`iteratedTendstoInMeasure_perm_weightedBoxSum_of_recursion`,
   `iteratedTendstoInMeasure_weightedBoxSum_of_recursion`,
   `iteratedTendstoInMeasure_lagBoxSum_of_recursion`), sufficiency
   (`isStationaryDiscreteField_of_recursion`, `isStationaryDiscreteField_of_ae_recursion`),
   necessity (`IsStationaryDiscreteField.exists_memClassG_recursion`), class membership
   (`IsSelfSimilarDiscreteField.memClassG_selfSimilarNoise`), uniqueness
   (`memClassG_unique_of_recursion`, `memClassG_ae_unique_of_recursion`), full equivalences
   (`isStationaryDiscreteField_iff_exists_memClassG`, `isStationaryDiscreteField_iff_existsUnique`),
   and two-dimensional corollaries (`isStationaryDiscreteField_two_iff`,
   `isStationaryDiscreteField_two_iff_existsUnique`).

## Main declarations

* `Papers.arxiv_2301_01639.IsStationaryDiscreteField`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_def`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_iff`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.aemeasurable`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.identDistrib_eval`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.identDistrib_zero`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.congr`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.tendstoInMeasure_exp_mul_update_atBot`
* `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField`,
  `Papers.arxiv_2301_01639.isSelfSimilarDiscreteField_def`,
  `Papers.arxiv_2301_01639.isSelfSimilarDiscreteField_iff`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.pos_theta`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.identDistrib`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.aemeasurable`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.congr`
* `Papers.arxiv_2301_01639.IsStationaryIncrementField`,
  `Papers.arxiv_2301_01639.isStationaryIncrementField_def`,
  `Papers.arxiv_2301_01639.isStationaryIncrementField_iff`,
  `Papers.arxiv_2301_01639.isStationaryIncrementField_iff_forall_rect`
* `Papers.arxiv_2301_01639.MemClassG`, `Papers.arxiv_2301_01639.memClassG_iff`,
  `Papers.arxiv_2301_01639.memClassG_two_iff`,
  `Papers.arxiv_2301_01639.memClassG_of_integrable_squareIncrement`,
  `Papers.arxiv_2301_01639.memClassG_of_integrable_corners`,
  `Papers.arxiv_2301_01639.memClassG_of_integrable`
* `Papers.arxiv_2301_01639.IsStationaryDiscreteField.discreteLamperti`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.discreteLampertiInv`,
  `Papers.arxiv_2301_01639.isSelfSimilarDiscreteField_discreteLamperti_iff`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.selfSimilarNoise_spec`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.isStationaryIncrementField_selfSimilarNoise`
* `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_perm_weightedBoxSum_of_recursion`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_weightedBoxSum_of_recursion`,
  `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_lagBoxSum_of_recursion`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_of_ae_recursion`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_of_recursion`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.memClassG_selfSimilarNoise_discreteLamperti`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.exists_memClassG_recursion`,
  `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.memClassG_selfSimilarNoise`,
  `Papers.arxiv_2301_01639.memClassG_unique_of_recursion`,
  `Papers.arxiv_2301_01639.memClassG_ae_unique_of_recursion`,
  `Papers.arxiv_2301_01639.IsStationaryDiscreteField.existsUnique_memClassG`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_iff_exists_memClassG`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_iff_existsUnique`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_two_iff`,
  `Papers.arxiv_2301_01639.isStationaryDiscreteField_two_iff_existsUnique`

## Source correspondence

* `discretefields-arxiv.tex` (`arXiv:2301.01639v1`):
  * `\label{subsec:prel}`,
    `\label{rem:connection}`: `Papers.arxiv_2301_01639.IsStationaryDiscreteField`,
    `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField`,
    `Papers.arxiv_2301_01639.IsStationaryIncrementField`,
    `Papers.arxiv_2301_01639.isStationaryIncrementField_iff_forall_rect`.
  * `\label{defi:class}`, `\label{rem:integrability}`:
    `Papers.arxiv_2301_01639.MemClassG`, `Papers.arxiv_2301_01639.memClassG_two_iff`,
    `Papers.arxiv_2301_01639.memClassG_of_integrable_squareIncrement`,
    `Papers.arxiv_2301_01639.memClassG_of_integrable_corners`,
    `Papers.arxiv_2301_01639.memClassG_of_integrable`.
  * `\label{thm:lamperti}`, `\label{lemma:G}`:
    `Papers.arxiv_2301_01639.IsStationaryDiscreteField.discreteLamperti`,
    `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.discreteLampertiInv`,
    `Papers.arxiv_2301_01639.isSelfSimilarDiscreteField_discreteLamperti_iff`,
    `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.selfSimilarNoise_spec`, and
 `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.isStationaryIncrementField_selfSimilarNoise`.
  * `\label{subsec:results}`, `\label{eq:innerproduct-2d}`:
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_perm_weightedBoxSum_of_recursion`,
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_weightedBoxSum_of_recursion`,
    `Papers.arxiv_2301_01639.iteratedTendstoInMeasure_lagBoxSum_of_recursion`,
    `Papers.arxiv_2301_01639.isStationaryDiscreteField_of_recursion`,
    `Papers.arxiv_2301_01639.IsStationaryDiscreteField.exists_memClassG_recursion`,
    `Papers.arxiv_2301_01639.IsSelfSimilarDiscreteField.memClassG_selfSimilarNoise`,
    `Papers.arxiv_2301_01639.memClassG_unique_of_recursion`,
    `Papers.arxiv_2301_01639.IsStationaryDiscreteField.existsUnique_memClassG`,
    `Papers.arxiv_2301_01639.isStationaryDiscreteField_iff_exists_memClassG`,
    `Papers.arxiv_2301_01639.isStationaryDiscreteField_iff_existsUnique`,
    `Papers.arxiv_2301_01639.isStationaryDiscreteField_two_iff`,
    `Papers.arxiv_2301_01639.isStationaryDiscreteField_two_iff_existsUnique`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01639

open Finset Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Stochastic field predicates and class $\mathcal{G}_{\Theta}$ -/

section PureHelpers

private lemma weightedBoxSum_two {Ω : Type*} (Θ : Fin 2 → ℝ) (Z : (Fin 2 → ℤ) → Ω → ℝ)
    (M₁ M₂ : ℕ) (t₁ t₂ : ℤ) (ω : Ω) :
    weightedBoxSum Θ Z ![M₁, M₂] ![t₁, t₂] ω =
      ∑ j₁ ∈ Finset.Icc (-(M₁ : ℤ)) t₁, ∑ j₂ ∈ Finset.Icc (-(M₂ : ℤ)) t₂,
        Real.exp ((j₁ : ℝ) * Θ 0) * Real.exp ((j₂ : ℝ) * Θ 1) * Z ![j₁, j₂] ω := by
  rw [weightedBoxSum_apply, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun j ↦ (j 0, j 1)) (fun p ↦ ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Fintype.mem_piFinset] at hj
    exact Finset.mem_product.mpr ⟨by simpa using hj 0, by simpa using hj 1⟩
  · intro p hp; rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
    intro l; fin_cases l <;> [simpa using hp.1; simpa using hp.2]
  · intro j _; ext l; fin_cases l <;> rfl
  · intro p _; ext <;> rfl
  · intro j _
    have hj_eq : ![j 0, j 1] = j := by ext l; fin_cases l <;> rfl
    rw [hj_eq, Fin.sum_univ_two, Real.exp_add]

private lemma summable_prod_geometric {N : ℕ} {r : Fin N → ℝ}
    (hr0 : ∀ l, 0 ≤ r l) (hr1 : ∀ l, r l < 1) :
    Summable (fun m : Fin N → ℕ ↦ ∏ l : Fin N, (r l) ^ (m l)) := by
  induction N with
  | zero => exact (hasSum_fintype _).summable
  | succ N ih =>
    have h0 := summable_geometric_of_lt_one (hr0 0) (hr1 0)
    have htail := ih (r := Fin.tail r) (fun i ↦ hr0 i.succ) (fun i ↦ hr1 i.succ)
    have hprod := h0.mul_of_nonneg htail (fun _ ↦ pow_nonneg (hr0 0) _)
      (fun _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr0 i.succ) _)
    let e : ℕ × (Fin N → ℕ) ≃ (Fin (N + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun m ↦ (m 0, Fin.tail m)
        left_inv := fun p ↦ by ext <;> simp, right_inv := Fin.cons_self_tail }
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    symm
    simpa [e, Fin.tail] using Fin.prod_univ_succ fun l : Fin (N + 1) ↦
      (r l) ^ ((Fin.cons (α := fun _ ↦ ℕ) p.1 p.2) l)

private lemma recursion_selfSimilarNoise_discreteLamperti {N : ℕ} {Ω : Type*} (Θ : Fin N → ℝ)
    (X : (Fin N → ℤ) → Ω → ℝ) (t : Fin N → ℤ) (ω : Ω) :
    X t ω = weightedPrev Θ X t ω +
      squareIncrement (selfSimilarNoise Θ (discreteLamperti Θ X)) t ω := by
  rw [squareIncrement_selfSimilarNoise, squareIncrement_discreteLamperti, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; ring

private lemma rec_two_iff {Ω : Type*} {Θ : Fin 2 → ℝ} {X G : (Fin 2 → ℤ) → Ω → ℝ} :
    (∀ (t : Fin 2 → ℤ) (ω : Ω), X t ω = weightedPrev Θ X t ω + squareIncrement G t ω) ↔
      ∀ (t : Fin 2 → ℤ) (ω : Ω),
        X t ω = Real.exp (-Θ 0) * X ![t 0 - 1, t 1] ω +
          Real.exp (-Θ 1) * X ![t 0, t 1 - 1] ω -
          Real.exp (-Θ 0 - Θ 1) * X ![t 0 - 1, t 1 - 1] ω + squareIncrement G t ω := by
  refine forall_congr' fun t ↦ forall_congr' fun ω ↦ ?_
  have ht : t = ![t 0, t 1] := by ext l; fin_cases l <;> rfl
  conv_lhs => rw [ht, weightedPrev_two, ← ht]

end PureHelpers

section FieldPredicates

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_eq_pi_fin {P : Measure Ω} {n : ℕ} {F G : Fin n → Ω → ℝ}
    (h : ∀ k : Fin n, F k =ᵐ[P] G k) : (fun ω k ↦ F k ω) =ᵐ[P] (fun ω k ↦ G k ω) := by
  filter_upwards [Filter.eventually_all.mpr h] with ω hω using funext hω

/-- Strict finite-dimensional stationarity of a $\mathbb{Z}^N$-indexed real random field $X$ under
measure $P$: for every shift $s \in \mathbb{Z}^N$ and finite tuple $t_0, \dots, t_{n-1} \in
\mathbb{Z}^N$, $(X_{t_k + s})_{k < n}$ and $(X_{t_k})_{k < n}$ are identically distributed. -/
def IsStationaryDiscreteField (P : Measure Ω) (X : (Fin N → ℤ) → Ω → ℝ) : Prop :=
  ∀ (s : Fin N → ℤ) (n : ℕ) (ts : Fin n → Fin N → ℤ),
    IdentDistrib (fun ω k ↦ X (ts k + s) ω) (fun ω k ↦ X (ts k) ω) P P

/-- Definitional expansion of `IsStationaryDiscreteField`. -/
theorem isStationaryDiscreteField_def (P : Measure Ω) (X : (Fin N → ℤ) → Ω → ℝ) :
    IsStationaryDiscreteField P X = ∀ (s : Fin N → ℤ) (n : ℕ) (ts : Fin n → Fin N → ℤ),
      IdentDistrib (fun ω k ↦ X (ts k + s) ω) (fun ω k ↦ X (ts k) ω) P P := rfl

/-- Logical characterization of `IsStationaryDiscreteField`. -/
@[simp, grind =]
theorem isStationaryDiscreteField_iff {P : Measure Ω} {X : (Fin N → ℤ) → Ω → ℝ} :
    IsStationaryDiscreteField P X ↔ ∀ (s : Fin N → ℤ) (n : ℕ) (ts : Fin n → Fin N → ℤ),
      IdentDistrib (fun ω k ↦ X (ts k + s) ω) (fun ω k ↦ X (ts k) ω) P P := Iff.rfl

/-- Every coordinate marginal $X_t$ of a stationary discrete field is `AEMeasurable`. -/
theorem IsStationaryDiscreteField.aemeasurable {P : Measure Ω} {X : (Fin N → ℤ) → Ω → ℝ}
    (hX : IsStationaryDiscreteField P X) (t : Fin N → ℤ) : AEMeasurable (X t) P :=
  (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (hX 0 1 (fun _ ↦ t)).aemeasurable_snd

/-- One-dimensional shift invariance $X_{t + s} \stackrel{\mathrm{law}}{=} X_t$ for a stationary
discrete field. -/
theorem IsStationaryDiscreteField.identDistrib_eval {P : Measure Ω} {X : (Fin N → ℤ) → Ω → ℝ}
    (hX : IsStationaryDiscreteField P X) (s t : Fin N → ℤ) : IdentDistrib (X (t + s)) (X t) P P :=
  (hX s 1 (fun _ ↦ t)).comp (measurable_pi_apply (0 : Fin 1))

/-- Every single-site marginal $X_t$ of a stationary discrete field has the same distribution as
$X_0$. -/
theorem IsStationaryDiscreteField.identDistrib_zero {P : Measure Ω} {X : (Fin N → ℤ) → Ω → ℝ}
    (hX : IsStationaryDiscreteField P X) (t : Fin N → ℤ) : IdentDistrib (X t) (X 0) P P := by
  simpa only [zero_add] using hX.identDistrib_eval t 0

/-- Stationarity of a discrete field is preserved under pointwise almost-everywhere modification. -/
theorem IsStationaryDiscreteField.congr {P : Measure Ω} {X X' : (Fin N → ℤ) → Ω → ℝ}
    (hX : IsStationaryDiscreteField P X) (h : ∀ t, X t =ᵐ[P] X' t) :
    IsStationaryDiscreteField P X' := fun s n ts ↦
  (IdentDistrib.of_ae_eq (hX s n ts).aemeasurable_fst
    (ae_eq_pi_fin fun k ↦ h (ts k + s))).symm.trans
    ((hX s n ts).trans
      (IdentDistrib.of_ae_eq (hX s n ts).aemeasurable_snd (ae_eq_pi_fin fun k ↦ h (ts k))))

/-- For any stationary discrete field $X$ on a probability space and positive multi-index $\Theta$,
$\exp(m \Theta_j)\, X_{\mathrm{update}\,t\,j\,m} \to 0$ in probability as $m \to -\infty$. -/
theorem IsStationaryDiscreteField.tendstoInMeasure_exp_mul_update_atBot
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin N → ℝ} {X : (Fin N → ℤ) → Ω → ℝ}
    (hΘ : ∀ l, 0 < Θ l) (hX : IsStationaryDiscreteField P X) (j : Fin N) (t : Fin N → ℤ) :
    TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0 :=
  tendstoInMeasure_exp_mul_atBot_of_identDistrib (hΘ j)
    (fun m ↦ hX.identDistrib_zero (Function.update t j m))

private lemma measurable_finset_sum_linear {m : ℕ} (c : Fin m → ℝ) :
    Measurable (fun v : Fin m → ℝ ↦ ∑ r : Fin m, c r * v r) := by
  suffices ∀ s : Finset (Fin m), Measurable (fun v : Fin m → ℝ ↦ ∑ r ∈ s, c r * v r) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty] using (measurable_const : Measurable fun _ : Fin m → ℝ ↦ (0 : ℝ))
  | insert a s ha ih =>
    simp_rw [sum_insert ha]; exact ((measurable_pi_apply a).const_mul (c a)).add ih

private lemma identDistrib_pi_finset_sum_of_stationary {β : Type*}
    {P : Measure Ω} {Z : (Fin N → ℤ) → Ω → ℝ}
    (hZ : IsStationaryDiscreteField P Z) (s : Fin N → ℤ) {n : ℕ}
    (Box : Finset β) (idx : Fin n → β → Fin N → ℤ) (w : Fin n → β → ℝ) :
    IdentDistrib (fun ω k ↦ ∑ b ∈ Box, w k b * Z (idx k b + s) ω)
      (fun ω k ↦ ∑ b ∈ Box, w k b * Z (idx k b) ω) P P := by
  classical
  let e : Fin (Fintype.card (Fin n × Box)) ≃ Fin n × Box := (Fintype.equivFin (Fin n × Box)).symm
  have hbase := hZ s (Fintype.card (Fin n × Box)) (fun m ↦ idx (e m).1 (e m).2.1)
  let c : Fin n → Fin (Fintype.card (Fin n × Box)) → ℝ :=
    fun k m ↦ if (e m).1 = k then w k (e m).2.1 else 0
  let Φ : (Fin (Fintype.card (Fin n × Box)) → ℝ) → (Fin n → ℝ) :=
    fun v k ↦ ∑ m : Fin (Fintype.card (Fin n × Box)), c k m * v m
  have heval (f : Fin n → β → ℝ) (k : Fin n) :
      Φ (fun m ↦ f (e m).1 (e m).2.1) k = ∑ b ∈ Box, w k b * f k b := by
    dsimp only [Φ, c]
    rw [e.sum_comp (fun p : Fin n × Box ↦ (if p.1 = k then w k p.2.1 else 0) * f p.1 p.2.1),
      Fintype.sum_prod_type]
    have hinner (k' : Fin n) : (∑ b : Box, (if k' = k then w k b.1 else 0) * f k' b.1) =
        if k' = k then ∑ b ∈ Box, w k b * f k b else 0 := by
      by_cases hk : k' = k
      · subst hk; simp only [ite_true]; exact Finset.sum_coe_sort Box (fun b ↦ w k' b * f k' b)
      · simp [hk]
    simp_rw [hinner]; simp
  have hcomp := hbase.comp (measurable_pi_iff.mpr fun k ↦ measurable_finset_sum_linear (c k))
  have hlhs : (Φ ∘ fun ω m ↦ Z (idx (e m).1 (e m).2.1 + s) ω) =
      fun ω k ↦ ∑ b ∈ Box, w k b * Z (idx k b + s) ω := by
    ext ω k; exact heval (fun k' b ↦ Z (idx k' b + s) ω) k
  have hrhs : (Φ ∘ fun ω m ↦ Z (idx (e m).1 (e m).2.1) ω) =
      fun ω k ↦ ∑ b ∈ Box, w k b * Z (idx k b) ω := by
    ext ω k; exact heval (fun k' b ↦ Z (idx k' b) ω) k
  rwa [hlhs, hrhs] at hcomp

/-- Discrete $\Theta$-self-similarity of a $\mathbb{Z}^N$-indexed real random field $Y$ under
measure $P$: $\Theta \in (0, \infty)^N$ and $(Y_{t_k + s})_{k < n} \stackrel{\mathrm{law}}{=}
(\exp(\sum_l s_l \Theta_l)\, Y_{t_k})_{k < n}$ for all $s \in \mathbb{Z}^N$ and finite tuples. -/
def IsSelfSimilarDiscreteField (P : Measure Ω) (Θ : Fin N → ℝ)
    (Y : (Fin N → ℤ) → Ω → ℝ) : Prop :=
  (∀ l, 0 < Θ l) ∧ ∀ (s : Fin N → ℤ) (n : ℕ) (ts : Fin n → Fin N → ℤ),
    IdentDistrib (fun ω k ↦ Y (ts k + s) ω)
      (fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * Θ l) * Y (ts k) ω) P P

/-- Definitional expansion of `IsSelfSimilarDiscreteField`. -/
theorem isSelfSimilarDiscreteField_def (P : Measure Ω) (Θ : Fin N → ℝ)
    (Y : (Fin N → ℤ) → Ω → ℝ) :
    IsSelfSimilarDiscreteField P Θ Y = ((∀ l, 0 < Θ l) ∧
      ∀ (s : Fin N → ℤ) (n : ℕ) (ts : Fin n → Fin N → ℤ),
        IdentDistrib (fun ω k ↦ Y (ts k + s) ω)
          (fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * Θ l) * Y (ts k) ω) P P) := rfl

/-- Logical characterization of `IsSelfSimilarDiscreteField`. -/
@[simp, grind =]
theorem isSelfSimilarDiscreteField_iff {P : Measure Ω} {Θ : Fin N → ℝ}
    {Y : (Fin N → ℤ) → Ω → ℝ} :
    IsSelfSimilarDiscreteField P Θ Y ↔ (∀ l, 0 < Θ l) ∧
      ∀ (s : Fin N → ℤ) (n : ℕ) (ts : Fin n → Fin N → ℤ),
        IdentDistrib (fun ω k ↦ Y (ts k + s) ω)
          (fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * Θ l) * Y (ts k) ω) P P := Iff.rfl

/-- Coordinatewise positivity of the self-similarity index $\Theta$. -/
theorem IsSelfSimilarDiscreteField.pos_theta {P : Measure Ω} {Θ : Fin N → ℝ}
    {Y : (Fin N → ℤ) → Ω → ℝ} (hY : IsSelfSimilarDiscreteField P Θ Y) : ∀ l, 0 < Θ l := hY.1

/-- Finite-dimensional scaling law of a $\Theta$-self-similar discrete field. -/
theorem IsSelfSimilarDiscreteField.identDistrib {P : Measure Ω} {Θ : Fin N → ℝ}
    {Y : (Fin N → ℤ) → Ω → ℝ} (hY : IsSelfSimilarDiscreteField P Θ Y)
    (s : Fin N → ℤ) (n : ℕ) (ts : Fin n → Fin N → ℤ) :
    IdentDistrib (fun ω k ↦ Y (ts k + s) ω)
      (fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * Θ l) * Y (ts k) ω) P P := hY.2 s n ts

/-- Every coordinate marginal $Y_t$ of a $\Theta$-self-similar discrete field is `AEMeasurable`. -/
theorem IsSelfSimilarDiscreteField.aemeasurable {P : Measure Ω} {Θ : Fin N → ℝ}
    {Y : (Fin N → ℤ) → Ω → ℝ} (hY : IsSelfSimilarDiscreteField P Θ Y) (t : Fin N → ℤ) :
    AEMeasurable (Y t) P := by
  have h0 := (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
    (hY.identDistrib 0 1 (fun _ ↦ t)).aemeasurable_fst
  simpa only [Function.comp_def, add_zero] using h0

/-- Discrete $\Theta$-self-similarity is preserved under almost-everywhere modification. -/
theorem IsSelfSimilarDiscreteField.congr {P : Measure Ω} {Θ : Fin N → ℝ}
    {Y Y' : (Fin N → ℤ) → Ω → ℝ} (hY : IsSelfSimilarDiscreteField P Θ Y)
    (h : ∀ t, Y t =ᵐ[P] Y' t) : IsSelfSimilarDiscreteField P Θ Y' := by
  refine ⟨hY.pos_theta, fun s n ts ↦ ?_⟩
  have h1 := ae_eq_pi_fin fun k : Fin n ↦ h (ts k + s)
  have h2 := ae_eq_pi_fin fun k : Fin n ↦ (h (ts k)).const_smul (Real.exp (∑ l, (s l : ℝ) * Θ l))
  exact (IdentDistrib.of_ae_eq (hY.identDistrib s n ts).aemeasurable_fst h1).symm.trans
    ((hY.identDistrib s n ts).trans
      (IdentDistrib.of_ae_eq (hY.identDistrib s n ts).aemeasurable_snd h2))

/-- A $\mathbb{Z}^N$-indexed field $X$ has **stationary increments** if its unit-hypercube square
increment field $\Delta X = \mathrm{squareIncrement}\,X$ is stationary. -/
def IsStationaryIncrementField (P : Measure Ω) (X : (Fin N → ℤ) → Ω → ℝ) : Prop :=
  IsStationaryDiscreteField P (squareIncrement X)

/-- Definitional expansion of `IsStationaryIncrementField`. -/
theorem isStationaryIncrementField_def (P : Measure Ω) (X : (Fin N → ℤ) → Ω → ℝ) :
    IsStationaryIncrementField P X = IsStationaryDiscreteField P (squareIncrement X) := rfl

/-- Logical characterization of `IsStationaryIncrementField`. -/
@[simp, grind =]
theorem isStationaryIncrementField_iff {P : Measure Ω} {X : (Fin N → ℤ) → Ω → ℝ} :
    IsStationaryIncrementField P X ↔ IsStationaryDiscreteField P (squareIncrement X) := Iff.rfl

/-- Equivalence between stationary unit-cube increments (`squareIncrement`) and joint stationarity
of increments over arbitrary discrete rectangles (`discreteRectInc`). -/
theorem isStationaryIncrementField_iff_forall_rect {P : Measure Ω}
    {X : (Fin N → ℤ) → Ω → ℝ} :
    IsStationaryIncrementField P X ↔
      ∀ (s : Fin N → ℤ) (n : ℕ) (as bs : Fin n → Fin N → ℤ),
        IdentDistrib (fun ω k ↦ discreteRectInc X (as k + s) (bs k + s) ω)
          (fun ω k ↦ discreteRectInc X (as k) (bs k) ω) P P := by
  classical
  refine ⟨fun hX s n as bs ↦ ?_, fun h s n ts ↦ ?_⟩
  · let Box (k : Fin n) : Finset (Fin N → ℤ) :=
      Fintype.piFinset fun l ↦ Finset.Icc (min (as k l) (bs k l) + 1) (max (as k l) (bs k l))
    let sgn (k : Fin n) : ℝ := ∏ l : Fin N, if as k l ≤ bs k l then (1 : ℝ) else -1
    let S : Finset (Fin N → ℤ) := Finset.univ.biUnion Box
    have hsub (k : Fin n) : Box k ⊆ S := Finset.subset_biUnion_of_mem Box (Finset.mem_univ k)
    have hcomb := identDistrib_pi_finset_sum_of_stationary hX s S (fun _ j ↦ j)
      (fun k j ↦ if j ∈ Box k then sgn k else 0)
    have hsum_eq (s' : Fin N → ℤ) :
        (fun ω k ↦ ∑ j ∈ S, (if j ∈ Box k then sgn k else 0) * squareIncrement X (j + s') ω) =
          fun ω k ↦ discreteRectInc X (as k + s') (bs k + s') ω := by
      ext ω k
      have hite (j : Fin N → ℤ) : (if j ∈ Box k then sgn k else 0) * squareIncrement X (j + s') ω =
          if j ∈ Box k then sgn k * squareIncrement X (j + s') ω else 0 := by split_ifs <;> ring
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub k),
        ← discreteRectInc_shift_eq_sum_squareIncrement X (as k) (bs k) s' ω]
    have hsum_zero : (fun ω k ↦ ∑ j ∈ S, (if j ∈ Box k then sgn k else 0) * squareIncrement X j ω) =
        fun ω k ↦ discreteRectInc X (as k) (bs k) ω := by simpa only [add_zero] using hsum_eq 0
    rwa [hsum_eq s, hsum_zero] at hcomb
  · let as : Fin n → Fin N → ℤ := fun k l ↦ ts k l - 1
    have hshift (k : Fin n) : as k + s = fun l ↦ (ts k + s) l - 1 := by
      ext l; simp only [as, Pi.add_apply]; ring
    have hrect := h s n as ts
    have hlhs : (fun ω k ↦ discreteRectInc X (as k + s) (ts k + s) ω) =
        fun ω k ↦ squareIncrement X (ts k + s) ω := by
      ext ω k; rw [hshift k, discreteRectInc_sub_one_eq_squareIncrement]
    have hrhs : (fun ω k ↦ discreteRectInc X (as k) (ts k) ω) =
        fun ω k ↦ squareIncrement X (ts k) ω := by
      ext ω k; exact discreteRectInc_sub_one_eq_squareIncrement X (ts k) ω
    rwa [hlhs, hrhs] at hrect

/-- Membership predicate `MemClassG P Θ G` for the stationary-increment noise class
$\mathcal{G}_{\Theta}$ associated with a positive parameter vector $\Theta \in (0, \infty)^N$. -/
structure MemClassG (P : Measure Ω) (Θ : Fin N → ℝ) (G : (Fin N → ℤ) → Ω → ℝ) : Prop where
  /-- Every coordinate of the multi-index `Θ` is strictly positive. -/
  pos_theta : ∀ l, 0 < Θ l
  /-- `G` has stationary unit-cube increments on `ℤ ^ N`. -/
  stationary_increments : IsStationaryIncrementField P G
  /-- `G` vanishes on the anti-diagonal strip `∑ l, t l ∈ {-(N : ℤ) + 1, …, 0}`. -/
  zero_on_strip : ∀ t : Fin N → ℤ, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G t = 0
  /-- For every `t ∈ ℤ ^ N`, the iterated box sum converges in probability to a real-valued
  random variable. -/
  exists_iteratedLimit : ∀ t : Fin N → ℤ, ∃ L : Ω → ℝ,
    IteratedTendstoInMeasure P (fun M ↦ weightedBoxSum Θ (squareIncrement G) M t) L

/-- Logical characterization of `MemClassG`. -/
theorem memClassG_iff {P : Measure Ω} {Θ : Fin N → ℝ} {G : (Fin N → ℤ) → Ω → ℝ} :
    MemClassG P Θ G ↔
      (∀ l, 0 < Θ l) ∧ IsStationaryIncrementField P G ∧
      (∀ t : Fin N → ℤ, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G t = 0) ∧
      (∀ t : Fin N → ℤ, ∃ L : Ω → ℝ,
        IteratedTendstoInMeasure P (fun M ↦ weightedBoxSum Θ (squareIncrement G) M t) L) :=
  ⟨fun h ↦ ⟨h.pos_theta, h.stationary_increments, h.zero_on_strip, h.exists_iteratedLimit⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Explicit two-dimensional characterization of `MemClassG` on $\mathbb{Z}^2$: positivity of
$\Theta_0, \Theta_1$, stationary increments, vanishing along $G_{t, -t} = G_{t, -t - 1} = 0$, and
double-limit convergence in probability of the weighted square increment sums. -/
theorem memClassG_two_iff {P : Measure Ω} {Θ : Fin 2 → ℝ} {G : (Fin 2 → ℤ) → Ω → ℝ} :
    MemClassG P Θ G ↔
      (0 < Θ 0 ∧ 0 < Θ 1) ∧ IsStationaryIncrementField P G ∧
      (∀ t : ℤ, G ![t, -t] = 0 ∧ G ![t, -t - 1] = 0) ∧
      (∀ t₁ t₂ : ℤ, ∃ (L : Ω → ℝ) (Y : ℕ → Ω → ℝ),
        (∀ᶠ M₁ : ℕ in Filter.atTop,
          TendstoInMeasure P
            (fun (M₂ : ℕ) ω ↦
              ∑ j₁ ∈ Finset.Icc (-(M₁ : ℤ)) t₁, ∑ j₂ ∈ Finset.Icc (-(M₂ : ℤ)) t₂,
                Real.exp ((j₁ : ℝ) * Θ 0) * Real.exp ((j₂ : ℝ) * Θ 1) *
                  squareIncrement G ![j₁, j₂] ω)
            Filter.atTop (Y M₁)) ∧
        TendstoInMeasure P Y Filter.atTop L) := by
  rw [memClassG_iff, Fin.forall_fin_two]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ⟨fun h t ↦ ?_, fun h u hu ↦ ?_⟩
    ⟨fun h t₁ t₂ ↦ ?_, fun h u ↦ ?_⟩
  · refine ⟨h ![t, -t] ?_, h ![t, -t - 1] ?_⟩ <;>
      · rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
        omega
  · rw [Fin.sum_univ_two, Set.mem_Icc] at hu
    have hu_eq : u = ![u 0, u 1] := by ext l; fin_cases l <;> rfl
    rcases (by omega : u 1 = -u 0 ∨ u 1 = -u 0 - 1) with h0 | h1
    · rw [hu_eq, h0]; exact (h (u 0)).1
    · rw [hu_eq, h1]; exact (h (u 0)).2
  · obtain ⟨L, hL⟩ := h ![t₁, t₂]
    obtain ⟨Y, hY, hlim⟩ := iteratedTendstoInMeasure_two_iff.mp hL
    refine ⟨L, Y, hY.mono fun M₁ hM₁ ↦ ?_, hlim⟩
    have heq : (fun M₂ : ℕ ↦ weightedBoxSum Θ (squareIncrement G) ![M₁, M₂] ![t₁, t₂]) =
        fun (M₂ : ℕ) ω ↦ ∑ j₁ ∈ Finset.Icc (-(M₁ : ℤ)) t₁, ∑ j₂ ∈ Finset.Icc (-(M₂ : ℤ)) t₂,
          Real.exp ((j₁ : ℝ) * Θ 0) * Real.exp ((j₂ : ℝ) * Θ 1) *
            squareIncrement G ![j₁, j₂] ω := by
      ext M₂ ω; exact weightedBoxSum_two Θ (squareIncrement G) M₁ M₂ t₁ t₂ ω
    rwa [← heq]
  · obtain ⟨L, Y, hY, hlim⟩ := h (u 0) (u 1)
    have hu_eq : u = ![u 0, u 1] := by ext l; fin_cases l <;> rfl
    rw [hu_eq]
    refine ⟨L, iteratedTendstoInMeasure_two_iff.mpr ⟨Y, hY.mono fun M₁ hM₁ ↦ ?_, hlim⟩⟩
    have heq : (fun M₂ : ℕ ↦ weightedBoxSum Θ (squareIncrement G) ![M₁, M₂] ![u 0, u 1]) =
        fun (M₂ : ℕ) ω ↦ ∑ j₁ ∈ Finset.Icc (-(M₁ : ℤ)) (u 0), ∑ j₂ ∈ Finset.Icc (-(M₂ : ℤ)) (u 1),
          Real.exp ((j₁ : ℝ) * Θ 0) * Real.exp ((j₂ : ℝ) * Θ 1) *
            squareIncrement G ![j₁, j₂] ω := by
      ext M₂ ω; exact weightedBoxSum_two Θ (squareIncrement G) M₁ M₂ (u 0) (u 1) ω
    rwa [heq]

/-- If a stationary-increment field $G$ on a probability space vanishes on the strip
$\sum_l t_l \in \{-N + 1, \dots, 0\}$ and $\Delta_{(1, \dots, 1)} G$ is $L^1$-integrable, then
$G \in \mathcal{G}_{\Theta}$ for every $\Theta \in (0, \infty)^N$. -/
theorem memClassG_of_integrable_squareIncrement {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) {G : (Fin N → ℤ) → Ω → ℝ}
    (hstat : IsStationaryIncrementField P G)
    (hzero : ∀ t : Fin N → ℤ, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G t = 0)
    (hint : Integrable (squareIncrement G (fun _ ↦ 1)) P) :
    MemClassG P Θ G := by
  refine ⟨hΘ, hstat, hzero, fun t ↦ ?_⟩
  have hid (u : Fin N → ℤ) :
      IdentDistrib (squareIncrement G u) (squareIncrement G (fun _ ↦ 1)) P P :=
    (hstat.identDistrib_zero u).trans (hstat.identDistrib_zero (fun _ ↦ 1)).symm
  let F : (Fin N → ℕ) → Ω → ℝ := fun m ω ↦
    Real.exp (-(∑ l, (m l : ℝ) * Θ l)) * squareIncrement G (fun l ↦ t l - (m l : ℤ)) ω
  have hF_int (m : Fin N → ℕ) : Integrable (F m) P :=
    ((hid (fun l ↦ t l - (m l : ℤ))).symm.integrable_snd hint).const_mul _
  let C : ℝ := ∫ ω, ‖squareIncrement G (fun _ ↦ 1) ω‖ ∂P
  have hF_norm (m : Fin N → ℕ) :
      (∫ ω, ‖F m ω‖ ∂P) = (∏ l : Fin N, (Real.exp (-Θ l)) ^ (m l)) * C := by
    have hpt : (fun ω ↦ ‖F m ω‖) = fun ω ↦ Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
        ‖squareIncrement G (fun l ↦ t l - (m l : ℤ)) ω‖ := by
      ext ω; simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-(∑ l, (m l : ℝ) * Θ l)) = ∏ l : Fin N, (Real.exp (-Θ l)) ^ (m l) := by
      have hneg : -(∑ l, (m l : ℝ) * Θ l) = ∑ l, (m l : ℝ) * (-Θ l) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hneg, Real.exp_sum]; exact Finset.prod_congr rfl fun l _ ↦ Real.exp_nat_mul (-Θ l) (m l)
    rw [hpt, integral_const_mul, hexp, (hid (fun l ↦ t l - (m l : ℤ))).norm.integral_eq]
  have hF_sum : Summable (fun m : Fin N → ℕ ↦ ∫ ω, ‖F m ω‖ ∂P) := by
    simp_rw [hF_norm]
    exact (summable_prod_geometric (fun l ↦ (Real.exp_pos _).le)
      (fun l ↦ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hΘ l)))).mul_right C
  have hlag : IteratedTendstoInMeasure P (fun K ↦ lagBoxSum Θ (squareIncrement G) K t)
      (fun ω ↦ ∑' m : Fin N → ℕ, F m ω) := by
    simpa only [lagBoxSum_def, F] using
      iteratedTendstoInMeasure_tsum_of_summable_integral_norm hF_int hF_sum
  refine ⟨_, (iteratedTendstoInMeasure_add_int_iff (-t) ?_).mp
    (hlag.const_mul (Real.exp (∑ l, (t l : ℝ) * Θ l)))⟩
  intro K M hKM; refine Filter.Eventually.of_forall fun ω ↦ ?_; dsimp only
  have hMK : ∀ l : Fin N, (K l : ℤ) = t l + (M l : ℤ) := fun l ↦ by
    have hl := hKM l; simp only [Pi.neg_apply] at hl; omega
  rw [← exp_neg_mul_weightedBoxSum_eq_lagBoxSum Θ (squareIncrement G) hMK ω, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- If a stationary-increment field $G$ on a probability space vanishes on the strip
$\sum_l t_l \in \{-N + 1, \dots, 0\}$ and its unit-cube corner marginals $G_{1 - i}$
($i \in \{0, 1\}^N$) are $L^1$-integrable, then $G \in \mathcal{G}_{\Theta}$. -/
theorem memClassG_of_integrable_corners {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) {G : (Fin N → ℤ) → Ω → ℝ}
    (hstat : IsStationaryIncrementField P G)
    (hzero : ∀ t : Fin N → ℤ, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G t = 0)
    (hint : ∀ i : Fin N → Fin 2, Integrable (G (fun l ↦ 1 - (i l : ℤ))) P) :
    MemClassG P Θ G := by
  refine memClassG_of_integrable_squareIncrement hΘ hstat hzero ?_
  suffices ∀ s : Finset (Fin N → Fin 2), Integrable (fun ω ↦ ∑ i ∈ s, (-1 : ℝ) ^ (∑ l, (i l : ℕ)) *
      G (fun l ↦ (1 : ℤ) - (i l : ℤ)) ω) P by
    simpa only [squareIncrement_def] using this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp_rw [sum_empty]; exact integrable_zero Ω ℝ P
  | insert a s ha ih => simp_rw [sum_insert ha]; exact ((hint a).const_mul _).add ih

/-- If a stationary-increment field $G$ on a probability space vanishes on the strip
$\sum_l t_l \in \{-N + 1, \dots, 0\}$ and every marginal $G_t$ is $L^1$-integrable, then
$G \in \mathcal{G}_{\Theta}$ for every $\Theta \in (0, \infty)^N$. -/
theorem memClassG_of_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l) {G : (Fin N → ℤ) → Ω → ℝ}
    (hstat : IsStationaryIncrementField P G)
    (hzero : ∀ t : Fin N → ℤ, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → G t = 0)
    (hint : ∀ t : Fin N → ℤ, Integrable (G t) P) : MemClassG P Θ G :=
  memClassG_of_integrable_corners hΘ hstat hzero fun i ↦ hint (fun l ↦ 1 - (i l : ℤ))

end FieldPredicates

/-! ### 2. Discrete Lamperti theorem and self-similar strip noise -/

section LampertiAndNoise

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Forward Lamperti theorem: if $X$ is stationary and $\Theta \in (0, \infty)^N$, then
`discreteLamperti Θ X` is $\Theta$-self-similar. -/
theorem IsStationaryDiscreteField.discreteLamperti {P : Measure Ω} {Θ : Fin N → ℝ}
    (hΘ : ∀ l, 0 < Θ l) {X : (Fin N → ℤ) → Ω → ℝ} (hX : IsStationaryDiscreteField P X) :
    IsSelfSimilarDiscreteField P Θ (Papers.arxiv_2301_01639.discreteLamperti Θ X) := by
  refine ⟨hΘ, fun s n ts ↦ ?_⟩
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun v k ↦ Real.exp (∑ l, ((ts k + s) l : ℝ) * Θ l) * v k
  have hΦ : Continuous Φ := continuous_pi fun k ↦ continuous_const.mul (continuous_apply k)
  have hcomp := (hX s n ts).comp hΦ.measurable
  have hlhs : (Φ ∘ fun ω k ↦ X (ts k + s) ω) =
      fun ω k ↦ Papers.arxiv_2301_01639.discreteLamperti Θ X (ts k + s) ω := by
    ext ω k; simp [Φ]
  have hrhs : (Φ ∘ fun ω k ↦ X (ts k) ω) = fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * Θ l) *
      Papers.arxiv_2301_01639.discreteLamperti Θ X (ts k) ω := by
    ext ω k
    simp only [Function.comp_apply, Φ, discreteLamperti_apply, ← mul_assoc, ← Real.exp_add]
    congr 2; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Pi.add_apply, Int.cast_add]; ring
  rwa [hlhs, hrhs] at hcomp

/-- Inverse Lamperti theorem: if $Y$ is $\Theta$-self-similar, then `discreteLampertiInv Θ Y` is
stationary. -/
theorem IsSelfSimilarDiscreteField.discreteLampertiInv {P : Measure Ω} {Θ : Fin N → ℝ}
    {Y : (Fin N → ℤ) → Ω → ℝ} (hY : IsSelfSimilarDiscreteField P Θ Y) :
    IsStationaryDiscreteField P (Papers.arxiv_2301_01639.discreteLampertiInv Θ Y) := by
  intro s n ts
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun v k ↦ Real.exp (-(∑ l, ((ts k + s) l : ℝ) * Θ l)) * v k
  have hΨ : Continuous Ψ := continuous_pi fun k ↦ continuous_const.mul (continuous_apply k)
  have hcomp := (hY.identDistrib s n ts).comp hΨ.measurable
  have hlhs : (Ψ ∘ fun ω k ↦ Y (ts k + s) ω) =
      fun ω k ↦ Papers.arxiv_2301_01639.discreteLampertiInv Θ Y (ts k + s) ω := by
    ext ω k; simp [Ψ]
  have hrhs : (Ψ ∘ fun ω k ↦ Real.exp (∑ l, (s l : ℝ) * Θ l) * Y (ts k) ω) =
      fun ω k ↦ Papers.arxiv_2301_01639.discreteLampertiInv Θ Y (ts k) ω := by
    ext ω k
    simp only [Function.comp_apply, Ψ, discreteLampertiInv_apply, ← mul_assoc, ← Real.exp_add]
    congr 2
    have hsplit : ∑ l, ((ts k + s) l : ℝ) * Θ l =
        (∑ l, (ts k l : ℝ) * Θ l) + ∑ l, (s l : ℝ) * Θ l := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Pi.add_apply, Int.cast_add]; ring
    rw [hsplit]; ring
  rwa [hlhs, hrhs] at hcomp

/-- For $\Theta \in (0, \infty)^N$, `discreteLamperti Θ X` is $\Theta$-self-similar if and only if
$X$ is stationary. -/
theorem isSelfSimilarDiscreteField_discreteLamperti_iff {P : Measure Ω} {Θ : Fin N → ℝ}
    (hΘ : ∀ l, 0 < Θ l) {X : (Fin N → ℤ) → Ω → ℝ} :
    IsSelfSimilarDiscreteField P Θ (discreteLamperti Θ X) ↔ IsStationaryDiscreteField P X :=
  ⟨fun h ↦ by simpa only [discreteLampertiInv_discreteLamperti] using h.discreteLampertiInv,
    fun h ↦ h.discreteLamperti hΘ⟩

/-- For any $\Theta$-self-similar field $Y$, the reconstructed noise field `selfSimilarNoise Θ Y`
has stationary increments. -/
theorem IsSelfSimilarDiscreteField.isStationaryIncrementField_selfSimilarNoise
    {P : Measure Ω} {Θ : Fin N → ℝ} {Y : (Fin N → ℤ) → Ω → ℝ}
    (hY : IsSelfSimilarDiscreteField P Θ Y) :
    IsStationaryIncrementField P (selfSimilarNoise Θ Y) := by
  rw [isStationaryIncrementField_iff]; intro s n ts
  let X := Papers.arxiv_2301_01639.discreteLampertiInv Θ Y
  have hYX : Papers.arxiv_2301_01639.discreteLamperti Θ X = Y :=
    discreteLamperti_discreteLampertiInv Θ Y
  have hexp_Δ (u : Fin N → ℤ) (ω : Ω) : squareIncrement (selfSimilarNoise Θ Y) u ω =
      ∑ i : Fin N → Fin 2, ((-1 : ℝ) ^ (∑ l, (i l : ℕ)) * Real.exp (-(∑ l, (i l : ℝ) * Θ l))) *
        X (fun l ↦ u l - (i l : ℤ)) ω := by
    rw [squareIncrement_selfSimilarNoise, ← hYX, squareIncrement_discreteLamperti, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, weightedPrev_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N → Fin 2))]
    have h0 : ((-1 : ℝ) ^ (∑ l, ((0 : Fin N → Fin 2) l : ℕ)) *
        Real.exp (-(∑ l, ((0 : Fin N → Fin 2) l : ℝ) * Θ l))) *
          X (fun l ↦ u l - ((0 : Fin N → Fin 2) l : ℤ)) ω = X u ω := by simp
    rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_add (-1 : ℝ) 1, pow_one]; ring
  have hcomb := identDistrib_pi_finset_sum_of_stationary hY.discreteLampertiInv s
    (Finset.univ : Finset (Fin N → Fin 2)) (fun k i l ↦ ts k l - (i l : ℤ))
    (fun _ i ↦ (-1 : ℝ) ^ (∑ l, (i l : ℕ)) * Real.exp (-(∑ l, (i l : ℝ) * Θ l)))
  have hsum_eq (s' : Fin N → ℤ) :
      (fun ω k ↦ ∑ i : Fin N → Fin 2,
          ((-1 : ℝ) ^ (∑ l, (i l : ℕ)) * Real.exp (-(∑ l, (i l : ℝ) * Θ l))) *
            X ((fun l ↦ ts k l - (i l : ℤ)) + s') ω) =
        fun ω k ↦ squareIncrement (selfSimilarNoise Θ Y) (ts k + s') ω := by
    ext ω k; rw [hexp_Δ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; ext l; simp only [Pi.add_apply]; ring
  have hsum_zero :
      (fun ω k ↦ ∑ i : Fin N → Fin 2,
          ((-1 : ℝ) ^ (∑ l, (i l : ℕ)) * Real.exp (-(∑ l, (i l : ℝ) * Θ l))) *
            X (fun l ↦ ts k l - (i l : ℤ)) ω) =
        fun ω k ↦ squareIncrement (selfSimilarNoise Θ Y) (ts k) ω := by
    simpa only [add_zero] using hsum_eq 0
  rwa [hsum_eq s, hsum_zero] at hcomb

/-- Combined three-part characterization of `selfSimilarNoise Θ Y` for a $\Theta$-self-similar
field $Y$: strip vanishing, exact tilted difference inversion, and stationary increments. -/
theorem IsSelfSimilarDiscreteField.selfSimilarNoise_spec {P : Measure Ω} {Θ : Fin N → ℝ}
    {Y : (Fin N → ℤ) → Ω → ℝ} (hY : IsSelfSimilarDiscreteField P Θ Y) :
    (∀ t : Fin N → ℤ, ∑ l, t l ∈ Set.Icc (-(N : ℤ) + 1) 0 → selfSimilarNoise Θ Y t = 0) ∧
    (∀ (t : Fin N → ℤ) (ω : Ω),
      squareIncrement (selfSimilarNoise Θ Y) t ω =
        Real.exp (-(∑ l, (t l : ℝ) * Θ l)) * squareIncrement Y t ω) ∧
    IsStationaryIncrementField P (selfSimilarNoise Θ Y) :=
  ⟨fun _ ht ↦ selfSimilarNoise_eq_zero_of_sum_mem_Icc Θ Y ht,
    squareIncrement_selfSimilarNoise Θ Y, hY.isStationaryIncrementField_selfSimilarNoise⟩

end LampertiAndNoise

/-! ### 3. AR(1)-type characterization, permutation-invariant representation & uniqueness -/

section Characterization

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma tendstoInMeasure_discreteLamperti_update_neg
    {P : Measure Ω} {Θ : Fin N → ℝ} {X : (Fin N → ℤ) → Ω → ℝ}
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0) :
    ∀ (j : Fin N) (u : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℕ ↦ discreteLamperti Θ X (Function.update u j (-(m : ℤ) - 1))) Filter.atTop 0 := by
  intro j u
  let C : ℝ := Real.exp (∑ l ∈ Finset.univ.erase j, (u l : ℝ) * Θ l)
  have hsplit : (fun m : ℤ ↦ discreteLamperti Θ X (Function.update u j m)) =
      fun m : ℤ ↦ fun ω ↦ C * (Real.exp ((m : ℝ) * Θ j) * X (Function.update u j m) ω) := by
    ext m ω; rw [discreteLamperti_apply, ← mul_assoc, ← Real.exp_add]; congr 2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
    simp only [Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  have hatBot : TendstoInMeasure P
      (fun m : ℤ ↦ discreteLamperti Θ X (Function.update u j m)) Filter.atBot 0 := by
    rw [hsplit]
    exact (tendstoInMeasure_const_mul C (hbound j u)).congr_right
      (Filter.Eventually.of_forall fun _ ↦ mul_zero C)
  exact tendstoInMeasure_neg_nat_sub_one_of_atBot hatBot

private lemma iteratedTendstoInMeasure_perm_weightedBoxSum_of_ae_recursion
    {P : Measure Ω} {Θ : Fin N → ℝ} {X Z : (Fin N → ℤ) → Ω → ℝ} (σ : Equiv.Perm (Fin N))
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0)
    (hrec : ∀ t : Fin N → ℤ, X t =ᵐ[P] fun ω ↦ weightedPrev Θ X t ω + Z t ω) (t : Fin N → ℤ) :
    IteratedTendstoInMeasure P
      (fun M ↦ weightedBoxSum Θ Z (fun l ↦ M (σ l)) t) (discreteLamperti Θ X t) := by
  let Y := discreteLamperti Θ X
  have hvanish := tendstoInMeasure_discreteLamperti_update_neg hbound
  have hcorners : IteratedTendstoInMeasure P
      (fun M ω ↦ ∑ ε ∈ Finset.univ.erase (0 : Fin N → Fin 2),
        (-1 : ℝ) ^ (∑ l, (ε l : ℕ)) *
          Y (fun l ↦ if (ε l : ℕ) = 0 then t l else -(M (σ l) : ℤ) - 1) ω) 0 := by
    have hsum := iteratedTendstoInMeasure_finset_sum
      (Finset.univ.erase (0 : Fin N → Fin 2)) (L := fun _ _ ↦ 0) fun ε hε ↦ by
        have h0 := iteratedTendstoInMeasure_perm_corner_eq_zero σ Y t ε
          (Finset.mem_erase.mp hε).1 hvanish
        exact (h0.const_mul ((-1 : ℝ) ^ (∑ l, (ε l : ℕ)))).congr_right
          (Filter.Eventually.of_forall fun _ ↦ mul_zero _)
    exact hsum.congr_right (Filter.Eventually.of_forall fun _ ↦ Finset.sum_const_zero)
  have hrect : IteratedTendstoInMeasure P
      (fun M ↦ discreteRectInc Y (fun l ↦ -(M (σ l) : ℤ) - 1) t) (Y t) := by
    refine ((iteratedTendstoInMeasure_const P (N := N) (Y t)).add hcorners).congr
      (fun M ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ add_zero (Y t ω))
    rw [discreteRectInc_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N → Fin 2))]; simp
  have hae_all : ∀ᵐ ω ∂P, ∀ j : Fin N → ℤ, X j ω = weightedPrev Θ X j ω + Z j ω :=
    ae_all_iff.mpr hrec
  have hdiff : IteratedTendstoInMeasure P
      (fun M ω ↦ weightedBoxSum Θ Z (fun l ↦ M (σ l)) t ω -
        discreteRectInc Y (fun l ↦ -(M (σ l) : ℤ) - 1) t ω) 0 := by
    refine IteratedTendstoInMeasure.of_eventually ⟨fun k ↦ (-t (σ.symm k) - 1).toNat, fun M hM ↦ ?_⟩
    have hMσ : ∀ l : Fin N, -(M (σ l) : ℤ) - 1 ≤ t l := fun l ↦ by
      have hl : (-t l - 1).toNat ≤ M (σ l) := by simpa using hM (σ l)
      omega
    filter_upwards [hae_all] with ω hω
    rw [Pi.zero_apply, weightedBoxSum_eq_discreteRectInc_discreteLamperti Θ hω hMσ, sub_self]
  refine (hrect.add hdiff).congr (fun M ↦ Filter.Eventually.of_forall fun ω ↦ by simp)
    (Filter.Eventually.of_forall fun ω ↦ add_zero (Y t ω))

/-- Permutation-invariant iterated-limit representation under the pointwise autoregressive
difference equation $X_t = \langle \hat{\Theta}, \hat{X}_t^- \rangle + Z_t$: any permutation
$\sigma \in \mathfrak{S}_N$ of the iterated limit order converges in measure to
`discreteLamperti Θ X t`. -/
theorem iteratedTendstoInMeasure_perm_weightedBoxSum_of_recursion
    {P : Measure Ω} {Θ : Fin N → ℝ} {X Z : (Fin N → ℤ) → Ω → ℝ} (σ : Equiv.Perm (Fin N))
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0)
    (hrec : ∀ t ω, X t ω = weightedPrev Θ X t ω + Z t ω) (t : Fin N → ℤ) :
    IteratedTendstoInMeasure P
      (fun M ↦ weightedBoxSum Θ Z (fun l ↦ M (σ l)) t) (discreteLamperti Θ X t) :=
  iteratedTendstoInMeasure_perm_weightedBoxSum_of_ae_recursion σ hbound
    (fun u ↦ Filter.Eventually.of_forall (hrec u)) t

/-- Iterated-limit representation of `discreteLamperti Θ X t` under the pointwise autoregressive
difference equation $X_t = \langle \hat{\Theta}, \hat{X}_t^- \rangle + Z_t$. -/
theorem iteratedTendstoInMeasure_weightedBoxSum_of_recursion
    {P : Measure Ω} {Θ : Fin N → ℝ} {X Z : (Fin N → ℤ) → Ω → ℝ}
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0)
    (hrec : ∀ t ω, X t ω = weightedPrev Θ X t ω + Z t ω) (t : Fin N → ℤ) :
    IteratedTendstoInMeasure P (fun M ↦ weightedBoxSum Θ Z M t) (discreteLamperti Θ X t) :=
  iteratedTendstoInMeasure_perm_weightedBoxSum_of_recursion (Equiv.refl (Fin N)) hbound hrec t

private lemma iteratedTendstoInMeasure_lagBoxSum_of_ae_recursion
    {P : Measure Ω} {Θ : Fin N → ℝ} {X Z : (Fin N → ℤ) → Ω → ℝ}
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0)
    (hrec : ∀ t : Fin N → ℤ, X t =ᵐ[P] fun ω ↦ weightedPrev Θ X t ω + Z t ω) (t : Fin N → ℤ) :
    IteratedTendstoInMeasure P (fun K ↦ lagBoxSum Θ Z K t) (X t) := by
  have hbox := iteratedTendstoInMeasure_perm_weightedBoxSum_of_ae_recursion
    (Equiv.refl (Fin N)) hbound hrec t
  have hscaled : IteratedTendstoInMeasure P
      (fun M ω ↦ Real.exp (-(∑ l, (t l : ℝ) * Θ l)) * weightedBoxSum Θ Z M t ω) (X t) :=
    (hbox.const_mul (Real.exp (-(∑ l, (t l : ℝ) * Θ l)))).congr_right
      (Filter.Eventually.of_forall fun ω ↦
        congr_fun (congr_fun (discreteLampertiInv_discreteLamperti Θ X) t) ω)
  refine (iteratedTendstoInMeasure_add_int_iff t ?_).mp hscaled
  exact fun _ _ hK ↦ Filter.Eventually.of_forall fun ω ↦
    (exp_neg_mul_weightedBoxSum_eq_lagBoxSum Θ Z hK ω).symm

/-- Lag-indexed iterated-limit representation $X_t = \lim_{K_1 \to \infty} \dots
\lim_{K_N \to \infty} \sum_{0 \le m_l \le K_l} e^{-\langle m, \Theta \rangle} Z_{t - m}$ under
$X_t = \langle \hat{\Theta}, \hat{X}_t^- \rangle + Z_t$. -/
theorem iteratedTendstoInMeasure_lagBoxSum_of_recursion
    {P : Measure Ω} {Θ : Fin N → ℝ} {X Z : (Fin N → ℤ) → Ω → ℝ}
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0)
    (hrec : ∀ t ω, X t ω = weightedPrev Θ X t ω + Z t ω) (t : Fin N → ℤ) :
    IteratedTendstoInMeasure P (fun K ↦ lagBoxSum Θ Z K t) (X t) :=
  iteratedTendstoInMeasure_lagBoxSum_of_ae_recursion hbound
    (fun u ↦ Filter.Eventually.of_forall (hrec u)) t

/-- Almost-sure sufficiency theorem: if $G \in \mathcal{G}_{\Theta}$, $X_t = \langle \hat{\Theta},
\hat{X}_t^- \rangle + \Delta_t G$ holds $P$-almost surely for each $t \in \mathbb{Z}^N$, and
$e^{m \Theta_j} X_{\mathrm{update}\,t\,j\,m} \to 0$ in probability as $m \to -\infty$, then $X$ is
stationary. -/
theorem isStationaryDiscreteField_of_ae_recursion {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → ℝ} {X G : (Fin N → ℤ) → Ω → ℝ} (hG : MemClassG P Θ G)
    (hrec : ∀ t : Fin N → ℤ, X t =ᵐ[P] fun ω ↦ weightedPrev Θ X t ω + squareIncrement G t ω)
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0) :
    IsStationaryDiscreteField P X := by
  intro s n ts
  refine identDistrib_pi_of_iteratedTendstoInMeasure
    (S₁ := fun k K ↦ lagBoxSum Θ (squareIncrement G) K (ts k + s))
    (S₂ := fun k K ↦ lagBoxSum Θ (squareIncrement G) K (ts k)) (fun K ↦ ?_)
    (fun k ↦ iteratedTendstoInMeasure_lagBoxSum_of_ae_recursion hbound hrec (ts k + s))
    (fun k ↦ iteratedTendstoInMeasure_lagBoxSum_of_ae_recursion hbound hrec (ts k))
  let Box : Finset (Fin N → ℕ) := Fintype.piFinset fun l ↦ Finset.range (K l + 1)
  have hcomb := identDistrib_pi_finset_sum_of_stationary hG.stationary_increments s Box
    (fun k m l ↦ ts k l - (m l : ℤ)) (fun _ m ↦ Real.exp (-(∑ l, (m l : ℝ) * Θ l)))
  have hsum_eq (s' : Fin N → ℤ) :
      (fun ω k ↦ ∑ m ∈ Box, Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
          squareIncrement G ((fun l ↦ ts k l - (m l : ℤ)) + s') ω) =
        fun ω k ↦ lagBoxSum Θ (squareIncrement G) K (ts k + s') ω := by
    ext ω k; rw [lagBoxSum_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2; ext l; simp only [Pi.add_apply]; ring
  have hsum_zero :
      (fun ω k ↦ ∑ m ∈ Box, Real.exp (-(∑ l, (m l : ℝ) * Θ l)) *
          squareIncrement G (fun l ↦ ts k l - (m l : ℤ)) ω) =
        fun ω k ↦ lagBoxSum Θ (squareIncrement G) K (ts k) ω := by
    simpa only [add_zero] using hsum_eq 0
  rwa [hsum_eq s, hsum_zero] at hcomb

/-- Sufficiency of the autoregressive difference equation: if $G \in \mathcal{G}_{\Theta}$,
$X_t = \langle \hat{\Theta}, \hat{X}_t^- \rangle + \Delta_t G$ holds everywhere on $\mathbb{Z}^N$,
and $e^{m \Theta_j} X_{\mathrm{update}\,t\,j\,m} \to 0$ in probability as $m \to -\infty$ along
every coordinate direction $j$, then $X$ is stationary. -/
theorem isStationaryDiscreteField_of_recursion {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → ℝ} {X G : (Fin N → ℤ) → Ω → ℝ} (hG : MemClassG P Θ G)
    (hrec : ∀ t ω, X t ω = weightedPrev Θ X t ω + squareIncrement G t ω)
    (hbound : ∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0) :
    IsStationaryDiscreteField P X :=
  isStationaryDiscreteField_of_ae_recursion hG
    (fun t ↦ Filter.Eventually.of_forall (hrec t)) hbound

/-- For a stationary discrete field $X$ and $\Theta \in (0, \infty)^N$, the canonical
strip-vanishing noise field `selfSimilarNoise Θ (discreteLamperti Θ X)` belongs to
$\mathcal{G}_{\Theta}$. -/
theorem IsStationaryDiscreteField.memClassG_selfSimilarNoise_discreteLamperti
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    {X : (Fin N → ℤ) → Ω → ℝ} (hX : IsStationaryDiscreteField P X) :
    MemClassG P Θ (selfSimilarNoise Θ (Papers.arxiv_2301_01639.discreteLamperti Θ X)) :=
  ⟨hΘ, (hX.discreteLamperti hΘ).isStationaryIncrementField_selfSimilarNoise,
    fun _ ht ↦ selfSimilarNoise_eq_zero_of_sum_mem_Icc Θ _ ht,
    fun t ↦ ⟨Papers.arxiv_2301_01639.discreteLamperti Θ X t,
      iteratedTendstoInMeasure_weightedBoxSum_of_recursion
        (hX.tendstoInMeasure_exp_mul_update_atBot hΘ)
        (recursion_selfSimilarNoise_discreteLamperti Θ X) t⟩⟩

/-- Necessity of the autoregressive difference equation: every stationary discrete field $X$ on a
probability space admits a driving noise field $G \in \mathcal{G}_{\Theta}$ satisfying
$X_t = \langle \hat{\Theta}, \hat{X}_t^- \rangle + \Delta_t G$ everywhere on $\mathbb{Z}^N$. -/
theorem IsStationaryDiscreteField.exists_memClassG_recursion
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    {X : (Fin N → ℤ) → Ω → ℝ} (hX : IsStationaryDiscreteField P X) :
    ∃ G : (Fin N → ℤ) → Ω → ℝ,
      MemClassG P Θ G ∧ ∀ t ω, X t ω = weightedPrev Θ X t ω + squareIncrement G t ω :=
  ⟨selfSimilarNoise Θ (Papers.arxiv_2301_01639.discreteLamperti Θ X),
    hX.memClassG_selfSimilarNoise_discreteLamperti hΘ,
    recursion_selfSimilarNoise_discreteLamperti Θ X⟩

/-- Every $\Theta$-self-similar discrete field $Y$ on a probability space produces a noise field
`selfSimilarNoise Θ Y` in class $\mathcal{G}_{\Theta}$. -/
theorem IsSelfSimilarDiscreteField.memClassG_selfSimilarNoise
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin N → ℝ} {Y : (Fin N → ℤ) → Ω → ℝ}
    (hY : IsSelfSimilarDiscreteField P Θ Y) : MemClassG P Θ (selfSimilarNoise Θ Y) := by
  simpa only [discreteLamperti_discreteLampertiInv] using
    hY.discreteLampertiInv.memClassG_selfSimilarNoise_discreteLamperti hY.pos_theta

/-- Uniqueness of the driving field $G \in \mathcal{G}_{\Theta}$ in the pointwise autoregressive
difference equation $X_t = \langle \hat{\Theta}, \hat{X}_t^- \rangle + \Delta_t G$. -/
theorem memClassG_unique_of_recursion {P : Measure Ω} {Θ : Fin N → ℝ}
    {X G G' : (Fin N → ℤ) → Ω → ℝ} (hG : MemClassG P Θ G) (hG' : MemClassG P Θ G')
    (hrec : ∀ t ω, X t ω = weightedPrev Θ X t ω + squareIncrement G t ω)
    (hrec' : ∀ t ω, X t ω = weightedPrev Θ X t ω + squareIncrement G' t ω) : G = G' :=
  eq_of_squareIncrement_eq_of_zero_on_strip hG.zero_on_strip hG'.zero_on_strip fun t ↦ by
    ext ω; linarith [hrec t ω, hrec' t ω]

/-- Almost-sure uniqueness of the driving field $G \in \mathcal{G}_{\Theta}$ when the autoregressive
difference equation holds $P$-almost surely at each $t \in \mathbb{Z}^N$. -/
theorem memClassG_ae_unique_of_recursion {P : Measure Ω} {Θ : Fin N → ℝ}
    {X G G' : (Fin N → ℤ) → Ω → ℝ} (hG : MemClassG P Θ G) (hG' : MemClassG P Θ G')
    (hrec : ∀ t : Fin N → ℤ, X t =ᵐ[P] fun ω ↦ weightedPrev Θ X t ω + squareIncrement G t ω)
    (hrec' : ∀ t : Fin N → ℤ, X t =ᵐ[P] fun ω ↦ weightedPrev Θ X t ω + squareIncrement G' t ω) :
    ∀ t : Fin N → ℤ, G t =ᵐ[P] G' t := by
  have hΔ : ∀ t : Fin N → ℤ, squareIncrement G t =ᵐ[P] squareIncrement G' t := fun t ↦ by
    filter_upwards [hrec t, hrec' t] with ω h1 h2 using by linarith
  intro t; filter_upwards [ae_all_iff.mpr hΔ] with ω hω
  exact eq_of_squareIncrement_eq_of_zero_on_strip_eval
    (fun u hu ↦ congr_fun (hG.zero_on_strip u hu) ω)
    (fun u hu ↦ congr_fun (hG'.zero_on_strip u hu) ω) hω t

/-- Existence and uniqueness of the driving field $G \in \mathcal{G}_{\Theta}$ for a stationary
discrete field $X$. -/
theorem IsStationaryDiscreteField.existsUnique_memClassG
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    {X : (Fin N → ℤ) → Ω → ℝ} (hX : IsStationaryDiscreteField P X) :
    ∃! G : (Fin N → ℤ) → Ω → ℝ,
      MemClassG P Θ G ∧ ∀ t ω, X t ω = weightedPrev Θ X t ω + squareIncrement G t ω := by
  obtain ⟨G, hG, hrec⟩ := hX.exists_memClassG_recursion hΘ
  exact ⟨G, ⟨hG, hrec⟩, fun G' ⟨hG', hrec'⟩ ↦ memClassG_unique_of_recursion hG' hG hrec' hrec⟩

/-- Necessary and sufficient characterization of a stationary discrete random field $X$ on
$\mathbb{Z}^N$ for $\Theta \in (0, \infty)^N$: exponential boundary vanishing in probability along
each negative coordinate axis together with existence of $G \in \mathcal{G}_{\Theta}$ satisfying
$X_t = \langle \hat{\Theta}, \hat{X}_t^- \rangle + \Delta_t G$. -/
theorem isStationaryDiscreteField_iff_exists_memClassG
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    {X : (Fin N → ℤ) → Ω → ℝ} :
    IsStationaryDiscreteField P X ↔
      (∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
        Filter.atBot 0) ∧
      (∃ G : (Fin N → ℤ) → Ω → ℝ,
        MemClassG P Θ G ∧ ∀ t ω, X t ω = weightedPrev Θ X t ω + squareIncrement G t ω) :=
  ⟨fun hX ↦ ⟨hX.tendstoInMeasure_exp_mul_update_atBot hΘ, hX.exists_memClassG_recursion hΘ⟩,
    fun ⟨hbound, G, hG, hrec⟩ ↦ isStationaryDiscreteField_of_recursion (G := G) hG hrec hbound⟩

/-- Necessary and sufficient characterization of a stationary discrete random field $X$ on
$\mathbb{Z}^N$ with unique driving noise $G \in \mathcal{G}_{\Theta}$. -/
theorem isStationaryDiscreteField_iff_existsUnique
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin N → ℝ} (hΘ : ∀ l, 0 < Θ l)
    {X : (Fin N → ℤ) → Ω → ℝ} :
    IsStationaryDiscreteField P X ↔
      (∀ (j : Fin N) (t : Fin N → ℤ), TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
        Filter.atBot 0) ∧
      (∃! G : (Fin N → ℤ) → Ω → ℝ,
        MemClassG P Θ G ∧ ∀ t ω, X t ω = weightedPrev Θ X t ω + squareIncrement G t ω) :=
  ⟨fun hX ↦ ⟨hX.tendstoInMeasure_exp_mul_update_atBot hΘ, hX.existsUnique_memClassG hΘ⟩,
    fun ⟨hbound, G, ⟨hG, hrec⟩, _⟩ ↦
      isStationaryDiscreteField_of_recursion (G := G) hG hrec hbound⟩

private lemma bound_two_iff {P : Measure Ω} {Θ : Fin 2 → ℝ} {X : (Fin 2 → ℤ) → Ω → ℝ} :
    (∀ (j : Fin 2) (t : Fin 2 → ℤ), TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ j) * X (Function.update t j m) ω)
      Filter.atBot 0) ↔
    (∀ t₁ : ℤ, TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 1) * X ![t₁, m] ω) Filter.atBot 0) ∧
    (∀ t₂ : ℤ, TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 0) * X ![m, t₂] ω) Filter.atBot 0) := by
  have hupd0 (t : Fin 2 → ℤ) (m : ℤ) : Function.update t 0 m = ![m, t 1] := by
    ext l; fin_cases l <;> rfl
  have hupd1 (t : Fin 2 → ℤ) (m : ℤ) : Function.update t 1 m = ![t 0, m] := by
    ext l; fin_cases l <;> rfl
  rw [Fin.forall_fin_two, and_comm]
  refine and_congr ?_ ?_
  · simp_rw [hupd1]; exact ⟨fun h t₁ ↦ h ![t₁, 0], fun h t ↦ h (t 0)⟩
  · simp_rw [hupd0]; exact ⟨fun h t₂ ↦ h ![0, t₂], fun h t ↦ h (t 1)⟩

/-- Explicit two-dimensional necessary and sufficient characterization of a stationary discrete
random field $X$ on $\mathbb{Z}^2$ for $\Theta = (\Theta_0, \Theta_1) \in (0, \infty)^2$. -/
theorem isStationaryDiscreteField_two_iff
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin 2 → ℝ} (hΘ : ∀ l, 0 < Θ l)
    {X : (Fin 2 → ℤ) → Ω → ℝ} :
    IsStationaryDiscreteField P X ↔
      ((∀ t₁ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 1) * X ![t₁, m] ω) Filter.atBot 0) ∧
        (∀ t₂ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 0) * X ![m, t₂] ω) Filter.atBot 0)) ∧
      (∃ G : (Fin 2 → ℤ) → Ω → ℝ, MemClassG P Θ G ∧ ∀ (t : Fin 2 → ℤ) (ω : Ω),
        X t ω = Real.exp (-Θ 0) * X ![t 0 - 1, t 1] ω + Real.exp (-Θ 1) * X ![t 0, t 1 - 1] ω -
          Real.exp (-Θ 0 - Θ 1) * X ![t 0 - 1, t 1 - 1] ω + squareIncrement G t ω) := by
  rw [isStationaryDiscreteField_iff_exists_memClassG hΘ, bound_two_iff]
  exact and_congr_right fun _ ↦ exists_congr fun G ↦ and_congr_right fun _ ↦ rec_two_iff

/-- Explicit two-dimensional necessary and sufficient characterization of a stationary discrete
random field $X$ on $\mathbb{Z}^2$ with unique driving noise $G \in \mathcal{G}_{\Theta}$. -/
theorem isStationaryDiscreteField_two_iff_existsUnique
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Fin 2 → ℝ} (hΘ : ∀ l, 0 < Θ l)
    {X : (Fin 2 → ℤ) → Ω → ℝ} :
    IsStationaryDiscreteField P X ↔
      ((∀ t₁ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 1) * X ![t₁, m] ω) Filter.atBot 0) ∧
        (∀ t₂ : ℤ, TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦ Real.exp ((m : ℝ) * Θ 0) * X ![m, t₂] ω) Filter.atBot 0)) ∧
      (∃! G : (Fin 2 → ℤ) → Ω → ℝ, MemClassG P Θ G ∧ ∀ (t : Fin 2 → ℤ) (ω : Ω),
        X t ω = Real.exp (-Θ 0) * X ![t 0 - 1, t 1] ω + Real.exp (-Θ 1) * X ![t 0, t 1 - 1] ω -
          Real.exp (-Θ 0 - Θ 1) * X ![t 0 - 1, t 1 - 1] ω + squareIncrement G t ω) := by
  rw [isStationaryDiscreteField_iff_existsUnique hΘ, bound_two_iff]
  exact and_congr_right fun _ ↦ existsUnique_congr fun G ↦ and_congr_right fun _ ↦ rec_two_iff

end Characterization

end Papers.arxiv_2301_01639
