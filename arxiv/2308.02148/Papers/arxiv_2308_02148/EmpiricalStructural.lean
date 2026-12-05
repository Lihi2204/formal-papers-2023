module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Sargent, John Stachurski,
   "Dynamic Programs on Partially Ordered Sets", arXiv:2308.02148,
   https://arxiv.org/abs/2308.02148, DOI: https://doi.org/10.1137/24m1696159. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02148.MDPExamples

/-!
# Empirical, Approximate, and Dynamic Structural Estimation Programs

This module formalizes empirical dynamic programming, approximate dynamic programming, and
dynamic structural discrete-choice estimation (including both stationary state-only policies and
measurable shock-contingent policies) from John Stachurski and Thomas J. Sargent,
*Dynamic Programs on Partially Ordered Sets* (`arXiv:2308.02148`,
`adps_3.tex`, Subsections 3.4–3.6 and Example 4.3), proved under
standard Lean axioms.

## Main declarations

- **Empirical Dynamic Programming**: `Papers.arxiv_2308_02148.empiricalPolicyOp`,
  `Papers.arxiv_2308_02148.isRegular_empiricalPolicyOp`,
  `Papers.arxiv_2308_02148.hasBellmanSup_empiricalPolicyOp`,
  `Papers.arxiv_2308_02148.bellmanOp_empiricalPolicyOp_apply`,
  `Papers.arxiv_2308_02148.satisfiesBellman_empiricalPolicyOp_iff`,
  `Papers.arxiv_2308_02148.exists_not_isRegular_empiricalPolicyOp`.
- **Approximate Dynamic Programming**: `Papers.arxiv_2308_02148.approxADP`,
  `Papers.arxiv_2308_02148.IsGreedy.approxADP`,
  `Papers.arxiv_2308_02148.IsRegular.approxADP`,
  `Papers.arxiv_2308_02148.IsFiniteADP.approxADP`,
  `Papers.arxiv_2308_02148.bellmanOp_approxADP_of_isRegular`.
- **Dynamic Structural Estimation**: `Papers.arxiv_2308_02148.RustBoundedSpace`,
  `Papers.arxiv_2308_02148.RustShockPolicy`,
  `Papers.arxiv_2308_02148.integrable_rustReward`,
  `Papers.arxiv_2308_02148.rustPolicyOp`,
  `Papers.arxiv_2308_02148.isRegular_rustPolicyOp`,
  `Papers.arxiv_2308_02148.satisfiesBellman_rustPolicyOp_iff`,
  `Papers.arxiv_2308_02148.satisfiesBellman_rustPolicyOp_iff_stbe_of_addSeparable`,
  `Papers.arxiv_2308_02148.rustBoundedPolicyOp`,
  `Papers.arxiv_2308_02148.isFiniteADP_rustBoundedPolicyOp`,
  `Papers.arxiv_2308_02148.isADPOrderStable_rustBoundedPolicyOp`,
  `Papers.arxiv_2308_02148.isWellPosed_rustBoundedPolicyOp`,
  `Papers.arxiv_2308_02148.isADPOmegaContinuous_rustBoundedPolicyOp`,
  `Papers.arxiv_2308_02148.isADPBoundedAbove_rustBoundedPolicyOp`,
  `Papers.arxiv_2308_02148.exists_rustPolicyOp_not_eq_stbe`,
  `Papers.arxiv_2308_02148.integrable_rustShockStep`,
  `Papers.arxiv_2308_02148.rustShockPolicyOp`,
  `Papers.arxiv_2308_02148.isRegular_rustShockPolicyOp`,
  `Papers.arxiv_2308_02148.satisfiesBellman_rustShockPolicyOp_iff`.

## Source correspondence

Corresponds to `adps_3.tex` (`arXiv:2308.02148`):

- Subsection 3.4:
  `empiricalPolicyOp`, `isRegular_empiricalPolicyOp`, `hasBellmanSup_empiricalPolicyOp`,
  `bellmanOp_empiricalPolicyOp_apply`, `satisfiesBellman_empiricalPolicyOp_iff`,
  `exists_not_isRegular_empiricalPolicyOp`.
- Subsection 3.5: `approxADP`, `IsGreedy.approxADP`,
  `IsRegular.approxADP`, `IsFiniteADP.approxADP`, `bellmanOp_approxADP_of_isRegular`.
- Subsection 3.6 and Example 4.3
  (`\label{eg:structos}`, lines 939–944): `RustBoundedSpace`, `RustShockPolicy`,
  `integrable_rustReward`, `rustPolicyOp`, `isRegular_rustPolicyOp`,
  `satisfiesBellman_rustPolicyOp_iff`, `satisfiesBellman_rustPolicyOp_iff_stbe_of_addSeparable`,
  `rustBoundedPolicyOp`, `isFiniteADP_rustBoundedPolicyOp`,
  `isADPOrderStable_rustBoundedPolicyOp`, `isWellPosed_rustBoundedPolicyOp`,
  `isADPOmegaContinuous_rustBoundedPolicyOp`, `isADPBoundedAbove_rustBoundedPolicyOp`,
  `exists_rustPolicyOp_not_eq_stbe`, `integrable_rustShockStep`, `rustShockPolicyOp`,
  `isRegular_rustShockPolicyOp`, `satisfiesBellman_rustShockPolicyOp_iff`.

## Formalization Notes

In Subsection 3.6 (`\label{ss:struct}`, lines 835–871), Eq. `\label{eq:stbe}` places
$\max_{a' \in \mathsf{A}}$ inside the shock expectation $\int \cdots \nu(\mathrm{d}e')$, whereas
taking $\Sigma = \mathsf{A}^{\mathsf{X}}$ in Eq. `\label{eq:ruts}` places
$\max_{a' \in \mathsf{A}}$ outside $\int \cdots \nu(\mathrm{d}e')$
(`satisfiesBellman_rustPolicyOp_iff`, separated on `Bool` by `exists_rustPolicyOp_not_eq_stbe`, as
documented in `README.md#formalization-notes`). The two equations coincide over
$\Sigma = \mathsf{A}^{\mathsf{X}}$ under action-invariant shock differences
(`satisfiesBellman_rustPolicyOp_iff_stbe_of_addSeparable`), and replacing state-only policies by
measurable shock-contingent policies (`RustShockPolicy`, `rustShockPolicyOp`) yields a regular ADP
(`isRegular_rustShockPolicyOp`) whose Bellman equation recovers Eq. `\label{eq:stbe}` verbatim for
every bounded measurable reward (`satisfiesBellman_rustShockPolicyOp_iff`). Example 4.3 holds
verbatim for `(W, T)` (`rustBoundedPolicyOp`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02148

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma csSup_range_eq_of_forall_le {α : Type*} {f : α → ℝ} (a : α) (h : ∀ b, f b ≤ f a) :
    sSup (Set.range f) = f a := IsGreatest.csSup_eq ⟨⟨a, rfl⟩, Set.forall_mem_range.mpr h⟩

private lemma satisfiesBellman_iff_of_isGreedy {σ V : Type*} [PartialOrder V] {T : σ → V →o V}
    {v : V} {s : σ} (hReg : IsRegular T) (hs : IsGreedy T v s) :
    SatisfiesBellman T v ↔ v = T s v := by
  rw [satisfiesBellman_iff_bellmanOp_eq hReg.hasBellmanSup,
    ← (apply_eq_bellmanOp_iff_isGreedy hReg.hasBellmanSup v s).mpr hs, eq_comm]

private lemma abs_sum_mul_pmf_le {ι : Type*} [Fintype ι] {f p : ι → ℝ} {C : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, |f i| ≤ C) : |∑ i, f i * p i| ≤ C := by
  calc |∑ i, f i * p i|
      ≤ ∑ i, C * p i := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hp0 i)]; exact mul_le_mul_of_nonneg_right (hf i) (hp0 i)
    _ = C := by rw [← Finset.mul_sum, hp1, mul_one]

private lemma isOrderStable_of_contractingWith {P : Type*} [PartialOrder P] [MetricSpace P]
    [CompleteSpace P] [OrderClosedTopology P] [Nonempty P] {K : ℝ≥0} {f : P →o P}
    (hc : ContractingWith K f) : Order.IsOrderStable f :=
  Order.isOrderStable_of_tendsto_iterate f.monotone hc.fixedPoint_isFixedPt
    hc.tendsto_iterate_fixedPoint

private lemma exists_argmax_mdpPolicy {X A : Type*} [Finite A] {Γ : X → Set A}
    (hΓ : ∀ x, (Γ x).Nonempty) (obj : (x : X) → Γ x → ℝ) :
    ∃ s : MDPPolicy Γ, ∀ (x : X) (b : Γ x), obj x b ≤ obj x (s x) := by
  classical
  have hmax : ∀ x : X, ∃ a : Γ x, ∀ b : Γ x, obj x b ≤ obj x a := fun x ↦ by
    let _ : Fintype (Γ x) := Fintype.ofFinite (Γ x)
    have : Nonempty (Γ x) := (hΓ x).to_subtype
    exact Finset.exists_max_image Finset.univ (obj x) Finset.univ_nonempty |>.imp
      fun a ha b ↦ ha.2 b (Finset.mem_univ b)
  choose s hs using hmax
  exact ⟨s, hs⟩

/-! ### 1. Empirical Dynamic Programming -/

section EmpiricalDP
variable {Ω Ξ X A : Type*} {Γ : X → Set A}

/-- Empirical dynamic programming policy operator on `Ω → X → ℝ` for `1 ≤ n` and `0 ≤ β`. -/
noncomputable def empiricalPolicyOp (r : FeasiblePair Γ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ0 : 0 ≤ β) (F : FeasiblePair Γ → Ξ → X) (ξ : Fin n → Ω → Ξ) :
    MDPPolicy Γ → (Ω → X → ℝ) →o (Ω → X → ℝ) := fun s ↦
  { toFun := fun v ω x ↦ r ⟨(x, (s x).1), (s x).2⟩ +
      (β / (n : ℝ)) * ∑ i : Fin n, v ω (F ⟨(x, (s x).1), (s x).2⟩ (ξ i ω))
    monotone' := fun _ _ hvw ω x ↦ by
      dsimp only
      linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i
        (_ : i ∈ Finset.univ) ↦ hvw ω (F ⟨(x, (s x).1), (s x).2⟩ (ξ i ω)))
        (div_nonneg hβ0 (Nat.cast_pos.mpr hn).le)] }

variable (r : FeasiblePair Γ → ℝ) {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β)
  (F : FeasiblePair Γ → Ξ → X) (ξ : Fin n → Ω → Ξ)

theorem empiricalPolicyOp_def (s : MDPPolicy Γ) (v : Ω → X → ℝ) :
    empiricalPolicyOp r hn hβ0 F ξ s v = fun ω x ↦ r ⟨(x, (s x).1), (s x).2⟩ +
      (β / (n : ℝ)) * ∑ i : Fin n, v ω (F ⟨(x, (s x).1), (s x).2⟩ (ξ i ω)) := rfl
@[simp, grind =] theorem empiricalPolicyOp_apply (s : MDPPolicy Γ) (v : Ω → X → ℝ) (ω : Ω)
    (x : X) :
    empiricalPolicyOp r hn hβ0 F ξ s v ω x = r ⟨(x, (s x).1), (s x).2⟩ +
      (β / (n : ℝ)) * ∑ i : Fin n, v ω (F ⟨(x, (s x).1), (s x).2⟩ (ξ i ω)) := rfl

/-- Regularity of `empiricalPolicyOp` over fixed sample realizations (`[Subsingleton Ω]`). -/
theorem isRegular_empiricalPolicyOp [Subsingleton Ω] [Finite A] (hΓ : ∀ x, (Γ x).Nonempty) :
    IsRegular (empiricalPolicyOp r hn hβ0 F ξ) := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact isRegular_iff.mpr fun _ ↦
      ⟨fun x ↦ ⟨(hΓ x).choose, (hΓ x).choose_spec⟩, isGreedy_iff.mpr fun _ ω ↦ isEmptyElim ω⟩
  · refine isRegular_iff.mpr fun v ↦ ?_
    obtain ⟨s, hs⟩ := exists_argmax_mdpPolicy hΓ fun x a ↦
      r ⟨(x, a.1), a.2⟩ + (β / (n : ℝ)) * ∑ i : Fin n, v ω₀ (F ⟨(x, a.1), a.2⟩ (ξ i ω₀))
    exact ⟨s, isGreedy_iff.mpr fun t ω x ↦ Subsingleton.elim ω ω₀ ▸ hs x (t x)⟩

private lemma isLUB_empiricalPolicyOp [Finite A] (hΓ : ∀ x, (Γ x).Nonempty) (v : Ω → X → ℝ) :
    IsLUB (Set.range fun s ↦ empiricalPolicyOp r hn hβ0 F ξ s v)
      (fun ω x ↦ sSup (Set.range fun a : Γ x ↦
        r ⟨(x, a.1), a.2⟩ + (β / (n : ℝ)) * ∑ i : Fin n, v ω (F ⟨(x, a.1), a.2⟩ (ξ i ω)))) := by
  classical
  let s₀ : MDPPolicy Γ := fun y ↦ ⟨(hΓ y).choose, (hΓ y).choose_spec⟩
  refine ⟨Set.forall_mem_range.mpr fun s _ _ ↦ le_csSup (Set.finite_range _).bddAbove ⟨s _, rfl⟩,
    fun w hw ω x ↦ ?_⟩
  have : Nonempty (Γ x) := (hΓ x).to_subtype
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun a ↦ by
    simpa only [empiricalPolicyOp_apply, Function.update_self] using
      hw ⟨Function.update s₀ x a, rfl⟩ ω x)

/-- Existence of Bellman suprema for `empiricalPolicyOp` on `Ω → X → ℝ` for arbitrary `Ω`. -/
theorem hasBellmanSup_empiricalPolicyOp [Finite A] (hΓ : ∀ x, (Γ x).Nonempty) :
    HasBellmanSup (empiricalPolicyOp r hn hβ0 F ξ) :=
  hasBellmanSup_iff.mpr fun v ↦ ⟨_, isLUB_empiricalPolicyOp r hn hβ0 F ξ hΓ v⟩

/-- Pointwise Monte Carlo formula for the Bellman operator of `empiricalPolicyOp`. -/
theorem bellmanOp_empiricalPolicyOp_apply [Finite A] (hΓ : ∀ x, (Γ x).Nonempty)
    (v : Ω → X → ℝ) (ω : Ω) (x : X) :
    bellmanOp (empiricalPolicyOp r hn hβ0 F ξ)
        (hasBellmanSup_empiricalPolicyOp r hn hβ0 F ξ hΓ) v ω x =
      sSup (Set.range fun a : Γ x ↦
        r ⟨(x, a.1), a.2⟩ + (β / (n : ℝ)) * ∑ i : Fin n, v ω (F ⟨(x, a.1), a.2⟩ (ξ i ω))) :=
  congrFun (congrFun ((isLUB_bellmanOp _ _ v).unique (isLUB_empiricalPolicyOp r hn hβ0 F ξ hΓ v))
    ω) x

/-- Equivalence between `SatisfiesBellman` for `empiricalPolicyOp` and the Monte Carlo Bellman
equation on `Ω → X → ℝ`. -/
theorem satisfiesBellman_empiricalPolicyOp_iff [Finite A] (hΓ : ∀ x, (Γ x).Nonempty)
    (v : Ω → X → ℝ) : SatisfiesBellman (empiricalPolicyOp r hn hβ0 F ξ) v ↔
      ∀ (ω : Ω) (x : X), v ω x = sSup (Set.range fun a : Γ x ↦
        r ⟨(x, a.1), a.2⟩ + (β / (n : ℝ)) * ∑ i : Fin n, v ω (F ⟨(x, a.1), a.2⟩ (ξ i ω))) := by
  rw [satisfiesBellman_iff_bellmanOp_eq (hasBellmanSup_empiricalPolicyOp r hn hβ0 F ξ hΓ),
    funext_iff]
  refine forall_congr' fun ω ↦ ?_
  rw [funext_iff]
  exact forall_congr' fun x ↦ by
    rw [bellmanOp_empiricalPolicyOp_apply r hn hβ0 F ξ hΓ v ω x, eq_comm]

end EmpiricalDP

/-- Separation witness on `Bool`: `empiricalPolicyOp` satisfies `HasBellmanSup` while failing
`IsRegular` when `Ω` has distinct sample realizations. -/
theorem exists_not_isRegular_empiricalPolicyOp :
    ∃ (r : FeasiblePair (fun _ : Bool ↦ (Set.univ : Set Bool)) → ℝ)
      (F : FeasiblePair (fun _ : Bool ↦ (Set.univ : Set Bool)) → Bool → Bool)
      (ξ : Fin 1 → Bool → Bool),
      HasBellmanSup (empiricalPolicyOp r le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) F ξ) ∧
        ¬ IsRegular (empiricalPolicyOp r le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) F ξ) := by
  refine ⟨fun _ ↦ 0, fun g _ ↦ g.1.2, fun _ ω ↦ ω, hasBellmanSup_empiricalPolicyOp _ le_rfl
    (by norm_num) _ _ (fun _ ↦ ⟨true, trivial⟩), fun hReg ↦ ?_⟩
  obtain ⟨s, hs⟩ := isRegular_iff.mp hReg (fun ω x : Bool ↦ if ω == x then (1 : ℝ) else 0)
  cases hsf : (s false).1
  · have hle := (isGreedy_iff.mp hs) (fun _ ↦ ⟨true, trivial⟩) true false
    simp [empiricalPolicyOp_apply, hsf] at hle
    linarith
  · have hle := (isGreedy_iff.mp hs) (fun _ ↦ ⟨false, trivial⟩) false false
    simp [empiricalPolicyOp_apply, hsf] at hle
    linarith

/-! ### 2. Approximate Dynamic Programming -/

section ApproxDP
variable {σ V : Type*} [PartialOrder V]

/-- Approximate dynamic program $\mathcal{T}_A = \{A \circ T_s\}_{s \in \sigma}$. -/
def approxADP (A : V →o V) (T : σ → V →o V) : σ → V →o V := fun s ↦ A.comp (T s)
theorem approxADP_def (A : V →o V) (T : σ → V →o V) : approxADP A T = fun s ↦ A.comp (T s) := rfl
@[simp, grind =] theorem approxADP_apply (A : V →o V) (T : σ → V →o V) (s : σ) (v : V) :
    approxADP A T s v = A (T s v) := rfl

/-- Post-composing with `A : V →o V` preserves `$v$-greedy` policies. -/
theorem IsGreedy.approxADP {T : σ → V →o V} {v : V} {s : σ} (h : IsGreedy T v s) (A : V →o V) :
    IsGreedy (approxADP A T) v s := isGreedy_iff.mpr fun t ↦ A.monotone ((isGreedy_iff.mp h) t)

/-- Post-composing a regular ADP `T` with `A : V →o V` preserves regularity. -/
theorem IsRegular.approxADP {T : σ → V →o V} (h : IsRegular T) (A : V →o V) :
    IsRegular (approxADP A T) :=
  isRegular_iff.mpr fun v ↦ let ⟨s, hs⟩ := isRegular_iff.mp h v; ⟨s, hs.approxADP A⟩

/-- Post-composing a finite ADP `T` with `A : V →o V` preserves finiteness. -/
theorem IsFiniteADP.approxADP {T : σ → V →o V} (h : IsFiniteADP T) (A : V →o V) :
    IsFiniteADP (approxADP A T) :=
  isFiniteADP_iff.mpr <| ((isFiniteADP_iff.mp h).image (fun op ↦ A.comp op)).subset
    (by rintro _ ⟨s, rfl⟩; exact ⟨T s, ⟨s, rfl⟩, rfl⟩)

/-- Under regularity of `T`, the Bellman operator of `approxADP A T` equals `A ∘ bellmanOp T`. -/
theorem bellmanOp_approxADP_of_isRegular {T : σ → V →o V} (hReg : IsRegular T) (A : V →o V)
    (v : V) : bellmanOp (approxADP A T) (hReg.approxADP A).hasBellmanSup v =
      A (bellmanOp T hReg.hasBellmanSup v) := by
  obtain ⟨s, hs⟩ := isRegular_iff.mp hReg v
  rw [← (apply_eq_bellmanOp_iff_isGreedy (hReg.approxADP A).hasBellmanSup v s).mpr
      (hs.approxADP A),
    approxADP_apply, (apply_eq_bellmanOp_iff_isGreedy hReg.hasBellmanSup v s).mpr hs]

end ApproxDP

/-! ### 3. Dynamic Structural Estimation -/

/-- Invariant bounded space $W = \{g : X \times A \to \mathbb{R} \mid \forall p, |g(p)| \le
M / (1 - \beta)\}$. -/
abbrev RustBoundedSpace (X A : Type*) (M β : ℝ) : Type _ :=
  {g : X × A → ℝ // ∀ p, |g p| ≤ M / (1 - β)}

/-- Measurable shock-contingent discrete-choice policies `s : X → E → A` whose action fibers
`{e : E | s x e = a}` are measurable for every state `x : X` and action `a : A`. -/
abbrev RustShockPolicy (X A E : Type*) [MeasurableSpace E] : Type _ :=
  {s : X → E → A // ∀ x a, MeasurableSet {e : E | s x e = a}}

section StructuralEstimation
variable {X A E : Type*} [MeasurableSpace E]

/-- Every bounded measurable shock-dependent reward `e ↦ r x a e` is Bochner integrable. -/
theorem integrable_rustReward (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    {M : ℝ} (hr_bdd : ∀ x a e, |r x a e| ≤ M) (x : X) (a : A) : Integrable (r x a) ν :=
  (integrable_const M).mono' (hr_meas x a).aestronglyMeasurable
    (.of_forall fun e ↦ Real.norm_eq_abs (r x a e) ▸ hr_bdd x a e)

private lemma integral_rustStep_eq (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    {M : ℝ} (hr_bdd : ∀ x a e, |r x a e| ≤ M) (β : ℝ) (g : X × A → ℝ) (x' : X) (a' : A) :
    ∫ e', (r x' a' e' + β * g (x', a')) ∂ν = (∫ e', r x' a' e' ∂ν) + β * g (x', a') := by
  rw [integral_add (integrable_rustReward ν hr_meas hr_bdd x' a') (integrable_const _),
    integral_const, probReal_univ, one_smul]

variable [Fintype X]

/-- Rust discrete-choice policy operator on expected post-action value functions `X × A → ℝ`
over stationary state-only policies `X → A`. -/
noncomputable def rustPolicyOp (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    {M : ℝ} (hr_bdd : ∀ x a e, |r x a e| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β)
    {P : X × A → X → ℝ} (hP0 : ∀ p x', 0 ≤ P p x') :
    (X → A) → (X × A → ℝ) →o (X × A → ℝ) := fun s ↦
  { toFun := fun g p ↦ ∑ x', (∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν) * P p x'
    monotone' := fun _ _ hg p ↦ Finset.sum_le_sum fun x' _ ↦
      mul_le_mul_of_nonneg_right (integral_mono
        ((integrable_rustReward ν hr_meas hr_bdd x' (s x')).add (integrable_const _))
        ((integrable_rustReward ν hr_meas hr_bdd x' (s x')).add (integrable_const _))
        fun _ ↦ add_le_add_right (mul_le_mul_of_nonneg_left (hg _) hβ0) _) (hP0 p x') }

variable (ν : Measure E) [IsProbabilityMeasure ν]
  {r : X → A → E → ℝ} (hr_meas : ∀ x a, Measurable (r x a))
  {M : ℝ} (hr_bdd : ∀ x a e, |r x a e| ≤ M)
  {β : ℝ} (hβ0 : 0 ≤ β) {P : X × A → X → ℝ} (hP0 : ∀ p x', 0 ≤ P p x')

theorem rustPolicyOp_def (s : X → A) (g : X × A → ℝ) : rustPolicyOp ν hr_meas hr_bdd hβ0 hP0 s g =
    fun p ↦ ∑ x', (∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν) * P p x' := rfl
@[simp, grind =] theorem rustPolicyOp_apply (s : X → A) (g : X × A → ℝ) (p : X × A) :
    rustPolicyOp ν hr_meas hr_bdd hβ0 hP0 s g p =
      ∑ x', (∫ e', (r x' (s x') e' + β * g (x', s x')) ∂ν) * P p x' := rfl

/-- Regularity of `rustPolicyOp` when `A` is finite and nonempty. -/
theorem isRegular_rustPolicyOp [Finite A] [Nonempty A] :
    IsRegular (rustPolicyOp ν hr_meas hr_bdd hβ0 hP0) := isRegular_iff.mpr fun g ↦ by
  obtain ⟨s, hs⟩ := exists_argmax_mdpPolicy (Γ := fun _ : X ↦ (Set.univ : Set A))
    (fun _ ↦ Set.univ_nonempty) (fun x' a' ↦ ∫ e', (r x' a'.1 e' + β * g (x', a'.1)) ∂ν)
  exact ⟨fun x' ↦ (s x').1, isGreedy_iff.mpr fun t p ↦ Finset.sum_le_sum fun x' _ ↦
    mul_le_mul_of_nonneg_right (hs x' ⟨t x', trivial⟩) (hP0 p x')⟩

/-- Exact characterization of `SatisfiesBellman` for `rustPolicyOp` over policies `X → A`. -/
theorem satisfiesBellman_rustPolicyOp_iff [Finite A] [Nonempty A] (g : X × A → ℝ) :
    SatisfiesBellman (rustPolicyOp ν hr_meas hr_bdd hβ0 hP0) g ↔
      ∀ p : X × A, g p = ∑ x', sSup (Set.range fun a' : A ↦
        ∫ e', (r x' a' e' + β * g (x', a')) ∂ν) * P p x' := by
  obtain ⟨s, hs⟩ := exists_argmax_mdpPolicy (Γ := fun _ : X ↦ (Set.univ : Set A))
    (fun _ ↦ Set.univ_nonempty) (fun x' a' ↦ ∫ e', (r x' a'.1 e' + β * g (x', a'.1)) ∂ν)
  rw [satisfiesBellman_iff_of_isGreedy (isRegular_rustPolicyOp ν hr_meas hr_bdd hβ0 hP0)
    (s := fun x' ↦ (s x').1) (isGreedy_iff.mpr fun t p ↦ Finset.sum_le_sum fun x' _ ↦
      mul_le_mul_of_nonneg_right (hs x' ⟨t x', trivial⟩) (hP0 p x')), funext_iff]
  exact forall_congr' fun p ↦ by
    rw [rustPolicyOp_apply]
    simp only [fun x' ↦ (csSup_range_eq_of_forall_le (s x').1 fun b' ↦ hs x' ⟨b', trivial⟩).symm]

/-- Under action-invariant shock differences, `SatisfiesBellman` for `rustPolicyOp` coincides with
the integrated-maximum Bellman equation. -/
theorem satisfiesBellman_rustPolicyOp_iff_stbe_of_addSeparable [Finite A] [Nonempty A]
    (hr_sep : ∀ x' a₁ a₂ e₁ e₂, r x' a₁ e₁ - r x' a₂ e₁ = r x' a₁ e₂ - r x' a₂ e₂)
    (g : X × A → ℝ) : SatisfiesBellman (rustPolicyOp ν hr_meas hr_bdd hβ0 hP0) g ↔
      ∀ p : X × A, g p = ∑ x', (∫ e', sSup (Set.range fun a' : A ↦
        r x' a' e' + β * g (x', a')) ∂ν) * P p x' := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [satisfiesBellman_rustPolicyOp_iff]
  refine forall_congr' fun p ↦ ?_
  have hsum_eq : ∑ x', sSup (Set.range fun a' : A ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν) *
        P p x' =
      ∑ x', (∫ e', sSup (Set.range fun a' : A ↦ r x' a' e' + β * g (x', a')) ∂ν) * P p x' := by
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    congr 1
    obtain ⟨e₀⟩ : Nonempty E := Measure.nonempty_of_neZero ν
    obtain ⟨aStar, _, haStar⟩ := Finset.exists_max_image Finset.univ
      (fun a' : A ↦ r x' a' e₀ + β * g (x', a')) Finset.univ_nonempty
    have hmax_pt : ∀ (e' : E) (b' : A),
        r x' b' e' + β * g (x', b') ≤ r x' aStar e' + β * g (x', aStar) := fun e' b' ↦ by
      linarith [haStar b' (Finset.mem_univ b'), hr_sep x' aStar b' e' e₀]
    rw [csSup_range_eq_of_forall_le (f := fun a' : A ↦ ∫ e', (r x' a' e' + β * g (x', a')) ∂ν)
      aStar fun b' ↦ integral_mono
        ((integrable_rustReward ν hr_meas hr_bdd x' b').add (integrable_const _))
        ((integrable_rustReward ν hr_meas hr_bdd x' aStar).add (integrable_const _))
        (fun e' ↦ hmax_pt e' b')]
    simp_rw [fun e' ↦ csSup_range_eq_of_forall_le aStar (hmax_pt e')]
  rw [hsum_eq]

/-- Restriction of `rustPolicyOp` to `RustBoundedSpace X A M β`. -/
noncomputable def rustBoundedPolicyOp (hM : 0 ≤ M) (hβ1 : β < 1) (hP1 : ∀ p, ∑ x', P p x' = 1) :
    (X → A) → RustBoundedSpace X A M β →o RustBoundedSpace X A M β := fun s ↦
  { toFun := fun g ↦ ⟨rustPolicyOp ν hr_meas hr_bdd hβ0 hP0 s g.1, fun p ↦ by
      have h1β : 0 < 1 - β := sub_pos.mpr hβ1
      have _ := hM
      rw [rustPolicyOp_apply]
      refine abs_sum_mul_pmf_le (hP0 p) (hP1 p) fun x' ↦ ?_
      calc |∫ e', (r x' (s x') e' + β * g.1 (x', s x')) ∂ν|
          ≤ ∫ e', ‖r x' (s x') e' + β * g.1 (x', s x')‖ ∂ν := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm fun e' ↦ r x' (s x') e' + β * g.1 (x', s x')
        _ ≤ ∫ _e', (M + β * (M / (1 - β))) ∂ν := integral_mono
            (((integrable_rustReward ν hr_meas hr_bdd x' (s x')).add (integrable_const _)).norm)
            (integrable_const _) fun e' ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_add_le _ _).trans (add_le_add (hr_bdd x' (s x') e')
                (by rw [abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul_of_nonneg_left (g.2 _) hβ0))
        _ = M / (1 - β) := by
            rw [integral_const, probReal_univ, one_smul]
            field_simp [h1β.ne']
            ring⟩
    monotone' := fun _ _ hg ↦ (rustPolicyOp ν hr_meas hr_bdd hβ0 hP0 s).monotone hg }

section RustBounded
variable (hM : 0 ≤ M) (hβ1 : β < 1) (hP1 : ∀ p, ∑ x', P p x' = 1)

theorem rustBoundedPolicyOp_def (s : X → A) (g : RustBoundedSpace X A M β) :
    (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s g).1 =
      rustPolicyOp ν hr_meas hr_bdd hβ0 hP0 s g.1 := rfl
@[simp, grind =] theorem coe_rustBoundedPolicyOp_apply
    (s : X → A) (g : RustBoundedSpace X A M β) (p : X × A) :
    (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s g).1 p =
      rustPolicyOp ν hr_meas hr_bdd hβ0 hP0 s g.1 p := rfl

/-- Finiteness (`IsFiniteADP`) of the bounded Rust structural ADP `(W, T)`. -/
theorem isFiniteADP_rustBoundedPolicyOp [Finite A] :
    IsFiniteADP (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1) :=
  IsFiniteADP.of_finite _

private lemma contractingWith_rustBoundedPolicyOp [Fintype A] (s : X → A) :
    ContractingWith ⟨β, hβ0⟩ (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s) := by
  refine ⟨Subtype.mk_lt_mk.mpr hβ1, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  change dist (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s g₁).1
    (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s g₂).1 ≤ β * dist g₁.1 g₂.1
  rw [dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)]
  intro p
  rw [Real.dist_eq, coe_rustBoundedPolicyOp_apply, coe_rustBoundedPolicyOp_apply,
    rustPolicyOp_apply, rustPolicyOp_apply, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ x' : X, (∫ e', (r x' (s x') e' + β * g₁.1 (x', s x')) ∂ν) * P p x' -
      (∫ e', (r x' (s x') e' + β * g₂.1 (x', s x')) ∂ν) * P p x' =
        (β * (g₁.1 (x', s x') - g₂.1 (x', s x'))) * P p x' from fun x' ↦ by
    rw [integral_rustStep_eq ν hr_meas hr_bdd β g₁.1,
      integral_rustStep_eq ν hr_meas hr_bdd β g₂.1]
    ring]
  refine abs_sum_mul_pmf_le (hP0 p) (hP1 p) fun x' ↦ ?_
  rw [abs_mul, abs_of_nonneg hβ0, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist g₁.1 g₂.1 (x', s x')) hβ0

/-- Order stability (`IsADPOrderStable`) of the bounded Rust structural ADP `(W, T)`. -/
theorem isADPOrderStable_rustBoundedPolicyOp [Finite A] :
    IsADPOrderStable (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1) := by
  let _ : Fintype A := Fintype.ofFinite A
  have hclosed : IsClosed {g : X × A → ℝ | ∀ p, |g p| ≤ M / (1 - β)} := by
    rw [show {g : X × A → ℝ | ∀ p, |g p| ≤ M / (1 - β)} =
      ⋂ p : X × A, {g : X × A → ℝ | |g p| ≤ M / (1 - β)} by ext g; simp]
    exact isClosed_iInter fun p ↦
      isClosed_le (continuous_abs.comp (continuous_apply p)) continuous_const
  let _ : CompleteSpace (RustBoundedSpace X A M β) := hclosed.completeSpace_coe
  have : Nonempty (RustBoundedSpace X A M β) :=
    ⟨⟨0, fun _ ↦ by simp [div_nonneg hM (sub_pos.mpr hβ1).le]⟩⟩
  exact isADPOrderStable_iff.mpr fun s ↦ isOrderStable_of_contractingWith
    (contractingWith_rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s)

/-- Well-posedness (`IsWellPosed`) of the bounded Rust structural ADP `(W, T)`. -/
theorem isWellPosed_rustBoundedPolicyOp [Finite A] :
    IsWellPosed (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1) :=
  (isADPOrderStable_rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1).isWellPosed

/-- $\omega$-order continuity (`IsADPOmegaContinuous`) of `(W, T)`. -/
theorem isADPOmegaContinuous_rustBoundedPolicyOp :
    IsADPOmegaContinuous (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1) := by
  refine isADPOmegaContinuous_iff.mpr fun s ↦
    Order.isOmegaContinuous_iff_isLUB.mpr fun u g hu hg ↦ ?_
  have hbnd : ∀ p : X × A, BddAbove (Set.range fun n ↦ (u n).1 p) := fun p ↦
    ⟨M / (1 - β), Set.forall_mem_range.mpr fun n ↦ (abs_le.mp ((u n).2 p)).2⟩
  have hg_eq : g = ⟨fun p ↦ ⨆ n, (u n).1 p, fun p ↦ abs_le.mpr
      ⟨by linarith [(abs_le.mp ((u 0).2 p)).1, le_ciSup (hbnd p) 0],
        ciSup_le fun n ↦ (abs_le.mp ((u n).2 p)).2⟩⟩ :=
    hg.unique ⟨Set.forall_mem_range.mpr fun n p ↦ le_ciSup (hbnd p) n,
      fun w hw p ↦ ciSup_le fun n ↦ hw ⟨n, rfl⟩ p⟩
  have htend : ∀ p : X × A, Tendsto (fun n ↦ (u n).1 p) atTop (𝓝 (g.1 p)) := fun p ↦
    hg_eq ▸ tendsto_atTop_ciSup (fun _ _ hmn ↦ hu hmn p) (hbnd p)
  refine ⟨Set.forall_mem_range.mpr fun n ↦
    (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s).monotone (hg.1 ⟨n, rfl⟩),
    fun w hw p ↦ ?_⟩
  have htend_T : Tendsto
      (fun n ↦ (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s (u n)).1 p) atTop
      (𝓝 ((rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s g).1 p)) := by
    simp only [coe_rustBoundedPolicyOp_apply, rustPolicyOp_apply,
      integral_rustStep_eq ν hr_meas hr_bdd]
    exact tendsto_finsetSum Finset.univ fun x' _ ↦
      (tendsto_const_nhds.add ((htend (x', s x')).const_mul β)).mul_const (P p x')
  exact le_of_tendsto' htend_T fun n ↦ hw ⟨n, rfl⟩ p

/-- Boundedness from above (`IsADPBoundedAbove`) of the bounded Rust structural ADP `(W, T)`. -/
theorem isADPBoundedAbove_rustBoundedPolicyOp :
    IsADPBoundedAbove (rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1) := by
  have h1β : 0 ≤ M / (1 - β) := div_nonneg hM (sub_pos.mpr hβ1).le
  refine isADPBoundedAbove_iff.mpr ⟨⟨fun _ ↦ M / (1 - β), fun _ ↦ by rw [abs_of_nonneg h1β]⟩,
    fun s p ↦ (le_abs_self _).trans ((rustBoundedPolicyOp ν hr_meas hr_bdd hβ0 hP0 hM hβ1 hP1 s
      ⟨fun _ ↦ M / (1 - β), fun _ ↦ by rw [abs_of_nonneg h1β]⟩).2 p)⟩

end RustBounded
end StructuralEstimation

/-- Counterexample demonstrating that for shock-blind policies `s : X → A`, `SatisfiesBellman` of
`rustPolicyOp` strictly disagrees with the integrated-maximum Bellman equation on `Bool`. -/
theorem exists_rustPolicyOp_not_eq_stbe : ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν)
    (r : Bool → Bool → Bool → ℝ) (hr_meas : ∀ x a, Measurable (r x a))
    (hr_bdd : ∀ x a e, |r x a e| ≤ (1 : ℝ)) (P : Bool × Bool → Bool → ℝ)
    (hP0 : ∀ p x', 0 ≤ P p x'), (∀ p, ∑ x', P p x' = 1) ∧
    SatisfiesBellman (rustPolicyOp ν hr_meas hr_bdd (by norm_num : (0 : ℝ) ≤ 1 / 2) hP0)
      (fun _ ↦ 1) ∧ (fun _ : Bool × Bool ↦ (1 : ℝ)) (false, false) ≠ ∑ x',
      (∫ e', sSup (Set.range fun a' : Bool ↦ r x' a' e' + (1 / 2 : ℝ) * 1) ∂ν) *
        P (false, false) x' := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  let r : Bool → Bool → Bool → ℝ := fun _ a e ↦ if a == e then 1 else 0
  have hr_bdd : ∀ x a e, |r x a e| ≤ (1 : ℝ) := fun _ _ _ ↦ by
    dsimp only [r]; split_ifs <;> norm_num
  let P : Bool × Bool → Bool → ℝ := fun _ x' ↦ if x' then 0 else 1
  have hP0 : ∀ p x', 0 ≤ P p x' := fun _ _ ↦ by dsimp only [P]; split_ifs <;> norm_num
  have hf_int : ∀ f : Bool → ℝ, ∫ e', f e' ∂ν = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true :=
    fun f ↦ by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [ν, Measure.real]
      ring
  have hint_const : ∀ a : Bool, ∫ e', (r false a e' + (1 / 2 : ℝ)) ∂ν = 1 := fun a ↦ by
    rw [hf_int]; cases a <;> norm_num [r]
  have hBell : SatisfiesBellman (rustPolicyOp ν (fun _ _ ↦ Measurable.of_discrete) hr_bdd
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hP0) (fun _ ↦ 1) := by
    rw [satisfiesBellman_rustPolicyOp_iff]
    intro _
    simp only [Fintype.sum_bool, P, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
    rw [csSup_range_eq_of_forall_le false fun b ↦ by rw [hint_const b, hint_const false],
      hint_const false]
  have hsup_two : ∀ e' : Bool,
      sSup (Set.range fun a' : Bool ↦ r false a' e' + (1 / 2 : ℝ)) = 3 / 2 := fun e' ↦
    (csSup_range_eq_of_forall_le e' fun a' ↦ by cases a' <;> cases e' <;> norm_num [r]).trans
      (by simp [r]; norm_num)
  refine ⟨ν, hν_prob, r, fun _ _ ↦ Measurable.of_discrete, hr_bdd, P, hP0, fun _ ↦ by simp [P],
    hBell, ?_⟩
  simp only [Fintype.sum_bool, P, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
  rw [hf_int, hsup_two false, hsup_two true]
  norm_num

/-! ### 4. Shock-Contingent Policies for Dynamic Structural Estimation -/

section RustShockContingent
variable {X A E : Type*} [MeasurableSpace E] [Finite A]

private lemma exists_argmax_rustShockPolicy [Nonempty A] {obj : X → A → E → ℝ}
    (hobj_meas : ∀ x a, Measurable (obj x a)) :
    ∃ s : RustShockPolicy X A E, ∀ (x : X) (e : E) (b : A), obj x b e ≤ obj x (s.1 x e) e := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let eqv : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let S (x : X) (e : E) : Finset (Fin (Fintype.card A)) :=
    Finset.univ.filter fun j ↦ ∀ k, obj x (eqv.symm k) e ≤ obj x (eqv.symm j) e
  have hS_ne (x : X) (e : E) : (S x e).Nonempty := by
    have : Nonempty (Fin (Fintype.card A)) := Nonempty.map eqv inferInstance
    obtain ⟨j, hj_mem, hj_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j ↦ obj x (eqv.symm j) e) Finset.univ_nonempty
    exact ⟨j, Finset.mem_filter.mpr ⟨hj_mem, fun k ↦ hj_max k (Finset.mem_univ k)⟩⟩
  let idx (x : X) (e : E) : Fin (Fintype.card A) := (S x e).min' (hS_ne x e)
  refine ⟨⟨fun x e ↦ eqv.symm (idx x e), fun x a ↦ ?_⟩, fun x e b ↦ ?_⟩
  · have hset : {e : E | eqv.symm (idx x e) = a} =
        (⋂ k : Fin (Fintype.card A), {e : E | obj x (eqv.symm k) e ≤ obj x a e}) ∩
          ⋂ k : {k : Fin (Fintype.card A) // k < eqv a},
            {e : E | obj x (eqv.symm k.1) e < obj x a e} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
      constructor
      · intro h
        have hidx : idx x e = eqv a := eqv.symm_apply_eq.mp h
        have hmem : eqv a ∈ S x e := hidx ▸ Finset.min'_mem (S x e) (hS_ne x e)
        have hmax : ∀ k, obj x (eqv.symm k) e ≤ obj x a e := by
          simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, eqv.symm_apply_apply]
            using hmem
        refine ⟨hmax, fun k hk ↦ lt_of_le_not_ge (hmax k) fun hle ↦ ?_⟩
        have hk_mem : k ∈ S x e := Finset.mem_filter.mpr
          ⟨Finset.mem_univ k, fun m ↦ (hmax m).trans hle⟩
        exact not_le_of_gt hk (hidx ▸ Finset.min'_le (S x e) k hk_mem)
      · rintro ⟨hmax, hlt⟩
        apply eqv.symm_apply_eq.mpr
        have ha_mem : eqv a ∈ S x e := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun k ↦ by simpa only [eqv.symm_apply_apply] using hmax k⟩
        have hle : idx x e ≤ eqv a := Finset.min'_le (S x e) (eqv a) ha_mem
        refine le_antisymm hle (not_lt.mp fun hlt_idx ↦ ?_)
        have hidx_mem := Finset.min'_mem (S x e) (hS_ne x e)
        have hge : obj x a e ≤ obj x (eqv.symm (idx x e)) e := by
          have := (Finset.mem_filter.mp hidx_mem).2 (eqv a)
          simpa only [eqv.symm_apply_apply] using this
        exact not_lt_of_ge hge (hlt (idx x e) hlt_idx)
    rw [hset]
    exact (MeasurableSet.iInter fun k ↦ measurableSet_le (hobj_meas x (eqv.symm k))
      (hobj_meas x a)).inter
      (MeasurableSet.iInter fun k ↦ measurableSet_lt (hobj_meas x (eqv.symm k.1)) (hobj_meas x a))
  · have hidx_mem := Finset.min'_mem (S x e) (hS_ne x e)
    simpa only [eqv.symm_apply_apply] using (Finset.mem_filter.mp hidx_mem).2 (eqv b)

/-- For a finite action space `A`, the one-step shock-contingent payoff
`e' ↦ r x' (s.1 x' e') e' + β * g (x', s.1 x' e')` of any `s : RustShockPolicy X A E` is Bochner
integrable with respect to `ν`. -/
theorem integrable_rustShockStep (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    {M : ℝ} (hr_bdd : ∀ x a e, |r x a e| ≤ M) (β : ℝ) (g : X × A → ℝ)
    (s : RustShockPolicy X A E) (x' : X) :
    Integrable (fun e' ↦ r x' (s.1 x' e') e' + β * g (x', s.1 x' e')) ν := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have heq : (fun e' ↦ r x' (s.1 x' e') e' + β * g (x', s.1 x' e')) =
      ∑ a : A, {e' : E | s.1 x' e' = a}.indicator (fun e' ↦ r x' a e' + β * g (x', a)) := by
    ext e'
    rw [Finset.sum_apply, Finset.sum_eq_single (s.1 x' e')]
    · simp
    · intro a _ ha
      exact Set.indicator_of_notMem (by simpa [eq_comm] using ha) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.univ.induction_on (integrable_zero _ _ _) fun a S ha ih ↦ ?_
  rw [Finset.sum_insert ha]
  exact (((integrable_rustReward ν hr_meas hr_bdd x' a).add (integrable_const _)).indicator
    (s.2 x' a)).add ih

variable [Fintype X]

/-- Shock-contingent Rust discrete-choice policy operator on expected post-action value functions
`X × A → ℝ`, evaluating measurable shock-contingent policies `s : RustShockPolicy X A E` inside
the shock expectation. -/
noncomputable def rustShockPolicyOp (ν : Measure E) [IsProbabilityMeasure ν]
    {r : X → A → E → ℝ} (hr_meas : ∀ x a, Measurable (r x a))
    {M : ℝ} (hr_bdd : ∀ x a e, |r x a e| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β)
    {P : X × A → X → ℝ} (hP0 : ∀ p x', 0 ≤ P p x') :
    RustShockPolicy X A E → (X × A → ℝ) →o (X × A → ℝ) := fun s ↦
  { toFun := fun g p ↦
      ∑ x', (∫ e', (r x' (s.1 x' e') e' + β * g (x', s.1 x' e')) ∂ν) * P p x'
    monotone' := fun _ _ hg p ↦ Finset.sum_le_sum fun x' _ ↦
      mul_le_mul_of_nonneg_right (integral_mono
        (integrable_rustShockStep ν hr_meas hr_bdd β _ s x')
        (integrable_rustShockStep ν hr_meas hr_bdd β _ s x')
        fun _ ↦ add_le_add_right (mul_le_mul_of_nonneg_left (hg _) hβ0) _) (hP0 p x') }

variable (ν : Measure E) [IsProbabilityMeasure ν]
  {r : X → A → E → ℝ} (hr_meas : ∀ x a, Measurable (r x a))
  {M : ℝ} (hr_bdd : ∀ x a e, |r x a e| ≤ M)
  {β : ℝ} (hβ0 : 0 ≤ β) {P : X × A → X → ℝ} (hP0 : ∀ p x', 0 ≤ P p x')

theorem rustShockPolicyOp_def (s : RustShockPolicy X A E) (g : X × A → ℝ) :
    rustShockPolicyOp ν hr_meas hr_bdd hβ0 hP0 s g =
      fun p ↦ ∑ x', (∫ e', (r x' (s.1 x' e') e' + β * g (x', s.1 x' e')) ∂ν) * P p x' := rfl
@[simp, grind =] theorem rustShockPolicyOp_apply (s : RustShockPolicy X A E) (g : X × A → ℝ)
    (p : X × A) :
    rustShockPolicyOp ν hr_meas hr_bdd hβ0 hP0 s g p =
      ∑ x', (∫ e', (r x' (s.1 x' e') e' + β * g (x', s.1 x' e')) ∂ν) * P p x' := rfl

/-- Regularity of `rustShockPolicyOp` over measurable shock-contingent policies when `A` is finite
and nonempty. -/
theorem isRegular_rustShockPolicyOp [Nonempty A] :
    IsRegular (rustShockPolicyOp ν hr_meas hr_bdd hβ0 hP0) := isRegular_iff.mpr fun g ↦ by
  obtain ⟨s, hs⟩ := exists_argmax_rustShockPolicy
    (obj := fun x' a' e' ↦ r x' a' e' + β * g (x', a'))
    (fun x' a' ↦ (hr_meas x' a').add measurable_const)
  exact ⟨s, isGreedy_iff.mpr fun t p ↦ Finset.sum_le_sum fun x' _ ↦
    mul_le_mul_of_nonneg_right (integral_mono
      (integrable_rustShockStep ν hr_meas hr_bdd β g t x')
      (integrable_rustShockStep ν hr_meas hr_bdd β g s x')
      fun e' ↦ hs x' e' (t.1 x' e')) (hP0 p x')⟩

/-- Equivalence between `SatisfiesBellman` for `rustShockPolicyOp` over measurable
shock-contingent policies and the integrated-maximum discrete-choice Bellman equation. -/
theorem satisfiesBellman_rustShockPolicyOp_iff [Nonempty A] (g : X × A → ℝ) :
    SatisfiesBellman (rustShockPolicyOp ν hr_meas hr_bdd hβ0 hP0) g ↔
      ∀ p : X × A, g p = ∑ x', (∫ e', sSup (Set.range fun a' : A ↦
        r x' a' e' + β * g (x', a')) ∂ν) * P p x' := by
  obtain ⟨s, hs⟩ := exists_argmax_rustShockPolicy
    (obj := fun x' a' e' ↦ r x' a' e' + β * g (x', a'))
    (fun x' a' ↦ (hr_meas x' a').add measurable_const)
  have hgreedy : IsGreedy (rustShockPolicyOp ν hr_meas hr_bdd hβ0 hP0) g s :=
    isGreedy_iff.mpr fun t p ↦ Finset.sum_le_sum fun x' _ ↦
      mul_le_mul_of_nonneg_right (integral_mono
        (integrable_rustShockStep ν hr_meas hr_bdd β g t x')
        (integrable_rustShockStep ν hr_meas hr_bdd β g s x')
        fun e' ↦ hs x' e' (t.1 x' e')) (hP0 p x')
  rw [satisfiesBellman_iff_of_isGreedy
    (isRegular_rustShockPolicyOp ν hr_meas hr_bdd hβ0 hP0) hgreedy, funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [rustShockPolicyOp_apply]
  simp only [fun x' e' ↦ (csSup_range_eq_of_forall_le (s.1 x' e') (hs x' e')).symm]

end RustShockContingent

end Papers.arxiv_2308_02148
