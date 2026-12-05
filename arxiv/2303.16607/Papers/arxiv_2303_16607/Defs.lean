module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Basic.Real.Basic

/-!
# Symmetric Inclusion Process: Graph Setup, Configuration Space, Generators, and Invariant Measure

Basic definitions and structural results for the symmetric inclusion process
$\mathrm{SIP}_k(G, \alpha)$ and the associated weighted random walk $\mathrm{RW}(G, \alpha)$ on
a finite weighted graph $G = (V, c)$, formalized under standard Lean axioms.

## Main declarations

* `supportGraph`, `alphaMin`, `alphaSum`: unweighted support graph, minimum site weight, and
  total site weight.
* `Xi`, `singleSite`, `addSite`, `subSite`, `moveParticle`, `equivXiOne`: $k$-particle
  configuration space $\Xi_k$ on $V$ and particle-moving operations.
* `rwRate`, `rwGen`, `rwProb`: transition rates, jump generator $A_\alpha$, and stationary
  distribution of $\mathrm{RW}(G, \alpha)$.
* `sipRate`, `sipGen`, `sipGen_apply`, `sipGen_one_eq_rwGen`: transition rates and infinitesimal
  generator $L_k$ of $\mathrm{SIP}_k(G, \alpha)$.
* `sipZ`, `sipMeasure`, `sipMeasure_addSite`, `sum_sipMeasure_eq_one`, `isProbDist_sipMeasure`,
  `sipMeasure_detailed_balance`, `isJumpReversible_sipRate`, `supportGraph_sipRate_connected`:
  normalizing constant $Z_{\alpha, k}$, reversible measure $\mu_{\alpha, k}$, detailed balance,
  and irreducibility on connected graphs.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2303_16607

/-! ### 1. Weighted graph connectivity and site weights -/

section GraphAndWeights

/-- Unweighted support graph of edge weights `c : V → V → ℝ`, joining distinct vertices `x ≠ y`
whenever both `0 < c x y` and `0 < c y x`. -/
def supportGraph {V : Type*} (c : V → V → ℝ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ 0 < c x y ∧ 0 < c y x
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `supportGraph`. -/
theorem supportGraph_def {V : Type*} :
    supportGraph (V := V) = fun c ↦
      { Adj := fun x y ↦ x ≠ y ∧ 0 < c x y ∧ 0 < c y x
        symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `supportGraph c`. -/
@[simp, grind =]
theorem supportGraph_adj {V : Type*} (c : V → V → ℝ) (x y : V) :
    (supportGraph c).Adj x y ↔ x ≠ y ∧ 0 < c x y ∧ 0 < c y x := by rfl

/-- Simplified adjacency characterization when the edge weights are symmetric. -/
theorem supportGraph_adj_iff_pos {V : Type*} {c : V → V → ℝ} (hc : ∀ x y, c x y = c y x)
    (x y : V) : (supportGraph c).Adj x y ↔ x ≠ y ∧ 0 < c x y := by
  simp [hc x y]

/-- Adjacent vertices in `supportGraph c` are distinct. -/
theorem supportGraph_adj_ne {V : Type*} {c : V → V → ℝ} {x y : V}
    (h : (supportGraph c).Adj x y) : x ≠ y := h.1

/-- Forward weight positivity along an edge of `supportGraph c`. -/
theorem supportGraph_adj_pos_left {V : Type*} {c : V → V → ℝ} {x y : V}
    (h : (supportGraph c).Adj x y) : 0 < c x y := h.2.1

/-- Reverse weight positivity along an edge of `supportGraph c`. -/
theorem supportGraph_adj_pos_right {V : Type*} {c : V → V → ℝ} {x y : V}
    (h : (supportGraph c).Adj x y) : 0 < c y x := h.2.2

/-- Minimum site weight $\alpha_{\min} = \min_{x \in V} \alpha_x$ on a nonempty finite type. -/
def alphaMin {V : Type*} [Fintype V] [Nonempty V] (α : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty α

/-- Definitional expansion of `alphaMin`. -/
theorem alphaMin_def {V : Type*} [Fintype V] [Nonempty V] :
    alphaMin (V := V) = fun α ↦ Finset.univ.inf' Finset.univ_nonempty α := by rfl

/-- Pointwise evaluation formula for `alphaMin`. -/
theorem alphaMin_apply {V : Type*} [Fintype V] [Nonempty V] (α : V → ℝ) :
    alphaMin α = Finset.univ.inf' Finset.univ_nonempty α := by rfl

/-- Every site weight is at least `alphaMin α`. -/
theorem alphaMin_le {V : Type*} [Fintype V] [Nonempty V] (α : V → ℝ) (x : V) :
    alphaMin α ≤ α x :=
  Finset.inf'_le α (Finset.mem_univ x)

/-- Lower bound criterion for `alphaMin α`. -/
theorem le_alphaMin {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} {r : ℝ}
    (hr : ∀ x, r ≤ α x) : r ≤ alphaMin α :=
  (Finset.le_inf'_iff Finset.univ_nonempty α).mpr fun x _ ↦ hr x

/-- Strict positivity of `alphaMin α` when all site weights are positive. -/
theorem alphaMin_pos {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) :
    0 < alphaMin α :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hα x

/-- Attainment of `alphaMin α` at some vertex $x \in V$. -/
theorem exists_eq_alphaMin {V : Type*} [Fintype V] [Nonempty V] (α : V → ℝ) :
    ∃ x : V, α x = alphaMin α := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
  exact ⟨x, hx.symm⟩

/-- Total site weight $|\alpha| = \sum_{x \in V} \alpha_x$. -/
def alphaSum {V : Type*} [Fintype V] (α : V → ℝ) : ℝ :=
  ∑ x : V, α x

/-- Definitional expansion of `alphaSum`. -/
theorem alphaSum_def {V : Type*} [Fintype V] :
    alphaSum (V := V) = fun α ↦ ∑ x : V, α x := by rfl

/-- Evaluation formula for `alphaSum`. -/
theorem alphaSum_apply {V : Type*} [Fintype V] (α : V → ℝ) :
    alphaSum α = ∑ x : V, α x := by rfl

/-- Nonnegativity of `alphaSum α` when all site weights are nonnegative. -/
theorem alphaSum_nonneg {V : Type*} [Fintype V] {α : V → ℝ} (hα : ∀ x, 0 ≤ α x) :
    0 ≤ alphaSum α :=
  Finset.sum_nonneg fun x _ ↦ hα x

/-- Strict positivity of `alphaSum α` on a nonempty finite type with positive site weights. -/
theorem alphaSum_pos {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) :
    0 < alphaSum α :=
  Finset.sum_pos (fun x _ ↦ hα x) Finset.univ_nonempty

/-- Nonzeroness of `alphaSum α` on a nonempty finite type with positive site weights. -/
theorem alphaSum_ne_zero {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) :
    alphaSum α ≠ 0 :=
  (alphaSum_pos hα).ne'

end GraphAndWeights

/-! ### 2. Configuration space `Xi V k` and particle-moving maps -/

section ConfigSpace

/-- Particle configuration space $\Xi_k = \{\eta \in \mathbb{N}^V : \sum_{x \in V} \eta_x = k\}$.
-/
structure Xi (V : Type*) [Fintype V] (k : ℕ) where
  /-- Number of particles at each vertex. -/
  toFun : V → ℕ
  /-- Total number of particles equals `k`. -/
  sum_eq : ∑ x : V, toFun x = k

public instance instCoeFunXi {V : Type*} [Fintype V] {k : ℕ} :
    CoeFun (Xi V k) (fun _ ↦ V → ℕ) where
  coe := Xi.toFun

/-- Extensionality for `Xi V k`: two configurations agree iff their site counts match. -/
@[ext]
theorem Xi.ext {V : Type*} [Fintype V] {k : ℕ} {η ζ : Xi V k} (h : ∀ x, η x = ζ x) :
    η = ζ := by
  cases η; cases ζ; congr 1; exact funext h

/-- Evaluation of a `Xi.mk` configuration. -/
@[simp]
theorem Xi.mk_apply {V : Type*} [Fintype V] {k : ℕ} (f : V → ℕ) (hf : ∑ x : V, f x = k)
    (x : V) : (Xi.mk f hf) x = f x := by rfl

/-- Total particle count identity on coerced `Xi V k`. -/
theorem Xi.sum_coe_eq {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) : ∑ x : V, η x = k :=
  η.sum_eq

/-- Every site occupation number is bounded above by the total particle number `k`. -/
theorem Xi.le_total {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) (x : V) : η x ≤ k :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_eq η.sum_eq

/-- Every site occupation number is strictly less than `k + 1`. -/
theorem Xi.lt_succ {V : Type*} [Fintype V] {k : ℕ} (η : Xi V k) (x : V) : η x < k + 1 :=
  Nat.lt_succ_of_le (η.le_total x)

/-- If `Xi V k` is inhabited and `0 < k`, then `V` is nonempty. -/
theorem Xi.nonempty_of_pos {V : Type*} [Fintype V] {k : ℕ} (hk : 0 < k) (η : Xi V k) :
    Nonempty V := by
  by_contra h
  have : IsEmpty V := not_nonempty_iff.mp h
  have hs := η.sum_eq
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
  omega

/-- Any configuration with `0 < k` particles has at least one occupied site. -/
theorem Xi.exists_pos {V : Type*} [Fintype V] {k : ℕ} (hk : 0 < k) (η : Xi V k) :
    ∃ x : V, 1 ≤ η x := by
  by_contra! h
  have hzero : ∀ x : V, η x = 0 := fun x ↦ Nat.lt_one_iff.mp (h x)
  have hs : ∑ x : V, η x = 0 := Finset.sum_eq_zero fun x _ ↦ hzero x
  rw [η.sum_eq] at hs
  omega

public instance instDecidableEqXi {V : Type*} [Fintype V] {k : ℕ} : DecidableEq (Xi V k) :=
  fun η ζ ↦ decidable_of_iff (∀ x, η x = ζ x) Xi.ext_iff.symm

public instance instFintypeXi {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} :
    Fintype (Xi V k) :=
  Fintype.ofEquiv {f : V → Fin (k + 1) // ∑ x : V, (f x : ℕ) = k}
    { toFun := fun f ↦ ⟨fun x ↦ (f.1 x : ℕ), f.2⟩
      invFun := fun η ↦ ⟨fun x ↦ ⟨η x, η.lt_succ x⟩, η.sum_eq⟩
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun η ↦ by ext x; rfl }

public instance instMeasurableSpaceXi {V : Type*} [Fintype V] {k : ℕ} :
    MeasurableSpace (Xi V k) := ⊤

public instance instMeasurableSingletonClassXi {V : Type*} [Fintype V] {k : ℕ} :
    MeasurableSingletonClass (Xi V k) := ⟨fun _ ↦ trivial⟩

/-- Configuration placing all `k` particles at a single vertex `x`. -/
def singleSite {V : Type*} [Fintype V] [DecidableEq V] (x : V) (k : ℕ) : Xi V k where
  toFun y := if y = x then k else 0
  sum_eq := by simp

/-- Definitional expansion of `singleSite`. -/
theorem singleSite_def {V : Type*} [Fintype V] [DecidableEq V] (x : V) (k : ℕ) :
    singleSite x k = ⟨fun y ↦ if y = x then k else 0, by simp⟩ := by rfl

/-- Evaluation of `singleSite x k` at site `y`. -/
@[simp, grind =]
theorem singleSite_apply {V : Type*} [Fintype V] [DecidableEq V] (x y : V) (k : ℕ) :
    singleSite x k y = if y = x then k else 0 := by rfl

/-- Evaluation of `singleSite x k` at its occupied site `x`. -/
theorem singleSite_self {V : Type*} [Fintype V] [DecidableEq V] (x : V) (k : ℕ) :
    singleSite x k x = k := by simp

/-- Evaluation of `singleSite x k` away from `x`. -/
theorem singleSite_of_ne {V : Type*} [Fintype V] [DecidableEq V] {x y : V} (h : y ≠ x)
    (k : ℕ) : singleSite x k y = 0 := by simp [h]

/-- Injectivity of `singleSite · k` when `0 < k`. -/
theorem singleSite_inj {V : Type*} [Fintype V] [DecidableEq V] {x y : V} {k : ℕ} (hk : 0 < k) :
    singleSite x k = singleSite y k ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hx := congrArg (fun η : Xi V k ↦ η x) h
  simp only [singleSite_apply, ↓reduceIte] at hx
  by_contra hxy
  simp only [hxy, ↓reduceIte] at hx
  omega

public instance instNonemptyXi {V : Type*} [Fintype V] [Nonempty V] {k : ℕ} :
    Nonempty (Xi V k) := by
  classical exact ⟨singleSite (Classical.arbitrary V) k⟩

public instance instUniqueXiZero {V : Type*} [Fintype V] : Unique (Xi V 0) where
  default := ⟨fun _ ↦ 0, by simp⟩
  uniq η := by
    ext x
    exact Nat.le_zero.mp (η.le_total x)

/-- Total site weight of `α + ξ` equals `|α| + k` for any configuration `ξ ∈ Ξ_k`. -/
theorem alphaSum_add_nat {V : Type*} [Fintype V] {k : ℕ} (α : V → ℝ) (ξ : Xi V k) :
    alphaSum (fun x ↦ α x + (ξ x : ℝ)) = alphaSum α + k := by
  simp only [alphaSum_apply, Finset.sum_add_distrib, ← Nat.cast_sum, ξ.sum_coe_eq]

/-- Add one particle at vertex `x` to configuration `η ∈ Ξ_k`, yielding `η + δ_x ∈ Ξ_{k+1}`. -/
def addSite {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x : V) :
    Xi V (k + 1) where
  toFun y := if y = x then η x + 1 else η y
  sum_eq := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hrest : ∑ y ∈ Finset.univ.erase x, (if y = x then η x + 1 else η y) =
        ∑ y ∈ Finset.univ.erase x, η y :=
      Finset.sum_congr rfl fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hy)
    rw [hrest, add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x), η.sum_eq]

/-- Definitional expansion of `addSite`. -/
theorem addSite_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x : V) :
    (addSite η x).toFun = fun y ↦ if y = x then η x + 1 else η y := by rfl

/-- Evaluation of `addSite η x` at site `y`. -/
@[simp, grind =]
theorem addSite_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x y : V) :
    addSite η x y = if y = x then η x + 1 else η y := by rfl

/-- Evaluation of `addSite η x` at the incremented site `x`. -/
theorem addSite_self {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x : V) :
    addSite η x x = η x + 1 := by simp

/-- Evaluation of `addSite η x` away from `x`. -/
theorem addSite_of_ne {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) {x y : V}
    (hy : y ≠ x) : addSite η x y = η y := by simp [hy]

/-- Adding a particle at a fixed site `x` is injective on `Xi V k`. -/
theorem addSite_injective {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (x : V) :
    Function.Injective (fun η : Xi V k ↦ addSite η x) := by
  intro η ζ h
  ext y
  have hy := congrArg (fun ξ : Xi V (k + 1) ↦ ξ y) h
  by_cases hyx : y = x
  · subst hyx; simp only [addSite_apply, ↓reduceIte] at hy; omega
  · simpa [hyx] using hy

/-- Adding particles at two sites commutes. -/
theorem addSite_comm {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x y : V) :
    addSite (addSite η x) y = addSite (addSite η y) x := by
  ext z
  by_cases hzx : z = x <;> by_cases hzy : z = y
  · subst hzx; subst hzy; simp
  · subst hzx; simp [hzy]
  · subst hzy; simp [hzx]
  · simp [hzx, hzy]

/-- Remove one particle at vertex `x` from `η ∈ Ξ_{k+1}` when `1 ≤ η x`, yielding `η - δ_x`. -/
def subSite {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V (k + 1)) {x : V}
    (hx : 1 ≤ η x) : Xi V k where
  toFun y := if y = x then η x - 1 else η y
  sum_eq := by
    have hrest : ∑ y ∈ Finset.univ.erase x, (if y = x then η x - 1 else η y) =
        ∑ y ∈ Finset.univ.erase x, η y :=
      Finset.sum_congr rfl fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hy)
    have hsum : (∑ y : V, if y = x then η x - 1 else η y) + 1 = ∑ y : V, η y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hrest, add_right_comm,
        Nat.sub_add_cancel hx, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hs := η.sum_eq
    omega

/-- Definitional expansion of `subSite`. -/
theorem subSite_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V (k + 1)) {x : V}
    (hx : 1 ≤ η x) :
    (subSite η hx).toFun = fun y ↦ if y = x then η x - 1 else η y := by rfl

/-- Evaluation of `subSite η hx` at site `y`. -/
@[simp, grind =]
theorem subSite_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V (k + 1)) {x : V}
    (hx : 1 ≤ η x) (y : V) : subSite η hx y = if y = x then η x - 1 else η y := by rfl

/-- Evaluation of `subSite η hx` at the decremented site `x`. -/
theorem subSite_self {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V (k + 1)) {x : V}
    (hx : 1 ≤ η x) : subSite η hx x = η x - 1 := by simp

/-- Evaluation of `subSite η hx` away from `x`. -/
theorem subSite_of_ne {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V (k + 1)) {x y : V}
    (hx : 1 ≤ η x) (hy : y ≠ x) : subSite η hx y = η y := by simp [hy]

/-- Adding a particle back at `x` after `subSite η hx` recovers `η`. -/
@[simp]
theorem addSite_subSite {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V (k + 1))
    {x : V} (hx : 1 ≤ η x) : addSite (subSite η hx) x = η := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp only [addSite_apply, ↓reduceIte, subSite_apply]; omega
  · simp [hyx]

/-- Removing a particle at `x` after `addSite η x` recovers `η`. -/
@[simp]
theorem subSite_addSite {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x : V)
    (hx : 1 ≤ addSite η x x := by simp) : subSite (addSite η x) hx = η := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp only [subSite_apply, ↓reduceIte, addSite_apply]; omega
  · simp [hyx]

/-- Reindex a sum over configurations in `Ξ_{k+1}` with `1 ≤ η x` as a sum over `ξ ∈ Ξ_k` via
`ξ ↦ addSite ξ x`. -/
theorem sum_filter_one_le_eq_sum_addSite {V : Type*} [Fintype V] [DecidableEq V]
    {M : Type*} [AddCommMonoid M] (k : ℕ) (x : V) (F : Xi V (k + 1) → M) :
    ∑ η ∈ Finset.univ.filter (fun η : Xi V (k + 1) ↦ 1 ≤ η x), F η =
      ∑ ξ : Xi V k, F (addSite ξ x) := by
  symm
  refine Finset.sum_bij (fun ξ _ ↦ addSite ξ x) ?_ ?_ ?_ ?_
  · intro ξ _; simp
  · intro ξ₁ _ ξ₂ _ h; exact addSite_injective x h
  · intro η hη
    have hx : 1 ≤ η x := (Finset.mem_filter.mp hη).2
    exact ⟨subSite η hx, Finset.mem_univ _, addSite_subSite η hx⟩
  · intro _ _; rfl

/-- Reindex a real sum weighted by `η x` over `Ξ_{k+1}` as a sum over `ξ ∈ Ξ_k` weighted by
`ξ x + 1`. -/
theorem sum_mul_nat_eq_sum_addSite {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (x : V)
    (F : Xi V (k + 1) → ℝ) :
    ∑ η : Xi V (k + 1), F η * (η x : ℝ) = ∑ ξ : Xi V k, F (addSite ξ x) * ((ξ x : ℝ) + 1) := by
  have hsplit : ∑ η : Xi V (k + 1), F η * (η x : ℝ) =
      ∑ η ∈ Finset.univ.filter (fun η : Xi V (k + 1) ↦ 1 ≤ η x), F η * (η x : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    by_cases hx : 1 ≤ η x
    · simp [hx]
    · have h0 : η x = 0 := by omega
      simp [h0]
  rw [hsplit, sum_filter_one_le_eq_sum_addSite]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [addSite_apply, ↓reduceIte, Nat.cast_add, Nat.cast_one]

/-- Move one particle from site `x` to site `y` in configuration `η ∈ Ξ_k`. Totalized as the
identity `η` when `x = y` or `η x = 0`. -/
def moveParticle {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x y : V) :
    Xi V k where
  toFun z :=
    if 1 ≤ η x ∧ x ≠ y then
      if z = x then η x - 1 else if z = y then η y + 1 else η z
    else η z
  sum_eq := by
    split_ifs with h
    · rcases h with ⟨hx, hxy⟩
      have hy_mem : y ∈ Finset.univ.erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
      have heq :
          (∑ z : V, if z = x then η x - 1 else if z = y then η y + 1 else η z) =
            (η x - 1) + ((η y + 1) +
              ∑ z ∈ (Finset.univ.erase x).erase y, η z) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), ← Finset.add_sum_erase _ _ hy_mem,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Ne.symm hxy)),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
        congr 2
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        simp [hzx, hzy]
      have heta : ∑ z : V, η z = η x + (η y + ∑ z ∈ (Finset.univ.erase x).erase y, η z) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ _ hy_mem]
      have hk := η.sum_eq
      rw [heta] at hk
      rw [heq]
      omega
    · exact η.sum_eq

/-- Definitional expansion of `moveParticle`. -/
theorem moveParticle_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k)
    (x y : V) :
    (moveParticle η x y).toFun = fun z ↦
      if 1 ≤ η x ∧ x ≠ y then
        (if z = x then η x - 1 else if z = y then η y + 1 else η z)
      else η z := by rfl

/-- Pointwise evaluation formula for `moveParticle`. -/
theorem moveParticle_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k)
    (x y z : V) :
    moveParticle η x y z =
      if 1 ≤ η x ∧ x ≠ y then
        (if z = x then η x - 1 else if z = y then η y + 1 else η z)
      else η z := by rfl

/-- Moving a particle from a site to itself leaves the configuration unchanged. -/
@[simp]
theorem moveParticle_self {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k) (x : V) :
    moveParticle η x x = η := by
  ext z; simp [moveParticle_apply]

/-- Moving a particle out of an empty site leaves the configuration unchanged. -/
theorem moveParticle_eq_of_zero {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x : V} (hx : η x = 0) (y : V) : moveParticle η x y = η := by
  ext z; simp [moveParticle_apply, hx]

/-- When `¬ (1 ≤ η x ∧ x ≠ y)`, `moveParticle η x y` reduces to `η`. -/
theorem moveParticle_of_not {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (η : Xi V k)
    {x y : V} (h : ¬ (1 ≤ η x ∧ x ≠ y)) : moveParticle η x y = η := by
  ext z; simp [moveParticle_apply, h]

/-- Evaluation of `moveParticle` when `1 ≤ η x` and `x ≠ y`. -/
theorem moveParticle_apply_of_pos {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x y : V} (hx : 1 ≤ η x) (hxy : x ≠ y) (z : V) :
    moveParticle η x y z = if z = x then η x - 1 else if z = y then η y + 1 else η z := by
  simp [moveParticle_apply, hx, hxy]

/-- Occupation number at the source site after a valid particle move. -/
@[simp]
theorem moveParticle_apply_left {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x y : V} (hx : 1 ≤ η x) (hxy : x ≠ y) : moveParticle η x y x = η x - 1 := by
  simp [moveParticle_apply, hx, hxy]

/-- Occupation number at the target site after a valid particle move. -/
@[simp]
theorem moveParticle_apply_right {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x y : V} (hx : 1 ≤ η x) (hxy : x ≠ y) : moveParticle η x y y = η y + 1 := by
  simp [moveParticle_apply, hx, hxy, Ne.symm hxy]

/-- Occupation number at any uninvolved site is unchanged by `moveParticle`. -/
theorem moveParticle_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y) : moveParticle η x y z = η z := by
  simp only [moveParticle_apply]; split_ifs <;> simp_all

/-- A valid particle move between distinct sites produces a strictly different configuration. -/
theorem moveParticle_ne_self {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x y : V} (hx : 1 ≤ η x) (hxy : x ≠ y) : moveParticle η x y ≠ η := by
  intro h
  have hy := congrArg (fun ξ : Xi V k ↦ ξ y) h
  rw [moveParticle_apply_right hx hxy] at hy
  omega

/-- Reversing a valid particle move from `x` to `y` recovers `η`. -/
theorem moveParticle_symm {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x y : V} (hx : 1 ≤ η x) (hxy : x ≠ y) : moveParticle (moveParticle η x y) y x = η := by
  have hy : 1 ≤ moveParticle η x y y := by rw [moveParticle_apply_right hx hxy]; omega
  ext z
  by_cases hzx : z = x
  · subst hzx
    rw [moveParticle_apply_right hy (Ne.symm hxy), moveParticle_apply_left hx hxy]
    omega
  · by_cases hzy : z = y
    · subst hzy
      rw [moveParticle_apply_left hy (Ne.symm hxy), moveParticle_apply_right hx hxy]
      omega
    · rw [moveParticle_apply_of_ne hzy hzx, moveParticle_apply_of_ne hzx hzy]

/-- Symmetric relation characterization for `moveParticle`. -/
theorem moveParticle_eq_iff_symm {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {η ζ : Xi V k} {x y : V} (hx : 1 ≤ η x) (hxy : x ≠ y) :
    ζ = moveParticle η x y ↔ 1 ≤ ζ y ∧ η = moveParticle ζ y x := by
  constructor
  · rintro rfl
    exact ⟨by rw [moveParticle_apply_right hx hxy]; omega, (moveParticle_symm hx hxy).symm⟩
  · rintro ⟨hy, rfl⟩
    exact (moveParticle_symm hy (Ne.symm hxy)).symm

/-- If `moveParticle η x y ≠ η`, then `1 ≤ η x` and `x ≠ y`. -/
theorem moveParticle_pos_ne_of_ne {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {η : Xi V k}
    {x y : V} (h : moveParticle η x y ≠ η) : 1 ≤ η x ∧ x ≠ y := by
  by_contra hnot
  exact h (moveParticle_of_not η hnot)

/-- Uniqueness of the moving pair `(x, y)` whenever `moveParticle η x₁ y₁ ≠ η`. -/
theorem moveParticle_eq_moveParticle_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {η : Xi V k} {x₁ y₁ x₂ y₂ : V} (h₁ : moveParticle η x₁ y₁ ≠ η) :
    moveParticle η x₁ y₁ = moveParticle η x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨hx₁, hxy₁⟩ := moveParticle_pos_ne_of_ne h₁
  have h₂ : moveParticle η x₂ y₂ ≠ η := heq ▸ h₁
  obtain ⟨hx₂, hxy₂⟩ := moveParticle_pos_ne_of_ne h₂
  have hx : x₁ = x₂ := by
    by_contra hne
    have hval := congrArg (fun ξ : Xi V k ↦ ξ x₁) heq
    rw [moveParticle_apply_left hx₁ hxy₁] at hval
    by_cases h1y : x₁ = y₂
    · subst h1y
      rw [moveParticle_apply_right hx₂ hxy₂] at hval
      omega
    · rw [moveParticle_apply_of_ne hne h1y] at hval
      omega
  have hy : y₁ = y₂ := by
    by_contra hne
    have hval := congrArg (fun ξ : Xi V k ↦ ξ y₁) heq
    rw [moveParticle_apply_right hx₁ hxy₁] at hval
    by_cases h1x : y₁ = x₂
    · subst h1x
      rw [moveParticle_apply_left hx₂ hxy₂] at hval
      omega
    · rw [moveParticle_apply_of_ne h1x hne] at hval
      omega
  exact ⟨hx, hy⟩

/-- Chaining a valid move `x → y` with a move `y → w` yields the direct move `x → w`. -/
theorem moveParticle_moveParticle_eq {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {η : Xi V k} {x y : V} (hx : 1 ≤ η x) (hxy : x ≠ y) (w : V) :
    moveParticle (moveParticle η x y) y w = moveParticle η x w := by
  by_cases hyw : y = w
  · subst hyw; simp
  · by_cases hxw : x = w
    · subst hxw; simp [moveParticle_symm hx hxy]
    · have hy : 1 ≤ moveParticle η x y y := by rw [moveParticle_apply_right hx hxy]; omega
      ext z
      by_cases hzx : z = x
      · subst hzx
        rw [moveParticle_apply_of_ne hxy hxw, moveParticle_apply_left hx hxy,
          moveParticle_apply_left hx hxw]
      · by_cases hzy : z = y
        · subst hzy
          rw [moveParticle_apply_left hy hyw, moveParticle_apply_right hx hxy,
            moveParticle_apply_of_ne (Ne.symm hxy) hyw]
          omega
        · by_cases hzw : z = w
          · subst hzw
            rw [moveParticle_apply_right hy hyw, moveParticle_apply_of_ne hzx hzy,
              moveParticle_apply_right hx hxw]
          · rw [moveParticle_apply_of_ne hzy hzw, moveParticle_apply_of_ne hzx hzy,
              moveParticle_apply_of_ne hzx hzw]

/-- Adding a particle at `y` after `subSite η hx` equals `moveParticle η x y` for every `y`. -/
theorem addSite_subSite_eq_moveParticle {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (η : Xi V (k + 1)) {x : V} (hx : 1 ≤ η x) (y : V) :
    addSite (subSite η hx) y = moveParticle η x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · ext z
    by_cases hzy : z = y
    · subst hzy
      rw [addSite_self, subSite_of_ne η hx (Ne.symm hxy), moveParticle_apply_right hx hxy]
    · by_cases hzx : z = x
      · subst hzx
        rw [addSite_of_ne _ hxy, subSite_self, moveParticle_apply_left hx hxy]
      · rw [addSite_of_ne _ hzy, subSite_of_ne η hx hzx, moveParticle_apply_of_ne hzx hzy]

private theorem exists_unique_of_xi_one {V : Type*} [Fintype V] (η : Xi V 1) :
    ∃! x : V, η x = 1 := by
  obtain ⟨x, hx⟩ := η.exists_pos (k := 1) Nat.zero_lt_one
  have hx1 : η x = 1 := Nat.le_antisymm (η.le_total x) hx
  refine ⟨x, hx1, fun y hy ↦ ?_⟩
  by_contra hyx
  classical
  have hsum : η y + η x ≤ ∑ z : V, η z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have hx_mem : x ∈ Finset.univ.erase y :=
      Finset.mem_erase.mpr ⟨Ne.symm hyx, Finset.mem_univ x⟩
    have := Finset.single_le_sum (f := fun z ↦ η z) (fun _ _ ↦ Nat.zero_le _) hx_mem
    omega
  rw [η.sum_eq, hy, hx1] at hsum
  omega

/-- Canonical equivalence `Xi V 1 ≃ V` sending a single-particle configuration to its occupied
site, with inverse `x ↦ singleSite x 1`. -/
def equivXiOne {V : Type*} [Fintype V] [DecidableEq V] : Xi V 1 ≃ V where
  toFun η := Classical.choose (exists_unique_of_xi_one η).exists
  invFun x := singleSite x 1
  left_inv η := by
    dsimp only
    set x := Classical.choose (exists_unique_of_xi_one η).exists
    have hx : η x = 1 := Classical.choose_spec (exists_unique_of_xi_one η).exists
    ext y
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · have hy0 : η y = 0 := by
        have hle := η.le_total y
        by_contra hne
        have hy1 : η y = 1 := by omega
        exact hyx ((exists_unique_of_xi_one η).unique hy1 hx)
      simp [hyx, hy0]
  right_inv x := by
    dsimp only
    have hspec := Classical.choose_spec (exists_unique_of_xi_one (singleSite x 1)).exists
    by_contra hne
    simp only [singleSite_apply] at hspec
    split_ifs at hspec with heq
    exact hne heq

/-- Evaluation of `equivXiOne.symm` returns `singleSite`. -/
@[simp]
theorem equivXiOne_symm_apply {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    (equivXiOne (V := V)).symm x = singleSite x 1 := by rfl

/-- `equivXiOne` sends `singleSite x 1` to `x`. -/
@[simp]
theorem equivXiOne_singleSite {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    equivXiOne (singleSite x 1) = x :=
  (equivXiOne (V := V)).right_inv x

/-- `singleSite (equivXiOne η) 1` recovers `η`. -/
theorem singleSite_equivXiOne {V : Type*} [Fintype V] [DecidableEq V] (η : Xi V 1) :
    singleSite (equivXiOne η) 1 = η :=
  (equivXiOne (V := V)).left_inv η

/-- Every `1`-particle configuration equals `1` at `equivXiOne η`. -/
theorem xiOne_apply_equivXiOne {V : Type*} [Fintype V] [DecidableEq V] (η : Xi V 1) :
    η (equivXiOne η) = 1 := by
  have h : singleSite (equivXiOne η) 1 (equivXiOne η) = η (equivXiOne η) :=
    congrArg (fun ξ : Xi V 1 ↦ ξ (equivXiOne η)) (singleSite_equivXiOne η)
  simpa [singleSite_self] using h.symm

/-- Every `1`-particle configuration vanishes away from `equivXiOne η`. -/
theorem xiOne_apply_ne_equivXiOne {V : Type*} [Fintype V] [DecidableEq V] {η : Xi V 1}
    {y : V} (hy : y ≠ equivXiOne η) : η y = 0 := by
  have h : singleSite (equivXiOne η) 1 y = η y :=
    congrArg (fun ξ : Xi V 1 ↦ ξ y) (singleSite_equivXiOne η)
  rw [singleSite_of_ne hy] at h
  exact h.symm

/-- Moving the unique particle of `singleSite x 1` from `x` to `y` yields `singleSite y 1`. -/
theorem moveParticle_singleSite_one {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    moveParticle (singleSite x 1) x y = singleSite y 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hx : 1 ≤ singleSite x 1 x := by simp
    ext z
    by_cases hzx : z = x
    · subst hzx; rw [moveParticle_apply_left hx hxy]; simp [hxy]
    · by_cases hzy : z = y
      · subst hzy; rw [moveParticle_apply_right hx hxy]; simp [Ne.symm hxy]
      · rw [moveParticle_apply_of_ne hzx hzy]; simp [hzx, hzy]

end ConfigSpace

/-! ### 3. Random walk `RW(G, α)` and `SIP_k(G, α)` rates and generators -/

section RatesAndGenerators

/-- Helper extracting singleton mass from `IsProbDist.toPMF.toMeasure`. -/
private theorem toPMF_toMeasure_real_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → ℝ} (hp : ProbabilityTheory.IsProbDist p) (x : S) :
    hp.toPMF.toMeasure.real {x} = p x := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]

/-- Jump rates `c x y * α y` of the weighted random walk `RW(G, α)`. -/
def rwRate {V : Type*} (c : V → V → ℝ) (α : V → ℝ) (x y : V) : ℝ :=
  c x y * α y

/-- Definitional expansion of `rwRate`. -/
theorem rwRate_def {V : Type*} (c : V → V → ℝ) (α : V → ℝ) :
    rwRate c α = fun x y ↦ c x y * α y := by rfl

/-- Evaluation formula for `rwRate`. -/
@[simp, grind =]
theorem rwRate_apply {V : Type*} (c : V → V → ℝ) (α : V → ℝ) (x y : V) :
    rwRate c α x y = c x y * α y := by rfl

/-- Off-diagonal nonnegativity of `rwRate c α` when edge and site weights are nonnegative. -/
theorem hasNonnegOffDiag_rwRate {V : Type*} {c : V → V → ℝ} {α : V → ℝ}
    (hc : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 ≤ α x) :
    ProbabilityTheory.HasNonnegOffDiag (rwRate c α) :=
  fun x y _ ↦ mul_nonneg (hc x y) (hα y)

/-- Detailed balance of `rwRate c α` with respect to `α` for symmetric weights `c`. -/
theorem rwRate_detailed_balance {V : Type*} {c : V → V → ℝ} {α : V → ℝ}
    (hc : ∀ x y, c x y = c y x) (x y : V) :
    α x * rwRate c α x y = α y * rwRate c α y x := by
  simp only [rwRate_apply, hc x y]
  ring

/-- The unweighted support graph embeds into the support graph of `rwRate c α`. -/
theorem supportGraph_le_supportGraph_rwRate {V : Type*} {c : V → V → ℝ} {α : V → ℝ}
    (hα : ∀ x, 0 < α x) : supportGraph c ≤ supportGraph (rwRate c α) := fun _ _ h ↦
  ⟨h.1, mul_pos h.2.1 (hα _), mul_pos h.2.2 (hα _)⟩

/-- Connectivity of `supportGraph (rwRate c α)` under connectivity of `supportGraph c` and
positivity of `α`. -/
theorem supportGraph_rwRate_connected {V : Type*} {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hα : ∀ x, 0 < α x) :
    (supportGraph (rwRate c α)).Connected :=
  hG.mono (supportGraph_le_supportGraph_rwRate hα)

/-- Infinitesimal generator $A_\alpha f(x) = \sum_{y \in V} c_{x y} \alpha_y (f(y) - f(x))$ of
the weighted random walk `RW(G, α)`. -/
def rwGen {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ProbabilityTheory.jumpGenerator (rwRate c α) f x

/-- Definitional expansion of `rwGen`. -/
theorem rwGen_def {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) (f : V → ℝ) :
    rwGen c α f = fun x ↦ ProbabilityTheory.jumpGenerator (rwRate c α) f x := by rfl

/-- Identification of `rwGen c α` with `ProbabilityTheory.jumpGenerator (rwRate c α)`. -/
theorem rwGen_eq_jumpGenerator {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    rwGen c α = ProbabilityTheory.jumpGenerator (rwRate c α) := by rfl

/-- Pointwise evaluation formula for `rwGen`. -/
@[simp, grind =]
theorem rwGen_apply {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) (f : V → ℝ) (x : V) :
    rwGen c α f x = ∑ y : V, c x y * α y * (f y - f x) := by
  simp [rwGen, rwRate_apply]

/-- Normalized stationary probability distribution $\alpha_x / |\alpha|$ of `RW(G, α)`. -/
def rwProb {V : Type*} [Fintype V] (α : V → ℝ) (x : V) : ℝ :=
  α x / alphaSum α

/-- Definitional expansion of `rwProb`. -/
theorem rwProb_def {V : Type*} [Fintype V] (α : V → ℝ) :
    rwProb α = fun x ↦ α x / alphaSum α := by rfl

/-- Pointwise evaluation formula for `rwProb`. -/
theorem rwProb_apply {V : Type*} [Fintype V] (α : V → ℝ) (x : V) :
    rwProb α x = α x / ∑ y : V, α y := by rfl

/-- Strict positivity of `rwProb α` when site weights are positive. -/
theorem rwProb_pos {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x)
    (x : V) : 0 < rwProb α x :=
  div_pos (hα x) (alphaSum_pos hα)

/-- `rwProb α` is a finite probability distribution when `V` is nonempty and `α > 0`. -/
theorem isProbDist_rwProb {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) :
    ProbabilityTheory.IsProbDist (rwProb α) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun x ↦ (rwProb_pos hα x).le, ?_⟩
  simp only [rwProb_apply, ← Finset.sum_div]
  exact div_self (alphaSum_ne_zero hα)

/-- Detailed balance of `rwRate c α` with respect to `rwProb α`. -/
theorem rwProb_detailed_balance {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hc : ∀ x y, c x y = c y x) (x y : V) :
    rwProb α x * rwRate c α x y = rwProb α y * rwRate c α y x := by
  simp only [rwProb_def, div_mul_eq_mul_div, rwRate_detailed_balance hc x y]

/-- Reversibility of `rwRate c α` with respect to the measure of `rwProb α`. -/
theorem isJumpReversible_rwRate {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {c : V → V → ℝ} {α : V → ℝ} (hc : ∀ x y, c x y = c y x)
    (hα : ∀ x, 0 < α x) :
    ProbabilityTheory.IsJumpReversible (isProbDist_rwProb hα).toPMF.toMeasure (rwRate c α) := by
  intro x y _
  simp only [toPMF_toMeasure_real_singleton]
  exact rwProb_detailed_balance hc x y

/-- Jump rates of the $k$-particle symmetric inclusion process $\mathrm{SIP}_k(G, \alpha)$ on
`Xi V k`, vanishing on the diagonal `η = ζ`. -/
def sipRate {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ)
    (η ζ : Xi V k) : ℝ :=
  if η = ζ then 0 else
    ∑ x : V, ∑ y : V,
      if x ≠ y ∧ 1 ≤ η x ∧ ζ = moveParticle η x y then (η x : ℝ) * c x y * (α y + η y) else 0

/-- Definitional expansion of `sipRate`. -/
theorem sipRate_def {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) :
    sipRate c α k = fun η ζ ↦
      if η = ζ then 0 else
        ∑ x : V, ∑ y : V,
          if x ≠ y ∧ 1 ≤ η x ∧ ζ = moveParticle η x y then
            (η x : ℝ) * c x y * (α y + η y)
          else 0 := by rfl

/-- Diagonal entries of `sipRate` vanish. -/
@[simp]
theorem sipRate_self {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (η : Xi V k) : sipRate c α k η η = 0 := by
  simp [sipRate]

/-- Unconditional double-sum formula for `sipRate c α k η ζ`. -/
theorem sipRate_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (η ζ : Xi V k) :
    sipRate c α k η ζ =
      ∑ x : V, ∑ y : V,
        if x ≠ y ∧ 1 ≤ η x ∧ ζ = moveParticle η x y then
          (η x : ℝ) * c x y * (α y + η y)
        else 0 := by
  by_cases heq : η = ζ
  · subst heq
    rw [sipRate_self]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with h
    · exfalso; exact (moveParticle_ne_self h.2.1 h.1) h.2.2.symm
    · rfl
  · simp [sipRate, heq]

/-- Evaluation of `sipRate` on a valid particle move `η ↦ moveParticle η x y` (`x ≠ y`,
`1 ≤ η x`). -/
theorem sipRate_apply_moveParticle {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) {k : ℕ} {η : Xi V k} {x y : V} (hxy : x ≠ y) (hx : 1 ≤ η x) :
    sipRate c α k η (moveParticle η x y) = (η x : ℝ) * c x y * (α y + η y) := by
  have hne : moveParticle η x y ≠ η := moveParticle_ne_self hx hxy
  rw [sipRate_eq_sum]
  have hterm (x' y' : V) :
      (if x' ≠ y' ∧ 1 ≤ η x' ∧ moveParticle η x y = moveParticle η x' y' then
        (η x' : ℝ) * c x' y' * (α y' + η y') else 0) =
      if x' = x ∧ y' = y then (η x : ℝ) * c x y * (α y + η y) else 0 := by
    by_cases hxy' : x' = x ∧ y' = y
    · rcases hxy' with ⟨rfl, rfl⟩
      simp [hxy, hx]
    · have hcond : ¬ (x' ≠ y' ∧ 1 ≤ η x' ∧ moveParticle η x y = moveParticle η x' y') := by
        rintro ⟨_, _, heq⟩
        exact hxy' (((moveParticle_eq_moveParticle_iff hne).mp heq).imp Eq.symm Eq.symm)
      simp [hcond, hxy']
  simp_rw [hterm]
  rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ x)).elim)]
  · rw [Finset.sum_eq_single y _ (fun h ↦ (h (Finset.mem_univ y)).elim)]
    · simp
    · intro y' _ hy'; simp [hy']
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun y' _ ↦ by simp [hx']

/-- Vanishing of `sipRate c α k η ζ` when `ζ` is not reachable from `η` in one move. -/
theorem sipRate_eq_zero_of_not_move {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) {k : ℕ} {η ζ : Xi V k}
    (h : ∀ x y : V, x ≠ y → 1 ≤ η x → ζ ≠ moveParticle η x y) :
    sipRate c α k η ζ = 0 := by
  rw [sipRate_eq_sum]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  split_ifs with hc
  · exact (h x y hc.1 hc.2.1 hc.2.2).elim
  · rfl

/-- Off-diagonal nonnegativity of `sipRate` under nonnegative edge and site weights. -/
theorem hasNonnegOffDiag_sipRate_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 ≤ α x) :
    ProbabilityTheory.HasNonnegOffDiag (sipRate c α k) := by
  intro η ζ _
  rw [sipRate_eq_sum]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc x y))
      (add_nonneg (hα y) (Nat.cast_nonneg _))
  · exact le_rfl

/-- Off-diagonal nonnegativity of `sipRate` under nonnegative edge weights and positive site
weights. -/
theorem hasNonnegOffDiag_sipRate {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}
    {α : V → ℝ} (k : ℕ) (hc : ∀ x y, 0 ≤ c x y) (hα : ∀ x, 0 < α x) :
    ProbabilityTheory.HasNonnegOffDiag (sipRate c α k) :=
  hasNonnegOffDiag_sipRate_of_nonneg k hc fun x ↦ (hα x).le

/-- Infinitesimal generator $L_k$ of the symmetric inclusion process $\mathrm{SIP}_k(G, \alpha)$.
-/
def sipGen {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ) (k : ℕ)
    (f : Xi V k → ℝ) (η : Xi V k) : ℝ :=
  ProbabilityTheory.jumpGenerator (sipRate c α k) f η

/-- Definitional expansion of `sipGen`. -/
theorem sipGen_def {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (f : Xi V k → ℝ) :
    sipGen c α k f = fun η ↦ ProbabilityTheory.jumpGenerator (sipRate c α k) f η := by rfl

/-- Identification of `sipGen c α k` with `ProbabilityTheory.jumpGenerator (sipRate c α k)`. -/
theorem sipGen_eq_jumpGenerator {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) (k : ℕ) :
    sipGen c α k = ProbabilityTheory.jumpGenerator (sipRate c α k) := by rfl

/-- Exact generator formula for `SIP_k(G, α)`:
$L_k f(\eta) = \sum_{x \in V} \eta_x \sum_{y \in V}
c_{x y} (\alpha_y + \eta_y) (f(\eta^{x \to y}) - f(\eta))$. -/
theorem sipGen_apply {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (k : ℕ) (f : Xi V k → ℝ) (η : Xi V k) :
    sipGen c α k f η =
      ∑ x : V, (η x : ℝ) * ∑ y : V, c x y * (α y + η y) * (f (moveParticle η x y) - f η) := by
  simp only [sipGen, ProbabilityTheory.jumpGenerator_apply, sipRate_eq_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hcond : x ≠ y ∧ 1 ≤ η x
  · rcases hcond with ⟨hxy, hx⟩
    have hterm (ζ : Xi V k) :
        (if x ≠ y ∧ 1 ≤ η x ∧ ζ = moveParticle η x y then
          (η x : ℝ) * c x y * (α y + η y) else 0) * (f ζ - f η) =
        if ζ = moveParticle η x y then
          (η x : ℝ) * (c x y * (α y + η y) * (f ζ - f η)) else 0 := by
      by_cases hζ : ζ = moveParticle η x y
      · simp [hζ, hxy, hx]; ring
      · simp [hζ]
    simp_rw [hterm]
    simp
  · have hzero : ∑ ζ : Xi V k, (if x ≠ y ∧ 1 ≤ η x ∧ ζ = moveParticle η x y then
        (η x : ℝ) * c x y * (α y + η y) else 0) * (f ζ - f η) = 0 := by
      refine Finset.sum_eq_zero fun ζ _ ↦ ?_
      split_ifs with h
      · exact (hcond ⟨h.1, h.2.1⟩).elim
      · ring
    rw [hzero]
    symm
    by_cases hxy : x = y
    · subst hxy; simp
    · have hx0 : η x = 0 := by
        by_contra hne
        exact hcond ⟨hxy, Nat.pos_of_ne_zero hne⟩
      simp [hx0]

/-- The `0`-particle inclusion process generator vanishes identically. -/
@[simp]
theorem sipGen_zero {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (f : Xi V 0 → ℝ) (η : Xi V 0) : sipGen c α 0 f η = 0 := by
  rw [sipGen_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hx : η x = 0 := Nat.le_zero.mp (η.le_total x)
  simp [hx]

/-- For `k = 1` and distinct vertices `x ≠ y`, `sipRate` agrees with `rwRate`. -/
theorem sipRate_one_eq_rwRate {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ)
    (α : V → ℝ) {x y : V} (hxy : x ≠ y) :
    sipRate c α 1 (singleSite x 1) (singleSite y 1) = rwRate c α x y := by
  have hx : 1 ≤ singleSite x 1 x := by simp
  rw [← moveParticle_singleSite_one x y, sipRate_apply_moveParticle c α hxy hx]
  simp [Ne.symm hxy]

/-- For `k = 1`, `sipGen` at `singleSite x 1` agrees with `rwGen` on `y ↦ f (singleSite y 1)`. -/
theorem sipGen_one_eq_rwGen {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (α : V → ℝ)
    (f : Xi V 1 → ℝ) (x : V) :
    sipGen c α 1 f (singleSite x 1) = rwGen c α (fun y ↦ f (singleSite y 1)) x := by
  rw [sipGen_apply, rwGen_apply]
  rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ x)).elim)]
  · simp only [singleSite_self, Nat.cast_one, one_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Ne.symm hxy, moveParticle_singleSite_one]
  · intro u _ hux
    simp [hux]

end RatesAndGenerators

/-! ### 4. Invariant measure `μ_{α,k}`, detailed balance, and irreducibility -/

section InvariantMeasure

/-- Gamma rising-factorial ratio:
$\Gamma(\beta + \ell) / \Gamma(\beta) = \prod_{i=0}^{\ell-1} (\beta + i)$ for $\beta > 0$. -/
theorem gamma_add_nat_div_gamma {β : ℝ} (hβ : 0 < β) (ℓ : ℕ) :
    Real.Gamma (β + ℓ) / Real.Gamma β = ∏ i ∈ Finset.range ℓ, (β + i) := by
  induction ℓ with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos hβ).ne']
  | succ ℓ ih =>
    have hpos : β + (ℓ : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos, mul_div_assoc, ih,
      Finset.prod_range_succ, mul_comm]

/-- Normalizing constant $Z_{\alpha, k} = \frac{\Gamma(|\alpha| + k)}{\Gamma(|\alpha|)\, k!}$ of
$\mu_{\alpha, k}$. -/
def sipZ {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (alphaSum α + k) / (Real.Gamma (alphaSum α) * k.factorial)

/-- Definitional expansion of `sipZ`. -/
theorem sipZ_def {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    sipZ α k = Real.Gamma (alphaSum α + k) / (Real.Gamma (alphaSum α) * k.factorial) := by rfl

/-- Evaluation formula for `sipZ`. -/
theorem sipZ_apply {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    sipZ α k = Real.Gamma (alphaSum α + k) / (Real.Gamma (alphaSum α) * k.factorial) := by rfl

/-- At `k = 0`, `sipZ α 0 = 1` when `V` is nonempty and `α > 0`. -/
theorem sipZ_zero {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x) :
    sipZ α 0 = 1 := by
  have hne : Real.Gamma (alphaSum α) ≠ 0 := (Real.Gamma_pos_of_pos (alphaSum_pos hα)).ne'
  simp [sipZ, hne]

/-- Positivity of `sipZ α k` when `V` is nonempty and `α > 0`. -/
theorem sipZ_pos {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x)
    (k : ℕ) : 0 < sipZ α k := by
  have hA := alphaSum_pos hα
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos hA) (Nat.cast_pos.mpr (Nat.factorial_pos k)))

/-- Recurrence `sipZ α (k + 1) = ((|α| + k) / (k + 1)) * sipZ α k`. -/
theorem sipZ_succ {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x)
    (k : ℕ) : sipZ α (k + 1) = ((alphaSum α + k) / (k + 1 : ℝ)) * sipZ α k := by
  have hA := alphaSum_pos hα
  have hne : alphaSum α + (k : ℝ) ≠ 0 := by positivity
  have hGne : Real.Gamma (alphaSum α) ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  have hfac : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [sipZ, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
  rw [← add_assoc, Real.Gamma_add_one hne]
  field_simp

/-- Ratio `sipZ α k / sipZ α (k + 1) = (k + 1) / (|α| + k)`. -/
theorem sipZ_div_sipZ_succ {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x)
    (k : ℕ) : sipZ α k / sipZ α (k + 1) = ((k : ℝ) + 1) / (alphaSum α + k) := by
  have hA := alphaSum_pos hα
  have hZ := (sipZ_pos hα k).ne'
  have hne : alphaSum α + (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [sipZ_succ hα k]
  field_simp

/-- Reversible measure
$\mu_{\alpha, k}(\eta) = \frac{1}{Z_{\alpha, k}} \prod_{x \in V}
\frac{\Gamma(\alpha_x + \eta_x)}{\Gamma(\alpha_x)\,\eta_x!}$ of $\mathrm{SIP}_k(G, \alpha)$. -/
def sipMeasure {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) (η : Xi V k) : ℝ :=
  (sipZ α k)⁻¹ * ∏ x : V, Real.Gamma (α x + η x) / (Real.Gamma (α x) * (η x).factorial)

/-- Definitional expansion of `sipMeasure`. -/
theorem sipMeasure_def {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) :
    sipMeasure α k = fun η ↦
      (sipZ α k)⁻¹ *
        ∏ x : V, Real.Gamma (α x + η x) / (Real.Gamma (α x) * (η x).factorial) := by rfl

/-- Evaluation formula for `sipMeasure`. -/
theorem sipMeasure_apply {V : Type*} [Fintype V] (α : V → ℝ) (k : ℕ) (η : Xi V k) :
    sipMeasure α k η =
      (sipZ α k)⁻¹ *
        ∏ x : V, Real.Gamma (α x + η x) / (Real.Gamma (α x) * (η x).factorial) := by rfl

/-- Strict positivity of `sipMeasure α k η` when `V` is nonempty and `α > 0`. -/
theorem sipMeasure_pos {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x)
    {k : ℕ} (η : Xi V k) : 0 < sipMeasure α k η := by
  refine mul_pos (inv_pos.mpr (sipZ_pos hα k)) (Finset.prod_pos fun x _ ↦ ?_)
  have hx := hα x
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos hx) (Nat.cast_pos.mpr (Nat.factorial_pos _)))

/-- Nonnegativity of `sipMeasure α k η` when `V` is nonempty and `α > 0`. -/
theorem sipMeasure_nonneg {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x)
    {k : ℕ} (η : Xi V k) : 0 ≤ sipMeasure α k η :=
  (sipMeasure_pos hα η).le

/-- At `k = 0`, `sipMeasure α 0 η = 1` for the unique empty configuration. -/
theorem sipMeasure_zero {V : Type*} [Fintype V] [Nonempty V] {α : V → ℝ} (hα : ∀ x, 0 < α x)
    (η : Xi V 0) : sipMeasure α 0 η = 1 := by
  have hprod : ∏ x : V, Real.Gamma (α x + (η x : ℝ)) /
      (Real.Gamma (α x) * ((η x).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun x _ ↦ ?_
    have hx0 : η x = 0 := Nat.le_zero.mp (η.le_total x)
    have hGx : Real.Gamma (α x) ≠ 0 := (Real.Gamma_pos_of_pos (hα x)).ne'
    simp [hx0, div_self hGx]
  rw [sipMeasure_apply, sipZ_zero hα, inv_one, hprod, mul_one]

/-- For `k = 1`, `sipMeasure α 1 (singleSite x 1)` equals `rwProb α x`. -/
theorem sipMeasure_one_eq_rwProb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (x : V) :
    sipMeasure α 1 (singleSite x 1) = rwProb α x := by
  have hA : Real.Gamma (alphaSum α) ≠ 0 := (Real.Gamma_pos_of_pos (alphaSum_pos hα)).ne'
  have hAne : alphaSum α ≠ 0 := alphaSum_ne_zero hα
  have hZ1 : sipZ α 1 = alphaSum α := by
    simp only [sipZ_apply, Nat.cast_one, Nat.factorial_one, mul_one]
    rw [Real.Gamma_add_one hAne, mul_div_cancel_right₀ _ hA]
  have hprod :
      ∏ y : V, Real.Gamma (α y + (singleSite x 1 y : ℝ)) /
        (Real.Gamma (α y) * ((singleSite x 1 y).factorial : ℝ)) = α x := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    have hrest :
        ∏ y ∈ Finset.univ.erase x, Real.Gamma (α y + (singleSite x 1 y : ℝ)) /
          (Real.Gamma (α y) * ((singleSite x 1 y).factorial : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun y hy ↦ ?_
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hGy : Real.Gamma (α y) ≠ 0 := (Real.Gamma_pos_of_pos (hα y)).ne'
      simp [hyx, div_self hGy]
    have hGx : Real.Gamma (α x) ≠ 0 := (Real.Gamma_pos_of_pos (hα x)).ne'
    have hax : α x ≠ 0 := (hα x).ne'
    rw [hrest, mul_one]
    simp only [singleSite_self, Nat.cast_one, Nat.factorial_one, mul_one]
    rw [Real.Gamma_add_one hax, mul_div_cancel_right₀ _ hGx]
  rw [sipMeasure_apply, hZ1, hprod, rwProb_def, inv_mul_eq_div]

/-- Fundamental transformation identity for $\mu_{\alpha, k}$ under single-particle addition:
$\mu_{\alpha, k+1}(\xi + \delta_x) (\xi_x + 1) =
\frac{Z_{\alpha, k}}{Z_{\alpha, k+1}} \mu_{\alpha, k}(\xi) (\alpha_x + \xi_x)$. -/
theorem sipMeasure_addSite {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ x, 0 < α x) {k : ℕ} (ξ : Xi V k) (x : V) :
    sipMeasure α (k + 1) (addSite ξ x) * ((ξ x : ℝ) + 1) =
      (sipZ α k / sipZ α (k + 1)) * sipMeasure α k ξ * (α x + ξ x) := by
  have hZ0 : sipZ α k ≠ 0 := (sipZ_pos hα k).ne'
  have hZ1 : sipZ α (k + 1) ≠ 0 := (sipZ_pos hα (k + 1)).ne'
  have hax_pos : α x + (ξ x : ℝ) ≠ 0 := by have := hα x; positivity
  have hGx : Real.Gamma (α x) ≠ 0 := (Real.Gamma_pos_of_pos (hα x)).ne'
  have hxfac : (((ξ x).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hx1 : (ξ x : ℝ) + 1 ≠ 0 := by positivity
  have hprod_rest :
      ∏ y ∈ Finset.univ.erase x, Real.Gamma (α y + (addSite ξ x y : ℝ)) /
        (Real.Gamma (α y) * ((addSite ξ x y).factorial : ℝ)) =
      ∏ y ∈ Finset.univ.erase x, Real.Gamma (α y + (ξ y : ℝ)) /
        (Real.Gamma (α y) * ((ξ y).factorial : ℝ)) :=
    Finset.prod_congr rfl fun y hy ↦ by
      rw [addSite_of_ne ξ (Finset.ne_of_mem_erase hy)]
  have hfac_x :
      (Real.Gamma (α x + (addSite ξ x x : ℝ)) /
        (Real.Gamma (α x) * ((addSite ξ x x).factorial : ℝ))) * ((ξ x : ℝ) + 1) =
      (Real.Gamma (α x + (ξ x : ℝ)) /
        (Real.Gamma (α x) * ((ξ x).factorial : ℝ))) * (α x + ξ x) := by
    simp only [addSite_self, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
    rw [← add_assoc, Real.Gamma_add_one hax_pos]
    field_simp
  simp only [sipMeasure_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), hprod_rest]
  conv_rhs =>
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  calc
    ((sipZ α (k + 1))⁻¹ *
        ((Real.Gamma (α x + (addSite ξ x x : ℝ)) /
          (Real.Gamma (α x) * ((addSite ξ x x).factorial : ℝ))) *
          ∏ y ∈ Finset.univ.erase x, Real.Gamma (α y + (ξ y : ℝ)) /
            (Real.Gamma (α y) * ((ξ y).factorial : ℝ)))) * ((ξ x : ℝ) + 1)
        = (sipZ α (k + 1))⁻¹ *
            ((Real.Gamma (α x + (addSite ξ x x : ℝ)) /
              (Real.Gamma (α x) * ((addSite ξ x x).factorial : ℝ)) * ((ξ x : ℝ) + 1)) *
              ∏ y ∈ Finset.univ.erase x, Real.Gamma (α y + (ξ y : ℝ)) /
                (Real.Gamma (α y) * ((ξ y).factorial : ℝ))) := by ring
    _ = (sipZ α (k + 1))⁻¹ *
          ((Real.Gamma (α x + (ξ x : ℝ)) /
            (Real.Gamma (α x) * ((ξ x).factorial : ℝ)) * (α x + ξ x)) *
            ∏ y ∈ Finset.univ.erase x, Real.Gamma (α y + (ξ y : ℝ)) /
              (Real.Gamma (α y) * ((ξ y).factorial : ℝ))) := by rw [hfac_x]
    _ = (sipZ α k / sipZ α (k + 1)) *
          ((sipZ α k)⁻¹ *
            (Real.Gamma (α x + (ξ x : ℝ)) /
              (Real.Gamma (α x) * ((ξ x).factorial : ℝ)) *
              ∏ y ∈ Finset.univ.erase x, Real.Gamma (α y + (ξ y : ℝ)) /
                (Real.Gamma (α y) * ((ξ y).factorial : ℝ)))) * (α x + ξ x) := by
          field_simp

/-- Explicit transformation identity for $\mu_{\alpha, k}$ under single-particle addition. -/
theorem sipMeasure_addSite_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {α : V → ℝ}
    (hα : ∀ x, 0 < α x) {k : ℕ} (ξ : Xi V k) (x : V) :
    sipMeasure α (k + 1) (addSite ξ x) * ((ξ x : ℝ) + 1) =
      (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ * (α x + ξ x) := by
  rw [sipMeasure_addSite hα ξ x, sipZ_div_sipZ_succ hα k]

/-- Total probability mass identity $\sum_{\eta \in \Xi_k} \mu_{\alpha, k}(\eta) = 1$. -/
theorem sum_sipMeasure_eq_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) :
    ∑ η : Xi V k, sipMeasure α k η = 1 := by
  induction k with
  | zero =>
    rw [Finset.sum_eq_single (default : Xi V 0)]
    · exact sipMeasure_zero hα _
    · intro η _ hne; exact (hne (Unique.eq_default η)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ k ih =>
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hA : alphaSum α + (k : ℝ) ≠ 0 := by have := alphaSum_pos hα; positivity
    have hlhs :
        ((k : ℝ) + 1) * ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η =
          ∑ x : V, ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η * (η x : ℝ) := by
      rw [Finset.mul_sum]
      calc
        ∑ η : Xi V (k + 1), ((k : ℝ) + 1) * sipMeasure α (k + 1) η
            = ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η * ∑ x : V, (η x : ℝ) := by
              refine Finset.sum_congr rfl fun η _ ↦ ?_
              rw [← Nat.cast_sum, η.sum_coe_eq, Nat.cast_add, Nat.cast_one, mul_comm]
        _ = ∑ η : Xi V (k + 1), ∑ x : V, sipMeasure α (k + 1) η * (η x : ℝ) := by
              refine Finset.sum_congr rfl fun η _ ↦ Finset.mul_sum ..
        _ = ∑ x : V, ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η * (η x : ℝ) := Finset.sum_comm
    have hstep :
        ∑ x : V, ∑ η : Xi V (k + 1), sipMeasure α (k + 1) η * (η x : ℝ) = (k : ℝ) + 1 := by
      simp_rw [sum_mul_nat_eq_sum_addSite k _ (sipMeasure α (k + 1)),
        sipMeasure_addSite_eq hα]
      rw [Finset.sum_comm]
      calc
        ∑ ξ : Xi V k, ∑ x : V,
            (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ * (α x + ξ x)
            = ∑ ξ : Xi V k, (((k : ℝ) + 1) / (alphaSum α + k)) * sipMeasure α k ξ *
                ∑ x : V, (α x + (ξ x : ℝ)) := by
              refine Finset.sum_congr rfl fun ξ _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ ξ : Xi V k, (((k : ℝ) + 1) * sipMeasure α k ξ) := by
              refine Finset.sum_congr rfl fun ξ _ ↦ ?_
              rw [← alphaSum_apply (fun x ↦ α x + (ξ x : ℝ)), alphaSum_add_nat]
              field_simp
        _ = ((k : ℝ) + 1) * ∑ ξ : Xi V k, sipMeasure α k ξ := (Finset.mul_sum ..).symm
        _ = (k : ℝ) + 1 := by rw [ih, mul_one]
    exact mul_left_cancel₀ hk1 (by rw [hlhs, hstep, mul_one])

/-- `sipMeasure α k` is a finite probability distribution on `Xi V k`. -/
theorem isProbDist_sipMeasure {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : V → ℝ} (hα : ∀ x, 0 < α x) (k : ℕ) :
    ProbabilityTheory.IsProbDist (sipMeasure α k) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun η ↦ sipMeasure_nonneg hα η, sum_sipMeasure_eq_one hα k⟩

/-- Detailed balance for `sipRate c α k` with respect to `sipMeasure α k` when edge weights are
symmetric and site weights are positive. -/
theorem sipMeasure_detailed_balance {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc : ∀ x y, c x y = c y x) (hα : ∀ x, 0 < α x)
    {k : ℕ} (η ζ : Xi V k) :
    sipMeasure α k η * sipRate c α k η ζ = sipMeasure α k ζ * sipRate c α k ζ η := by
  by_cases hηζ : η = ζ
  · subst hηζ; rfl
  · by_cases hex : ∃ x y : V, x ≠ y ∧ 1 ≤ η x ∧ ζ = moveParticle η x y
    · obtain ⟨x, y, hxy, hx, rfl⟩ := hex
      have hkpos : 0 < k := lt_of_lt_of_le hx (η.le_total x)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      let ξ : Xi V m := subSite η hx
      have hη_eq : addSite ξ x = η := addSite_subSite η hx
      have hζ_eq : addSite ξ y = moveParticle η x y := addSite_subSite_eq_moveParticle η hx y
      have hy_ζ : 1 ≤ moveParticle η x y y := by rw [moveParticle_apply_right hx hxy]; omega
      have hrate1 :
          sipRate c α (m + 1) η (moveParticle η x y) = (η x : ℝ) * c x y * (α y + η y) :=
        sipRate_apply_moveParticle c α hxy hx
      have hrate2 :
          sipRate c α (m + 1) (moveParticle η x y) η =
            ((moveParticle η x y) y : ℝ) * c y x * (α x + (moveParticle η x y) x) := by
        have h := sipRate_apply_moveParticle c α (Ne.symm hxy) hy_ζ
        rwa [moveParticle_symm hx hxy] at h
      have hηx : (η x : ℝ) = (ξ x : ℝ) + 1 := by
        rw [← hη_eq, addSite_self, Nat.cast_add, Nat.cast_one]
      have hηy : (η y : ℝ) = (ξ y : ℝ) := by
        rw [← hη_eq, addSite_of_ne ξ (Ne.symm hxy)]
      have hζy : ((moveParticle η x y) y : ℝ) = (ξ y : ℝ) + 1 := by
        rw [← hζ_eq, addSite_self, Nat.cast_add, Nat.cast_one]
      have hζx : ((moveParticle η x y) x : ℝ) = (ξ x : ℝ) := by
        rw [← hζ_eq, addSite_of_ne ξ hxy]
      have hlhs :
          sipMeasure α (m + 1) η * sipRate c α (m + 1) η (moveParticle η x y) =
            (sipZ α m / sipZ α (m + 1)) * sipMeasure α m ξ *
              (α x + ξ x) * c x y * (α y + ξ y) := by
        rw [hrate1]
        calc
          sipMeasure α (m + 1) η * ((η x : ℝ) * c x y * (α y + η y))
              = sipMeasure α (m + 1) (addSite ξ x) *
                  (((ξ x : ℝ) + 1) * c x y * (α y + (ξ y : ℝ))) := by
                rw [hηx, hηy, ← hη_eq]
          _ = (sipMeasure α (m + 1) (addSite ξ x) * ((ξ x : ℝ) + 1)) * c x y *
                (α y + (ξ y : ℝ)) := by ring
          _ = (sipZ α m / sipZ α (m + 1)) * sipMeasure α m ξ *
                (α x + ξ x) * c x y * (α y + ξ y) := by
              rw [sipMeasure_addSite hα ξ x]
      have hrhs :
          sipMeasure α (m + 1) (moveParticle η x y) *
              sipRate c α (m + 1) (moveParticle η x y) η =
            (sipZ α m / sipZ α (m + 1)) * sipMeasure α m ξ *
              (α y + ξ y) * c y x * (α x + ξ x) := by
        rw [hrate2]
        calc
          sipMeasure α (m + 1) (moveParticle η x y) *
                (((moveParticle η x y) y : ℝ) * c y x * (α x + (moveParticle η x y) x))
              = sipMeasure α (m + 1) (addSite ξ y) *
                  (((ξ y : ℝ) + 1) * c y x * (α x + (ξ x : ℝ))) := by
                rw [hζy, hζx, ← hζ_eq]
          _ = (sipMeasure α (m + 1) (addSite ξ y) * ((ξ y : ℝ) + 1)) * c y x *
                (α x + (ξ x : ℝ)) := by ring
          _ = (sipZ α m / sipZ α (m + 1)) * sipMeasure α m ξ *
                (α y + ξ y) * c y x * (α x + ξ x) := by
              rw [sipMeasure_addSite hα ξ y]
      rw [hlhs, hrhs, hc x y]
      ring
    · push Not at hex
      have hex2 : ∀ x y : V, x ≠ y → 1 ≤ ζ x → η ≠ moveParticle ζ x y := by
        intro x y hxy hx heq
        have hback : ζ = moveParticle η y x := (moveParticle_eq_iff_symm hx hxy).mp heq |>.2
        have hy_η : 1 ≤ η y := (moveParticle_eq_iff_symm hx hxy).mp heq |>.1
        exact hex y x (Ne.symm hxy) hy_η hback
      rw [sipRate_eq_zero_of_not_move c α hex, sipRate_eq_zero_of_not_move c α hex2, mul_zero,
        mul_zero]

/-- Reversibility of `sipRate c α k` with respect to the measure induced by `sipMeasure α k`. -/
theorem isJumpReversible_sipRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc : ∀ x y, c x y = c y x) (hα : ∀ x, 0 < α x) :
    ProbabilityTheory.IsJumpReversible (isProbDist_sipMeasure hα k).toPMF.toMeasure
      (sipRate c α k) := by
  intro η ζ _
  simp only [toPMF_toMeasure_real_singleton]
  exact sipMeasure_detailed_balance hc hα η ζ

/-- Jump invariance of the measure induced by `sipMeasure α k` under `sipRate c α k`. -/
theorem isJumpInvariant_sipRate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hc : ∀ x y, c x y = c y x) (hα : ∀ x, 0 < α x) :
    ProbabilityTheory.IsJumpInvariant (isProbDist_sipMeasure hα k).toPMF.toMeasure
      (sipRate c α k) :=
  (isJumpReversible_sipRate k hc hα).isJumpInvariant

/-- Moving one particle across an edge of `supportGraph c` gives an edge of
`supportGraph (sipRate c α k)`. -/
theorem supportGraph_sipRate_adj_moveParticle {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hα : ∀ z, 0 < α z) {η : Xi V k} {x y : V}
    (hadj : (supportGraph c).Adj x y) (hx : 1 ≤ η x) :
    (supportGraph (sipRate c α k)).Adj η (moveParticle η x y) := by
  have hxy : x ≠ y := hadj.1
  have hy_pos : 1 ≤ moveParticle η x y y := by rw [moveParticle_apply_right hx hxy]; omega
  refine ⟨(moveParticle_ne_self hx hxy).symm, ?_, ?_⟩
  · rw [sipRate_apply_moveParticle c α hxy hx]
    have hηx : (0 : ℝ) < (η x : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hx)
    have hαy : 0 < α y + (η y : ℝ) := by have := hα y; positivity
    exact mul_pos (mul_pos hηx hadj.2.1) hαy
  · have hback := sipRate_apply_moveParticle c α (Ne.symm hxy) hy_pos
    rw [moveParticle_symm hx hxy] at hback
    rw [hback]
    have hζy : (0 : ℝ) < (moveParticle η x y y : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hy_pos)
    have hαx : 0 < α x + (moveParticle η x y x : ℝ) := by have := hα x; positivity
    exact mul_pos (mul_pos hζy hadj.2.2) hαx

/-- Transporting one particle along a walk in `supportGraph c` gives reachability in
`supportGraph (sipRate c α k)`. -/
theorem reachable_moveParticle_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hα : ∀ z, 0 < α z) {x w : V}
    (p : (supportGraph c).Walk x w) {η : Xi V k} (hx : 1 ≤ η x) :
    (supportGraph (sipRate c α k)).Reachable η (moveParticle η x w) := by
  induction p generalizing η with
  | nil =>
    rw [moveParticle_self]
  | @cons u v w hadj q ih =>
    have hstep := (supportGraph_sipRate_adj_moveParticle k hα hadj hx).reachable
    have hv : 1 ≤ moveParticle η u v v := by rw [moveParticle_apply_right hx hadj.1]; omega
    have hrest := ih hv
    rw [moveParticle_moveParticle_eq hx hadj.1 w] at hrest
    exact hstep.trans hrest

private theorem reachable_singleSite_of_sum_erase_le {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (k : ℕ) (hG : (supportGraph c).Connected) (hα : ∀ z, 0 < α z)
    (v₀ : V) :
    ∀ (m : ℕ) (η : Xi V k), ∑ x ∈ Finset.univ.erase v₀, η x ≤ m →
      (supportGraph (sipRate c α k)).Reachable η (singleSite v₀ k) := by
  intro m
  induction m with
  | zero =>
    intro η hm
    have h0 : ∀ x ∈ Finset.univ.erase v₀, η x = 0 :=
      Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hm)
    have heq : η = singleSite v₀ k := by
      ext x
      by_cases hxv : x = v₀
      · subst hxv
        have hrest : ∑ y ∈ Finset.univ.erase x, η y = 0 := Finset.sum_eq_zero h0
        have hsum := η.sum_eq
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hrest, add_zero] at hsum
        simp [hsum]
      · have hmem : x ∈ Finset.univ.erase v₀ := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
        simp [hxv, h0 x hmem]
    rw [heq]
  | succ m ih =>
    intro η hm
    by_cases hdone : ∑ x ∈ Finset.univ.erase v₀, η x = 0
    · exact ih η (Nat.le_zero.mpr hdone |>.trans (Nat.zero_le m))
    · obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdone
      have hxv : x ≠ v₀ := Finset.ne_of_mem_erase hx_mem
      have hx : 1 ≤ η x := Nat.pos_of_ne_zero hx_ne
      obtain ⟨p⟩ := hG x v₀
      have hmove := reachable_moveParticle_of_walk k hα p hx
      have hsum_drop : ∑ y ∈ Finset.univ.erase v₀, moveParticle η x v₀ y ≤ m := by
        have hsplit : ∑ y ∈ Finset.univ.erase v₀, moveParticle η x v₀ y + 1 =
            ∑ y ∈ Finset.univ.erase v₀, η y := by
          rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem,
            moveParticle_apply_left hx hxv]
          have hrest : ∑ y ∈ (Finset.univ.erase v₀).erase x, moveParticle η x v₀ y =
              ∑ y ∈ (Finset.univ.erase v₀).erase x, η y := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
            have hyv : y ≠ v₀ := Finset.ne_of_mem_erase (Finset.mem_erase.mp hy).2
            exact moveParticle_apply_of_ne hyx hyv
          rw [hrest]
          omega
        omega
      exact hmove.trans (ih (moveParticle η x v₀) hsum_drop)

/-- Irreducibility (preconnectedness) of `supportGraph (sipRate c α k)` when `supportGraph c` is
connected and all site weights are positive. -/
theorem supportGraph_sipRate_preconnected {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (hG : (supportGraph c).Connected) (hα : ∀ z, 0 < α z)
    (k : ℕ) : (supportGraph (sipRate c α k)).Preconnected := by
  obtain ⟨v₀⟩ := hG.nonempty
  intro η ζ
  have h1 := reachable_singleSite_of_sum_erase_le k hG hα v₀ k η
    ((Finset.sum_le_sum_of_subset (Finset.erase_subset v₀ Finset.univ)).trans_eq η.sum_eq)
  have h2 := reachable_singleSite_of_sum_erase_le k hG hα v₀ k ζ
    ((Finset.sum_le_sum_of_subset (Finset.erase_subset v₀ Finset.univ)).trans_eq ζ.sum_eq)
  exact h1.trans h2.symm

/-- Connectivity of `supportGraph (sipRate c α k)` when `supportGraph c` is connected and all
site weights are positive. -/
theorem supportGraph_sipRate_connected {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → ℝ} {α : V → ℝ} (hG : (supportGraph c).Connected) (hα : ∀ z, 0 < α z)
    (k : ℕ) : (supportGraph (sipRate c α k)).Connected := by
  have : Nonempty V := hG.nonempty
  exact ⟨supportGraph_sipRate_preconnected hG hα k⟩

end InvariantMeasure

end Papers.arxiv_2303_16607

end
