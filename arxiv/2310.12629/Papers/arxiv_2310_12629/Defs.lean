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

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions for Frank-Wolfe-Based Metarounding (`arXiv:2310.12629`)

Core mathematical definitions from Sections 1, 2, and 4 of Mitsuboshi, Hatano, and Takimoto,
*Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding Algorithm*
(`arXiv:2310.12629`), formalized strictly under standard Lean axioms.

## Main definitions

- `dotProductBilin`: canonical bilinear dot-product pairing `(ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ`.
- `probSimplex`: probability simplex $\mathcal{P}^\iota = \{p \in [0, 1]^\iota \mid \|p\|_1 = 1\}$
  (bridged to `Convexity.StdSimplex ℝ ι`).
- `combDiam`: $\ell_\infty$-diameter $D_\infty = \max_{c \in \mathcal{C}} \|c\|_\infty$.
- `barrierFn`, `effectiveDomain`, `algInterior`: extended-real indicator $I_S$, effective domain,
  and algebraic interior (Footnote 1).
- `IsRelaxApproxAlg`: relax-based $\alpha$-approximation algorithm (Definition 1).
- `weightedComb`, `expectedComb`, `IsAlphaMetaroundingDist`, `IsAlphaMetaroundingAlg`:
  $\alpha$-metarounding distributions and algorithms (Definition 2).
- `alphaRegret`, `expectedAlphaRegret`: online combinatorial linear optimization $\alpha$-regret.
- `IsStronglyConvexWrt`, `IsSmoothWrt`, `l1Norm`, `lInfNorm`, `weightedL1Norm`, `weightedLInfNorm`:
  strong convexity and smoothness with respect to a general norm.
- `fenchelConj`, `fenchelSubdiff`: Fenchel conjugate (Definition 3) and subdifferential,
  instantiating `TauCeti.fenchelConjugate` and `TauCeti.subdifferential`.
- `IsPrimalFeasible`, `IsPrimalOptimal`, `IsDualFeasible`, `IsDualOptimal`, `dualBoundM`,
  `lossSet`, `klReg`, `regFunc`, `regFuncConj`, `maxFunc`: optimization formulations
  (`eq:main-primal`, `eq:main-dual`, `eq:main-dual-02`, `eq:main-dual-entropy`,
  `eq:main-primal-entropy`).
-/

public section

namespace Papers.arxiv_2310_12629

open scoped Matrix

/-! ### Bilinear Dot Product Pairing -/

/-- Canonical bilinear dot-product pairing `(x, y) ↦ x ⬝ᵥ y` on `ι → ℝ`. -/
public def dotProductBilin (ι : Type*) [Fintype ι] :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dotProduct
    (fun x₁ x₂ y => add_dotProduct x₁ x₂ y)
    (fun a x y => smul_dotProduct a x y)
    (fun x y₁ y₂ => dotProduct_add x y₁ y₂)
    (fun a x y => dotProduct_smul a x y)

/-- Evaluating `dotProductBilin` gives the standard dot product. -/
@[simp]
public theorem dotProductBilin_apply {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    dotProductBilin ι x y = x ⬝ᵥ y := by
  rfl

/-- Symmetry of `dotProductBilin`. -/
public theorem dotProductBilin_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    dotProductBilin ι x y = dotProductBilin ι y x :=
  dotProduct_comm x y

/-- Flip of `dotProductBilin` is itself. -/
@[simp]
public theorem dotProductBilin_flip {ι : Type*} [Fintype ι] :
    (dotProductBilin ι).flip = dotProductBilin ι := by
  ext x y
  exact dotProduct_comm y x

/-- Transpose-adjoint identity `(Aᵀ *ᵥ d) ⬝ᵥ w = d ⬝ᵥ (A *ᵥ w)`. -/
public theorem transpose_mulVec_dotProduct {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (d : Fin k → ℝ) (w : Fin n → ℝ) :
    (Aᵀ *ᵥ d) ⬝ᵥ w = d ⬝ᵥ (A *ᵥ w) := by
  rw [Matrix.mulVec_transpose]
  exact (Matrix.dotProduct_mulVec d A w).symm

/-! ### Probability Simplex -/

/-- The probability simplex $\mathcal{P}^\iota = \{p \in [0, 1]^\iota \mid \sum_i p_i = 1\}$
over a finite index type `ι` (`main.tex:410–415`). -/
@[expose]
public def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Bridge between `probSimplex ι` and Mathlib's `Convexity.StdSimplex ℝ ι`. -/
public theorem probSimplex_eq_range_stdSimplex (ι : Type*) [Fintype ι] :
    probSimplex ι = Set.range (fun t : Convexity.StdSimplex ℝ ι => (t.weights : ι → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext p
  simp [probSimplex, Set.mem_iInter]

/-- Every coordinate of `p ∈ probSimplex ι` lies in `[0, 1]`. -/
public theorem mem_Icc_of_mem_probSimplex {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : p ∈ probSimplex ι) (i : ι) : p i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hp.1 i, ?_⟩
  calc
    p i ≤ ∑ j : ι, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

/-- Convexity of `probSimplex ι`. -/
public theorem convex_probSimplex (ι : Type*) [Fintype ι] : Convex ℝ (probSimplex ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one]
  exact hab

/-- Compactness of `probSimplex ι`. -/
public theorem isCompact_probSimplex (ι : Type*) [Fintype ι] : IsCompact (probSimplex ι) := by
  have hsub : probSimplex ι ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    fun p hp i _ => mem_Icc_of_mem_probSimplex hp i
  have hclosed : IsClosed (probSimplex ι) := by
    have h1 : IsClosed {p : ι → ℝ | ∀ i, 0 ≤ p i} := by
      have : {p : ι → ℝ | ∀ i, 0 ≤ p i} = ⋂ i, {p : ι → ℝ | 0 ≤ p i} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {p : ι → ℝ | ∑ i : ι, p i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Nonemptiness of `probSimplex ι` when `ι` is nonempty. -/
public theorem probSimplex_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] :
    (probSimplex ι).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Pi.single i₀ (1 : ℝ), fun j => ?_, ?_⟩
  · by_cases h : j = i₀
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp

/-- Standard basis vector `Pi.single i 1` lies in `probSimplex ι`. -/
public theorem single_mem_probSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (Pi.single i (1 : ℝ) : ι → ℝ) ∈ probSimplex ι := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-! ### Combinatorial Set Diameter, Barrier Function, Domain, and Algebraic Interior -/

/-- Maximal $\ell_\infty$-norm $D_\infty = \max_{c \in \mathcal{C}} \|c\|_\infty$ of a finite
combinatorial set (`main.tex:406`). Returns `0` on the empty set. -/
public noncomputable def combDiam {n : ℕ} (C : Finset (Fin n → ℝ)) : ℝ :=
  if h : C.Nonempty then C.sup' h (fun c => ‖c‖) else 0

/-- `combDiam` of the empty set is `0`. -/
@[simp]
public theorem combDiam_empty {n : ℕ} : combDiam (∅ : Finset (Fin n → ℝ)) = 0 := by
  simp [combDiam]

/-- `combDiam C` is always nonnegative. -/
public theorem combDiam_nonneg {n : ℕ} (C : Finset (Fin n → ℝ)) : 0 ≤ combDiam C := by
  unfold combDiam
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    exact le_trans (norm_nonneg c) (Finset.le_sup' (f := fun c => ‖c‖) hc)
  · exact le_rfl

/-- Every vector in `C` has $\ell_\infty$-norm at most `combDiam C`. -/
public theorem norm_le_combDiam {n : ℕ} {C : Finset (Fin n → ℝ)} {c : Fin n → ℝ}
    (hc : c ∈ C) : ‖c‖ ≤ combDiam C := by
  have hne : C.Nonempty := ⟨c, hc⟩
  simp only [combDiam, hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun v => ‖v‖) hc

/-- Every entry of `c ∈ C` has absolute value at most `combDiam C`. -/
public theorem abs_apply_le_combDiam {n : ℕ} {C : Finset (Fin n → ℝ)} {c : Fin n → ℝ}
    (hc : c ∈ C) (i : Fin n) : |c i| ≤ combDiam C :=
  le_trans (norm_le_pi_norm c i) (norm_le_combDiam hc)

/-- Every entry of `c ∈ C` is at most `combDiam C`. -/
public theorem apply_le_combDiam {n : ℕ} {C : Finset (Fin n → ℝ)} {c : Fin n → ℝ}
    (hc : c ∈ C) (i : Fin n) : c i ≤ combDiam C :=
  le_trans (le_abs_self (c i)) (abs_apply_le_combDiam hc i)

/-- Characterization of upper bounds on `combDiam C` for nonempty `C`. -/
public theorem combDiam_le_iff {n : ℕ} {C : Finset (Fin n → ℝ)} (hC : C.Nonempty) {r : ℝ} :
    combDiam C ≤ r ↔ ∀ c ∈ C, ‖c‖ ≤ r := by
  simp only [combDiam, hC, ↓reduceDIte, Finset.sup'_le_iff]

/-- Attainment of `combDiam C` for nonempty `C`. -/
public theorem exists_norm_eq_combDiam {n : ℕ} {C : Finset (Fin n → ℝ)} (hC : C.Nonempty) :
    ∃ c ∈ C, ‖c‖ = combDiam C := by
  obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup' hC (fun v => ‖v‖)
  exact ⟨c, hc, by simp only [combDiam, hC, ↓reduceDIte, hmax]⟩

/-- Indicator (barrier) function $I_S : E \to \{0, +\infty\}$ (`main.tex:427–429`), taking
value `0` on `S` and `⊤` off `S`. -/
public noncomputable def barrierFn {E : Type*} (S : Set E) (x : E) : EReal := by
  classical exact if x ∈ S then (0 : EReal) else ⊤

/-- `barrierFn S x = 0` when `x ∈ S`. -/
@[simp]
public theorem barrierFn_of_mem {E : Type*} {S : Set E} {x : E} (hx : x ∈ S) :
    barrierFn S x = 0 := by
  classical simp [barrierFn, hx]

/-- `barrierFn S x = ⊤` when `x ∉ S`. -/
@[simp]
public theorem barrierFn_of_notMem {E : Type*} {S : Set E} {x : E} (hx : x ∉ S) :
    barrierFn S x = ⊤ := by
  classical simp [barrierFn, hx]

/-- `barrierFn S x` is never `⊥`. -/
@[simp]
public theorem barrierFn_ne_bot {E : Type*} (S : Set E) (x : E) :
    barrierFn S x ≠ ⊥ := by
  classical
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- `barrierFn S x = 0` iff `x ∈ S` (`main.tex:429`). -/
public theorem barrierFn_eq_zero_iff {E : Type*} {S : Set E} {x : E} :
    barrierFn S x = 0 ↔ x ∈ S := by
  classical
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- `barrierFn S x < ⊤` iff `x ∈ S`. -/
public theorem barrierFn_lt_top_iff {E : Type*} {S : Set E} {x : E} :
    barrierFn S x < ⊤ ↔ x ∈ S := by
  classical
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- Effective domain $\mathrm{dom}\, f = \{x \mid f(x) < +\infty\}$ of an extended-real function
$f : E \to (-\infty, +\infty]$. -/
@[expose]
public def effectiveDomain {E : Type*} (f : E → EReal) : Set E :=
  {x | f x < ⊤}

/-- Membership in `effectiveDomain f`. -/
public theorem mem_effectiveDomain_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDomain f ↔ f x < ⊤ := Iff.rfl

/-- Effective domain of `barrierFn S` is `S`. -/
@[simp]
public theorem effectiveDomain_barrierFn {E : Type*} (S : Set E) :
    effectiveDomain (barrierFn S) = S := by
  ext x
  exact barrierFn_lt_top_iff

/-- Algebraic interior (core) of a subset `S` of a real vector space, matching Footnote 1 of
`main.tex:537–544`. -/
@[expose]
public def algInterior {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E) : Set E :=
  {w ∈ S | ∀ v : E, ∃ t : ℝ, 0 < t ∧ ∀ τ ∈ Set.Icc (0 : ℝ) t, w + τ • v ∈ S}

/-- The algebraic interior of `S` is contained in `S`. -/
public theorem algInterior_subset {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E) :
    algInterior S ⊆ S :=
  fun _ hw => hw.1

/-! ### Relax-Based Approximation and Metarounding (Definitions 1 & 2) -/

/-- Definition 1 (`main.tex:431–444`): `B` is a relax-based `α`-approximation algorithm for
`(C, relaxC)` if `relaxC` is convex, `C ⊆ relaxC`, and for every nonnegative `ℓ`, `B ℓ ∈ C`
and `B ℓ ⬝ᵥ ℓ ≤ α * (p ⬝ᵥ ℓ)` for all `p ∈ relaxC`. -/
@[expose]
public def IsRelaxApproxAlg {n : ℕ} (C relaxC : Set (Fin n → ℝ)) (α : ℝ)
    (B : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  Convex ℝ relaxC ∧
  C ⊆ relaxC ∧
  ∀ ℓ : Fin n → ℝ, (∀ i, 0 ≤ ℓ i) → B ℓ ∈ C ∧ ∀ p ∈ relaxC, B ℓ ⬝ᵥ ℓ ≤ α * (p ⬝ᵥ ℓ)

/-- Relaxation set convexity from `IsRelaxApproxAlg`. -/
public theorem IsRelaxApproxAlg.convex_relax {n : ℕ} {C relaxC : Set (Fin n → ℝ)} {α : ℝ}
    {B : (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsRelaxApproxAlg C relaxC α B) :
    Convex ℝ relaxC := hB.1

/-- Inclusion `C ⊆ relaxC` from `IsRelaxApproxAlg`. -/
public theorem IsRelaxApproxAlg.subset_relax {n : ℕ} {C relaxC : Set (Fin n → ℝ)} {α : ℝ}
    {B : (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsRelaxApproxAlg C relaxC α B) :
    C ⊆ relaxC := hB.2.1

/-- Output membership `B ℓ ∈ C` for nonnegative `ℓ`. -/
public theorem IsRelaxApproxAlg.mem_comb {n : ℕ} {C relaxC : Set (Fin n → ℝ)} {α : ℝ}
    {B : (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsRelaxApproxAlg C relaxC α B)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) : B ℓ ∈ C :=
  (hB.2.2 ℓ hℓ).1

/-- Approximation guarantee against every `p ∈ relaxC`. -/
public theorem IsRelaxApproxAlg.dotProduct_le {n : ℕ} {C relaxC : Set (Fin n → ℝ)} {α : ℝ}
    {B : (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsRelaxApproxAlg C relaxC α B)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) {p : Fin n → ℝ} (hp : p ∈ relaxC) :
    B ℓ ⬝ᵥ ℓ ≤ α * (p ⬝ᵥ ℓ) :=
  (hB.2.2 ℓ hℓ).2 p hp

/-- Infimum formulation of Definition 1 (`main.tex:438–440`): when `relaxC` is nonempty and
`0 < α`, `B ℓ ⬝ᵥ ℓ ≤ α * sInf ((· ⬝ᵥ ℓ) '' relaxC)`. -/
public theorem IsRelaxApproxAlg.dotProduct_le_sInf {n : ℕ} {C relaxC : Set (Fin n → ℝ)} {α : ℝ}
    {B : (Fin n → ℝ) → (Fin n → ℝ)} (hB : IsRelaxApproxAlg C relaxC α B)
    (hne : relaxC.Nonempty) (hα : 0 < α) {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    B ℓ ⬝ᵥ ℓ ≤ α * sInf ((fun p => p ⬝ᵥ ℓ) '' relaxC) := by
  have hle : (B ℓ ⬝ᵥ ℓ) / α ≤ sInf ((fun p => p ⬝ᵥ ℓ) '' relaxC) := by
    apply le_csInf (hne.image _)
    rintro _ ⟨p, hp, rfl⟩
    exact (div_le_iff₀ hα).2 (by simpa [mul_comm] using hB.dotProduct_le hℓ hp)
  have := (div_le_iff₀ hα).1 hle
  linarith

/-- Weighted combination $\sum_j \lambda_j v_j$ of a finite family of vectors in `ℝ^n`. -/
public def weightedComb {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → (Fin n → ℝ))
    (lam : ι → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : ι, lam j * v j i

/-- Coordinate evaluation of `weightedComb`. -/
@[simp]
public theorem weightedComb_apply {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → (Fin n → ℝ))
    (lam : ι → ℝ) (i : Fin n) :
    weightedComb v lam i = ∑ j : ι, lam j * v j i := by
  rfl

/-- Linearity of dot product with `weightedComb`. -/
public theorem weightedComb_dotProduct {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → (Fin n → ℝ))
    (lam : ι → ℝ) (ℓ : Fin n → ℝ) :
    weightedComb v lam ⬝ᵥ ℓ = ∑ j : ι, lam j * (v j ⬝ᵥ ℓ) := by
  simp only [dotProduct, weightedComb_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Symmetry of dot product with `weightedComb`. -/
public theorem dotProduct_weightedComb {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → (Fin n → ℝ))
    (lam : ι → ℝ) (ℓ : Fin n → ℝ) :
    ℓ ⬝ᵥ weightedComb v lam = ∑ j : ι, lam j * (ℓ ⬝ᵥ v j) := by
  rw [dotProduct_comm, weightedComb_dotProduct]
  refine Finset.sum_congr rfl fun j _ => by rw [dotProduct_comm]

/-- Convex combinations of nonnegative vectors are nonnegative. -/
public theorem weightedComb_nonneg {n : ℕ} {ι : Type*} [Fintype ι] {v : ι → (Fin n → ℝ)}
    {lam : ι → ℝ} (hlam : lam ∈ probSimplex ι) (hv : ∀ j i, 0 ≤ v j i) (i : Fin n) :
    0 ≤ weightedComb v lam i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hlam.1 j) (hv j i)

/-- Coordinate upper bound for convex combinations of vectors from `C`. -/
public theorem weightedComb_le_combDiam {n : ℕ} {ι : Type*} [Fintype ι] {C : Finset (Fin n → ℝ)}
    {v : ι → (Fin n → ℝ)} {lam : ι → ℝ} (hlam : lam ∈ probSimplex ι)
    (hv : ∀ j, v j ∈ C) (i : Fin n) :
    weightedComb v lam i ≤ combDiam C := by
  calc
    weightedComb v lam i = ∑ j, lam j * v j i := rfl
    _ ≤ ∑ j, lam j * combDiam C :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (apply_le_combDiam (hv j) i) (hlam.1 j)
    _ = (∑ j, lam j) * combDiam C := (Finset.sum_mul _ _ _).symm
    _ = combDiam C := by rw [hlam.2, one_mul]

/-- A convex combination of vectors in `S` lies in `convexHull ℝ S`. -/
public theorem weightedComb_mem_convexHull {n : ℕ} {ι : Type*} [Fintype ι]
    {S : Set (Fin n → ℝ)} {v : ι → (Fin n → ℝ)} {lam : ι → ℝ}
    (hlam : lam ∈ probSimplex ι) (hv : ∀ j, v j ∈ S) :
    weightedComb v lam ∈ convexHull ℝ S := by
  have hcenter :
      Finset.univ.centerMass lam v = weightedComb v lam := by
    ext i
    simp only [Finset.centerMass, hlam.2, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      weightedComb_apply, one_mul]
  rw [← hcenter]
  exact Finset.centerMass_mem_convexHull Finset.univ
    (fun j _ => hlam.1 j) (by rw [hlam.2]; exact zero_lt_one) (fun j _ => hv j)

/-- Expected combinatorial vector $\mathbb{E}_{c \sim \lambda}[c] = \sum_{c \in \mathcal{C}}
\lambda_c c$ for a distribution `lam` over `C`. -/
@[expose]
public def expectedComb {n : ℕ} (C : Finset (Fin n → ℝ)) (lam : C → ℝ) : Fin n → ℝ :=
  weightedComb (fun c : C => c.1) lam

/-- Coordinate evaluation of `expectedComb`. -/
public theorem expectedComb_apply {n : ℕ} (C : Finset (Fin n → ℝ)) (lam : C → ℝ) (i : Fin n) :
    expectedComb C lam i = ∑ c : C, lam c * c.1 i := by
  rfl

/-- Dot product with `expectedComb`. -/
public theorem dotProduct_expectedComb {n : ℕ} (C : Finset (Fin n → ℝ)) (lam : C → ℝ)
    (ℓ : Fin n → ℝ) :
    ℓ ⬝ᵥ expectedComb C lam = ∑ c : C, lam c * (ℓ ⬝ᵥ c.1) :=
  dotProduct_weightedComb (fun c : C => c.1) lam ℓ

/-- Definition 2 (pointwise, `main.tex:452–464`): `lam` is an `α`-metarounding distribution
for `x` over `C` if `lam ∈ probSimplex C` and `𝔼[c] ⬝ᵥ ℓ ≤ α * (x ⬝ᵥ ℓ)` for all `ℓ ≥ 0`. -/
public def IsAlphaMetaroundingDist {n : ℕ} (C : Finset (Fin n → ℝ)) (α : ℝ)
    (x : Fin n → ℝ) (lam : C → ℝ) : Prop :=
  lam ∈ probSimplex C ∧ ∀ ℓ : Fin n → ℝ, (∀ i, 0 ≤ ℓ i) →
    expectedComb C lam ⬝ᵥ ℓ ≤ α * (x ⬝ᵥ ℓ)

/-- Definition 2 (`main.tex:452–464`): `A` is an `α`-metarounding algorithm for `(C, relaxC)`. -/
@[expose]
public def IsAlphaMetaroundingAlg {n : ℕ} (C : Finset (Fin n → ℝ)) (relaxC : Set (Fin n → ℝ))
    (α : ℝ) (A : (Fin n → ℝ) → (C → ℝ)) : Prop :=
  ∀ x ∈ relaxC, IsAlphaMetaroundingDist C α x (A x)

/-- Equivalence between the linear-functional and coordinatewise forms of `α`-metarounding. -/
public theorem isAlphaMetaroundingDist_iff_coord {n : ℕ} {C : Finset (Fin n → ℝ)} {α : ℝ}
    {x : Fin n → ℝ} {lam : C → ℝ} :
    IsAlphaMetaroundingDist C α x lam ↔
      lam ∈ probSimplex C ∧ ∀ i, expectedComb C lam i ≤ α * x i := by
  constructor
  · rintro ⟨hlam, hdot⟩
    refine ⟨hlam, fun i => ?_⟩
    classical
    let e : Fin n → ℝ := Pi.single i (1 : ℝ)
    have he : ∀ j, 0 ≤ e j := fun j => by
      by_cases hji : j = i
      · subst hji; simp [e]
      · simp [e, Pi.single_eq_of_ne hji]
    have h := hdot e he
    simpa [e, dotProduct, Pi.single_apply] using h
  · rintro ⟨hlam, hcoord⟩
    refine ⟨hlam, fun ℓ hℓ => ?_⟩
    calc
      expectedComb C lam ⬝ᵥ ℓ = ∑ i, expectedComb C lam i * ℓ i := rfl
      _ ≤ ∑ i, (α * x i) * ℓ i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoord i) (hℓ i)
      _ = α * (x ⬝ᵥ ℓ) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Online Combinatorial Linear Optimization Regret (`main.tex:132–139, 214–220`) -/

/-- Deterministic `α`-regret $R_T(\alpha) = \sum_{t=1}^T c_t \cdot \ell_t -
\alpha \min_{c \in \mathcal{C}} \sum_{t=1}^T c \cdot \ell_t$ (`main.tex:134–138`). -/
public noncomputable def alphaRegret {n T : ℕ} (C : Finset (Fin n → ℝ)) (hC : C.Nonempty)
    (α : ℝ) (cSeq ℓSeq : Fin T → (Fin n → ℝ)) : ℝ :=
  (∑ t : Fin T, cSeq t ⬝ᵥ ℓSeq t) - α * C.inf' hC (fun c => ∑ t : Fin T, c ⬝ᵥ ℓSeq t)

/-- Expected `α`-regret for a sequence of distributions `lamSeq` over `C`. -/
public noncomputable def expectedAlphaRegret {n T : ℕ} (C : Finset (Fin n → ℝ)) (hC : C.Nonempty)
    (α : ℝ) (lamSeq : Fin T → (C → ℝ)) (ℓSeq : Fin T → (Fin n → ℝ)) : ℝ :=
  (∑ t : Fin T, expectedComb C (lamSeq t) ⬝ᵥ ℓSeq t) -
    α * C.inf' hC (fun c => ∑ t : Fin T, c ⬝ᵥ ℓSeq t)

/-- Combining an `α`-metarounding algorithm over `(C, relaxC)` with any online linear
optimization sequence `xSeq` in `relaxC` achieves expected `α`-regret at most `α` times the
1-regret of `xSeq` against `C` (`main.tex:214–220`). -/
public theorem expectedAlphaRegret_le_of_metarounding {n T : ℕ} {C : Finset (Fin n → ℝ)}
    (hC : C.Nonempty) {relaxC : Set (Fin n → ℝ)} {α : ℝ} {A : (Fin n → ℝ) → (C → ℝ)}
    (hA : IsAlphaMetaroundingAlg C relaxC α A)
    (xSeq ℓSeq : Fin T → (Fin n → ℝ)) (hx : ∀ t, xSeq t ∈ relaxC)
    (hℓ : ∀ t i, 0 ≤ ℓSeq t i) :
    expectedAlphaRegret C hC α (fun t => A (xSeq t)) ℓSeq ≤
      α * ((∑ t : Fin T, xSeq t ⬝ᵥ ℓSeq t) -
        C.inf' hC (fun c => ∑ t : Fin T, c ⬝ᵥ ℓSeq t)) := by
  have hsum :
      ∑ t : Fin T, expectedComb C (A (xSeq t)) ⬝ᵥ ℓSeq t ≤
        α * ∑ t : Fin T, xSeq t ⬝ᵥ ℓSeq t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => (hA (xSeq t) (hx t)).2 (ℓSeq t) (hℓ t)
  unfold expectedAlphaRegret
  linarith

/-- Comparison of expected `α`-regret with the OLO 1-regret over `relaxC` when `p ↦ ∑ t, p ⬝ᵥ ℓ_t`
is bounded below on `relaxC` (`main.tex:214–220`). -/
public theorem expectedAlphaRegret_le_mul_olo_regret {n T : ℕ} {C : Finset (Fin n → ℝ)}
    (hC : C.Nonempty) {relaxC : Set (Fin n → ℝ)} {α : ℝ} {A : (Fin n → ℝ) → (C → ℝ)}
    (hsub : (C : Set (Fin n → ℝ)) ⊆ relaxC) (hα : 0 ≤ α)
    (hA : IsAlphaMetaroundingAlg C relaxC α A)
    (xSeq ℓSeq : Fin T → (Fin n → ℝ)) (hx : ∀ t, xSeq t ∈ relaxC)
    (hℓ : ∀ t i, 0 ≤ ℓSeq t i)
    (hbdd : BddBelow ((fun p : Fin n → ℝ => ∑ t : Fin T, p ⬝ᵥ ℓSeq t) '' relaxC)) :
    expectedAlphaRegret C hC α (fun t => A (xSeq t)) ℓSeq ≤
      α * ((∑ t : Fin T, xSeq t ⬝ᵥ ℓSeq t) -
        sInf ((fun p : Fin n → ℝ => ∑ t : Fin T, p ⬝ᵥ ℓSeq t) '' relaxC)) := by
  have hinf :
      sInf ((fun p : Fin n → ℝ => ∑ t : Fin T, p ⬝ᵥ ℓSeq t) '' relaxC) ≤
        C.inf' hC (fun c => ∑ t : Fin T, c ⬝ᵥ ℓSeq t) := by
    rw [Finset.le_inf'_iff]
    intro c hc
    exact csInf_le hbdd ⟨c, hsub hc, rfl⟩
  have h1 := expectedAlphaRegret_le_of_metarounding hC hA xSeq ℓSeq hx hℓ
  have h2 :
      α * sInf ((fun p : Fin n → ℝ => ∑ t : Fin T, p ⬝ᵥ ℓSeq t) '' relaxC) ≤
        α * C.inf' hC (fun c => ∑ t : Fin T, c ⬝ᵥ ℓSeq t) :=
    mul_le_mul_of_nonneg_left hinf hα
  linarith

/-! ### General-Norm Strong Convexity, Smoothness, and Weighted Norms -/

/-- `η`-strong convexity of `f` on `S` with respect to norm `N` and gradient map `gradf`
(`main.tex:468–475`). -/
@[expose]
public def IsStronglyConvexWrt {n : ℕ} (S : Set (Fin n → ℝ)) (N : (Fin n → ℝ) → ℝ)
    (η : ℝ) (f : (Fin n → ℝ) → ℝ) (gradf : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x + (y - x) ⬝ᵥ gradf x + (η / 2) * N (y - x) ^ 2 ≤ f y

/-- `ζ`-smoothness of `f` on `S` with respect to norm `N` and gradient map `gradf`
(`main.tex:476–483`). -/
@[expose]
public def IsSmoothWrt {n : ℕ} (S : Set (Fin n → ℝ)) (N : (Fin n → ℝ) → ℝ)
    (ζ : ℝ) (f : (Fin n → ℝ) → ℝ) (gradf : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f y ≤ f x + (y - x) ⬝ᵥ gradf x + (ζ / 2) * N (y - x) ^ 2

/-- The $\ell_1$-norm $\|v\|_1 = \sum_{i=1}^n |v_i|$ on `Fin n → ℝ`. -/
public def l1Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |v i|

/-- Explicit sum formula for `l1Norm`. -/
public theorem l1Norm_eq_sum {n : ℕ} (v : Fin n → ℝ) :
    l1Norm v = ∑ i : Fin n, |v i| := by
  rfl

/-- The $\ell_\infty$-norm $\|v\|_\infty = \max_i |v_i|$ on `Fin n → ℝ` (equal to Mathlib's
ambient `Pi` norm). -/
public abbrev lInfNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖v‖

/-- Equivalence of `lInfNorm` with the ambient `Pi` norm `‖v‖`. -/
public theorem lInfNorm_eq_norm {n : ℕ} (v : Fin n → ℝ) : lInfNorm v = ‖v‖ := by
  rfl

/-- The $x$-weighted $\ell_1$-norm $\|v\|_{1,x} = \sum_{i=1}^n x_i |v_i|$ on `Fin n → ℝ`. -/
public def weightedL1Norm {n : ℕ} (x v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * |v i|

/-- Explicit sum formula for `weightedL1Norm`. -/
public theorem weightedL1Norm_eq_sum {n : ℕ} (x v : Fin n → ℝ) :
    weightedL1Norm x v = ∑ i : Fin n, x i * |v i| := by
  rfl

/-- The dual $1/x$-weighted $\ell_\infty$-norm $\|v\|_{\infty,1/x} = \max_i |v_i| / x_i$ on
`Fin n → ℝ` (defined as `0` when `n = 0`). -/
public noncomputable def weightedLInfNorm {n : ℕ} (x v : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => |v i| / x i)
  else 0

/-- Nonnegativity of `l1Norm`. -/
public theorem l1Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Nonnegativity of `weightedL1Norm` for nonnegative weights `x`. -/
public theorem weightedL1Norm_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (v : Fin n → ℝ) : 0 ≤ weightedL1Norm x v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (abs_nonneg _)

/-- Nonnegativity of `weightedLInfNorm` for positive weights `x`. -/
public theorem weightedLInfNorm_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (v : Fin n → ℝ) : 0 ≤ weightedLInfNorm x v := by
  unfold weightedLInfNorm
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (div_nonneg (abs_nonneg _) (le_of_lt (hx i)))
      (Finset.le_sup' (f := fun j => |v j| / x j) hi)
  · exact le_rfl

/-- Coordinate bound for `weightedLInfNorm`. -/
public theorem abs_div_le_weightedLInfNorm {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    |v i| / x i ≤ weightedLInfNorm x v := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [weightedLInfNorm, hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j => |v j| / x j) (Finset.mem_univ i)

/-- Hölder inequality $u \cdot v \le \|u\|_1 \|v\|_\infty$. -/
public theorem dotProduct_le_l1Norm_mul_lInfNorm {n : ℕ} (u v : Fin n → ℝ) :
    u ⬝ᵥ v ≤ l1Norm u * lInfNorm v := by
  calc
    u ⬝ᵥ v = ∑ i, u i * v i := rfl
    _ ≤ ∑ i, |u i| * |v i| :=
      Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
    _ ≤ ∑ i, |u i| * ‖v‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = l1Norm u * lInfNorm v := (Finset.sum_mul _ _ _).symm

/-- Weighted Hölder inequality $u \cdot v \le \|u\|_{1,x} \|v\|_{\infty,1/x}$ for positive `x`. -/
public theorem dotProduct_le_weightedL1Norm_mul_weightedLInfNorm {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (u v : Fin n → ℝ) :
    u ⬝ᵥ v ≤ weightedL1Norm x u * weightedLInfNorm x v := by
  calc
    u ⬝ᵥ v = ∑ i, u i * v i := rfl
    _ ≤ ∑ i, |u i| * |v i| :=
      Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
    _ = ∑ i, (x i * |u i|) * (|v i| / x i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxi : x i ≠ 0 := ne_of_gt (hx i)
      field_simp [hxi]
    _ ≤ ∑ i, (x i * |u i|) * weightedLInfNorm x v :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (abs_div_le_weightedLInfNorm x v i)
          (mul_nonneg (le_of_lt (hx i)) (abs_nonneg _))
    _ = weightedL1Norm x u * weightedLInfNorm x v := (Finset.sum_mul _ _ _).symm

/-! ### Fenchel Conjugate and Subdifferential (Definition 3, Reusing `TauCeti`) -/

/-- Definition 3 (`main.tex:487–494`): Fenchel conjugate $f^\star(\theta) =
\sup_\mu (\mu \cdot \theta - f(\mu))$, instantiated directly from `TauCeti.fenchelConjugate`. -/
public noncomputable abbrev fenchelConj {ι : Type*} [Fintype ι] (f : (ι → ℝ) → EReal) :
    (ι → ℝ) → EReal :=
  TauCeti.fenchelConjugate (dotProductBilin ι) f

/-- Convex subdifferential $\partial f(x)$ with respect to the dot product, instantiated directly
from `TauCeti.subdifferential`. -/
public abbrev fenchelSubdiff {ι : Type*} [Fintype ι] (f : (ι → ℝ) → EReal) :
    (ι → ℝ) → Set (ι → ℝ) :=
  TauCeti.subdifferential (dotProductBilin ι) f

/-- Fenchel-Young equality characterization of `fenchelSubdiff`. -/
public theorem mem_fenchelSubdiff_iff_add_fenchelConj_eq {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → EReal} {x y : ι → ℝ} :
    y ∈ fenchelSubdiff f x ↔ f x + fenchelConj f y = ((x ⬝ᵥ y : ℝ) : EReal) := by
  simpa [dotProductBilin_apply] using
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (dotProductBilin ι)
      (f := f) (x := x) (y := y))

/-- Coordinate maximum function $J(\theta) = \max_{i} \theta_i$ as an extended-real function
(`main.tex:498, 941`). -/
public noncomputable def maxFunc {ι : Type*} [Fintype ι] [Nonempty ι] (θ : ι → ℝ) : EReal :=
  ((Finset.univ.sup' Finset.univ_nonempty θ : ℝ) : EReal)

/-- Formula for `maxFunc` as a coerced `Finset.sup'`. -/
public theorem maxFunc_eq_coe_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (θ : ι → ℝ) :
    maxFunc θ = ((Finset.univ.sup' Finset.univ_nonempty θ : ℝ) : EReal) := by
  rfl

/-! ### Primal, Dual, Bounded Dual, and Entropy-Regularized Problems -/

/-- Feasibility for Problem (`eq:main-primal`, `main.tex:703–712`). -/
@[expose]
public def IsPrimalFeasible {n : ℕ} (C : Finset (Fin n → ℝ)) (x : Fin n → ℝ)
    (β : ℝ) (lam : C → ℝ) : Prop :=
  lam ∈ probSimplex C ∧ ∀ i : Fin n, expectedComb C lam i ≤ β * x i

/-- Optimality for Problem (`eq:main-primal`, `main.tex:703–712`). -/
@[expose]
public def IsPrimalOptimal {n : ℕ} (C : Finset (Fin n → ℝ)) (x : Fin n → ℝ)
    (β : ℝ) (lam : C → ℝ) : Prop :=
  IsPrimalFeasible C x β lam ∧ ∀ β' lam', IsPrimalFeasible C x β' lam' → β ≤ β'

/-- Feasibility for Problem (`eq:main-dual`, `main.tex:715–726`). -/
@[expose]
public def IsDualFeasible {n : ℕ} (C : Finset (Fin n → ℝ)) (x : Fin n → ℝ)
    (γ : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  (∀ c ∈ C, γ ≤ ℓ ⬝ᵥ c) ∧ ℓ ⬝ᵥ x = 1 ∧ ∀ i : Fin n, 0 ≤ ℓ i

/-- Optimality for Problem (`eq:main-dual`, `main.tex:715–726`). -/
@[expose]
public def IsDualOptimal {n : ℕ} (C : Finset (Fin n → ℝ)) (x : Fin n → ℝ)
    (γ : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  IsDualFeasible C x γ ℓ ∧ ∀ γ' ℓ', IsDualFeasible C x γ' ℓ' → γ' ≤ γ

/-- The dual coordinate bound $M := \max \{ 1 / x_i \mid x_i \neq 0, i \in [n] \}$ from
Proposition 1 (`main.tex:766`). Returns `0` when `x = 0`. -/
public noncomputable def dualBoundM {n : ℕ} (x : Fin n → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).Nonempty then
    (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).sup' h (fun i => 1 / x i)
  else 0

/-- For any nonzero coordinate `x i`, we have `1 / x i ≤ dualBoundM x`. -/
public theorem one_div_le_dualBoundM {n : ℕ} {x : Fin n → ℝ} {i : Fin n} (hi : x i ≠ 0) :
    1 / x i ≤ dualBoundM x := by
  classical
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0) := by simp [hi]
  have hne : (Finset.univ.filter (fun j : Fin n => x j ≠ 0)).Nonempty := ⟨i, hmem⟩
  simp only [dualBoundM, hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j => 1 / x j) hmem

/-- When `x` has at least one positive coordinate, `0 < dualBoundM x`. -/
public theorem dualBoundM_pos {n : ℕ} {x : Fin n → ℝ} {i : Fin n} (hi : 0 < x i) :
    0 < dualBoundM x :=
  lt_of_lt_of_le (div_pos one_pos hi) (one_div_le_dualBoundM (ne_of_gt hi))

/-- When `x` is nonnegative, `0 ≤ dualBoundM x`. -/
public theorem dualBoundM_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ dualBoundM x := by
  classical
  by_cases hne : (Finset.univ.filter (fun j : Fin n => x j ≠ 0)).Nonempty
  · obtain ⟨i, hi⟩ := hne
    have hpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm (Finset.mem_filter.1 hi).2)
    exact le_of_lt (dualBoundM_pos hpos)
  · simp [dualBoundM, hne]

/-- Upper bound `dualBoundM x ≤ r` when every nonzero entry satisfies `1 / x i ≤ r`. -/
public theorem dualBoundM_le_of_forall {n : ℕ} {x : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, x i ≠ 0 → 1 / x i ≤ r) : dualBoundM x ≤ r := by
  classical
  unfold dualBoundM
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro i hi
    exact h i (Finset.mem_filter.1 hi).2
  · exact hr

/-- Comparison `weightedLInfNorm x v ≤ dualBoundM x * lInfNorm v` for positive `x`. -/
public theorem weightedLInfNorm_le_dualBoundM_mul_lInfNorm {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) :
    weightedLInfNorm x v ≤ dualBoundM x * lInfNorm v := by
  unfold weightedLInfNorm
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro i _
    have h1 : |v i| / x i = (1 / x i) * |v i| := by ring
    rw [h1]
    exact mul_le_mul (one_div_le_dualBoundM (ne_of_gt (hx i))) (norm_le_pi_norm v i)
      (abs_nonneg _) (le_of_lt (dualBoundM_pos (hx i)))
  · exact mul_nonneg (dualBoundM_nonneg fun i => le_of_lt (hx i)) (norm_nonneg v)

/-- Comparison `l1Norm v ≤ dualBoundM x * weightedL1Norm x v` for positive `x`. -/
public theorem l1Norm_le_dualBoundM_mul_weightedL1Norm {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) :
    l1Norm v ≤ dualBoundM x * weightedL1Norm x v := by
  rw [weightedL1Norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 1 ≤ dualBoundM x * x i := by
    have := one_div_le_dualBoundM (ne_of_gt (hx i))
    have := (div_le_iff₀ (hx i)).1 this
    linarith
  calc
    |v i| = 1 * |v i| := (one_mul _).symm
    _ ≤ (dualBoundM x * x i) * |v i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = dualBoundM x * (x i * |v i|) := by ring

/-- Bounded dual domain $\mathcal{L} := \{ \ell \in [0, M]^n \mid \ell \cdot x = 1 \}$
(`main.tex:865`). -/
@[expose]
public def lossSet {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {ℓ | (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ dualBoundM x) ∧ ℓ ⬝ᵥ x = 1}

/-- Relative-entropy regularizer $\Delta(\ell) = \sum_{i=1}^n \ell_i x_i
\ln \frac{\ell_i x_i}{1/n}$ (`main.tex:908–914`), using `0 * log 0 = 0`. -/
public noncomputable def klReg {n : ℕ} (x ℓ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ℓ i * x i) * Real.log ((ℓ i * x i) / (1 / (n : ℝ)))

/-- Explicit sum formula for `klReg`. -/
public theorem klReg_eq_sum {n : ℕ} (x ℓ : Fin n → ℝ) :
    klReg x ℓ = ∑ i : Fin n, (ℓ i * x i) * Real.log ((ℓ i * x i) / (1 / (n : ℝ))) := by
  rfl

/-- Regularized dual objective $H(\ell) = I_{\mathcal{L}}(\ell) + \frac{1}{\eta} \Delta(\ell)$
(`main.tex:943`). -/
public noncomputable def regFunc {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ℓ : Fin n → ℝ) : EReal :=
  barrierFn (lossSet x) ℓ + (((1 / η) * klReg x ℓ : ℝ) : EReal)

/-- Explicit formula for `regFunc`. -/
public theorem regFunc_eq {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ℓ : Fin n → ℝ) :
    regFunc x η ℓ = barrierFn (lossSet x) ℓ + (((1 / η) * klReg x ℓ : ℝ) : EReal) := by
  rfl

/-- `regFunc x η ℓ = ((1 / η) * klReg x ℓ : EReal)` for `ℓ ∈ lossSet x`. -/
@[simp]
public theorem regFunc_of_mem {n : ℕ} {x : Fin n → ℝ} {η : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ lossSet x) :
    regFunc x η ℓ = (((1 / η) * klReg x ℓ : ℝ) : EReal) := by
  rw [regFunc_eq, barrierFn_of_mem hℓ, zero_add]

/-- `regFunc x η ℓ = ⊤` for `ℓ ∉ lossSet x`. -/
@[simp]
public theorem regFunc_of_notMem {n : ℕ} {x : Fin n → ℝ} {η : ℝ} {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∉ lossSet x) :
    regFunc x η ℓ = ⊤ := by
  rw [regFunc_eq, barrierFn_of_notMem hℓ, EReal.top_add_coe]

/-- `regFunc x η ℓ` is never `⊥`. -/
@[simp]
public theorem regFunc_ne_bot {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ℓ : Fin n → ℝ) :
    regFunc x η ℓ ≠ ⊥ := by
  by_cases hℓ : ℓ ∈ lossSet x
  · rw [regFunc_of_mem hℓ]; exact EReal.coe_ne_bot _
  · rw [regFunc_of_notMem hℓ]; exact top_ne_bot

/-- Fenchel conjugate $H^\star(\theta)$ of the regularized dual objective (`main.tex:975`). -/
public noncomputable abbrev regFuncConj {n : ℕ} (x : Fin n → ℝ) (η : ℝ) : (Fin n → ℝ) → EReal :=
  fenchelConj (regFunc x η)

/-- Evaluation of `regFuncConj` as `fenchelConj (regFunc x η)`. -/
public theorem regFuncConj_eq_fenchelConj {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (θ : Fin n → ℝ) :
    regFuncConj x η θ = fenchelConj (regFunc x η) θ := by
  rfl

end Papers.arxiv_2310_12629
