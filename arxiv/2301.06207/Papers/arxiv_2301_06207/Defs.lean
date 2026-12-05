module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Walter, "The Binary Linearization
   Complexity of Pseudo-Boolean Functions", arXiv:2301.06207 (v3),
   https://arxiv.org/abs/2301.06207v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06207.PseudoBoolean
public import Mathlib.Data.ENat.Lattice

/-!
# Binary Linearizations, Function Families, and Foundational Complexity Results

This module formalizes Section 1 and the foundational results of Section 2 of Matthias Walter,
*The Binary Linearization Complexity of Pseudo-Boolean Functions* (`arXiv:2301.06207v3`):

1. **Pseudo-Boolean functions, affine functions, and linearizations (`\eqref{eq_linearization}`)**:
   - Canonical representation of pseudo-Boolean functions
     $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ over a finite variable index type $\iota$
     (including $\iota = \mathrm{Fin}\,n$).
   - Affine pseudo-Boolean functions $x \mapsto a^{\intercal} x + \beta$ (`affineFn`, `IsAffine`).
   - Linearizations of size $k$ with respect to a function family $\mathcal{G}$ (`Linearization`,
     `HasLinearizationOfSize`) and linearization complexity $\mathrm{lc}_{\mathcal{G}}(f)$
     valued in $\mathbb{N}_\infty$ (`linComplexity`) and $\mathbb{N}$ (`linComplexityNat`).
2. **Boolean function families $\mathcal{B}$, $\mathcal{C}$, $\mathcal{M}$ and IP formulations**:
   - All Boolean functions $\mathcal{B}$ (`booleanFamily`), potentially complemented variable
     products $g_{I,J}(x) = \prod_{i \in I} x_i \prod_{j \in J} (1 - x_j)$ in $\mathcal{C}$
     (`complementProduct`, `complementProductFamily`, `\eqref{eq_complement_products}`), and
     monomials $g_{I,\varnothing}(x) = \prod_{i \in I} x_i$ in $\mathcal{M}$ (`monomialFn`,
     `monomialFamily`), with $\mathcal{M} \subseteq \mathcal{C} \subseteq \mathcal{B}$.
   - General no-good IP constraints (`SatisfiesNoGood`, `\eqref{eq_no_good}`) and exactness
     characterization `satisfiesNoGood_toReal_iff`.
   - Fortet's perfect IP formulation for $g_{I,J} \in \mathcal{C}$ (`SatisfiesFortet`,
     `\eqref{eq_complement_linearization}`) and exactness characterizations
     `satisfiesFortet_toReal_iff` and `satisfiesFortet_toReal_iff_of_nonempty`.
3. **Nonlinear part $\widetilde{f}$ and Propositions 1–4**:
   - Nonlinear part $\widetilde{f}(x) = f(x) - f(\mathbb{O}) - \sum_i (f(\mathbbm{e}^i) -
     f(\mathbb{O})) x_i$ (`nonlinearPart`).
   - **Proposition 1**: $\widetilde{f}(\mathbb{O}) = 0$,
     $\widetilde{f}(\mathbbm{e}^i) = 0$, and $\mathrm{lc}_{\mathcal{G}}(\widetilde{f}) =
     \mathrm{lc}_{\mathcal{G}}(f)$ (`thm_nonlinear_part`).
   - **Proposition 2**: $\mathrm{lc}_{\mathcal{G}}(f) = 0 \iff
     f \text{ is affine}$, and $\mathrm{lc}_{\mathcal{G}}(\widetilde{f}) = 0 \iff
     \widetilde{f} = 0$, bridged with `Optimization.PseudoBoolean.IsAffinePoly`
     (`thm_zero_affine`, `isAffine_iff_nonlinearPart_eq_zero`,
     `isAffine_iff_isAffinePoly_mobiusCoeff`).
   - **Proposition 3**: for $\mathcal{G}' \subseteq \mathcal{G}$,
     $\mathrm{lc}_{\mathcal{G}'}(f) \ge \mathrm{lc}_{\mathcal{G}}(f)$ (`thm_monotone`).
   - **Proposition 4 upper-bound component**: Lagrange characteristic
     polynomial expansion and the universal upper bound
     $\mathrm{lc}_{\mathcal{M}}(f) \le 2^n - n - 1$ (`lagrangeCubeExpansion`, `thm_trivial_upper`;
     see `BasicResults.lean` for the full combined statement `thm_lc_monomials`).
-/

@[expose] public section

namespace Papers.arxiv_2301_06207

open scoped BigOperators
open Optimization.PseudoBoolean

/-! ### Section 1: Pseudo-Boolean Functions, Affine Functions, and Linearizations -/

section LinearizationDefs

/-- The zero vertex $\mathbb{O} \in \{0, 1\}^\iota$, i.e., `fun _ ↦ false`. -/
def zeroVec (ι : Type*) : ι → Bool := fun _ ↦ false

@[simp]
lemma zeroVec_apply {ι : Type*} (i : ι) : zeroVec ι i = false := rfl

@[simp]
lemma toReal_zeroVec_apply {ι : Type*} (i : ι) : (zeroVec ι i).toReal = 0 := rfl

/-- The affine pseudo-Boolean function $x \mapsto a^{\intercal} x + \beta =
\sum_{i \in \iota} a_i x_i + \beta$ on $\{0, 1\}^\iota$. -/
def affineFn {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) (x : ι → Bool) : ℝ :=
  (∑ i : ι, a i * (x i).toReal) + β

/-- Definitional unfolding of `affineFn`. -/
lemma affineFn_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) (x : ι → Bool) :
    affineFn a β x = (∑ i : ι, a i * (x i).toReal) + β := rfl

@[simp]
lemma affineFn_zeroVec {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) :
    affineFn a β (zeroVec ι) = β := by
  simp [affineFn]

@[simp]
lemma affineFn_unitExp {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (β : ℝ) (i : ι) :
    affineFn a β (unitExp i) = a i + β := by
  unfold affineFn
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [unitExp_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

lemma affineFn_add {ι : Type*} [Fintype ι] (a₁ a₂ : ι → ℝ) (β₁ β₂ : ℝ) (x : ι → Bool) :
    affineFn (a₁ + a₂) (β₁ + β₂) x = affineFn a₁ β₁ x + affineFn a₂ β₂ x := by
  unfold affineFn
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma affineFn_neg {ι : Type*} [Fintype ι] (a : ι → ℝ) (β : ℝ) (x : ι → Bool) :
    affineFn (-a) (-β) x = -affineFn a β x := by
  unfold affineFn
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

@[simp]
lemma affineFn_zero {ι : Type*} [Fintype ι] (x : ι → Bool) :
    affineFn (0 : ι → ℝ) 0 x = 0 := by
  simp [affineFn]

/-- A pseudo-Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is affine if there
exist $a : \iota \to \mathbb{R}$ and $\beta \in \mathbb{R}$ such that
$f(x) = a^{\intercal} x + \beta$ for all $x \in \{0, 1\}^\iota$. -/
def IsAffine {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) : Prop :=
  ∃ (a : ι → ℝ) (β : ℝ), ∀ x : ι → Bool, f x = affineFn a β x

/-- A linearization of $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of size $k$ with respect to
a family $\mathcal{G} \subseteq ((\iota \to \mathrm{Bool}) \to \mathbb{R})$, representing Equation
`\eqref{eq_linearization}`:
$$f(x) = a^{\intercal} x + \beta + \sum_{i=1}^k b_i g_i(x) \qquad \forall x \in \{0, 1\}^\iota$$
with $g_i \in \mathcal{G}$ for all $i$. -/
structure Linearization {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) (k : ℕ) where
  /-- Linear coefficients $a \in \mathbb{R}^\iota$. -/
  a : ι → ℝ
  /-- Constant offset $\beta \in \mathbb{R}$. -/
  β : ℝ
  /-- Auxiliary function weights $b \in \mathbb{R}^k$. -/
  b : Fin k → ℝ
  /-- Auxiliary functions $g_1, \dots, g_k : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
  g : Fin k → (ι → Bool) → ℝ
  /-- Membership $g_i \in \mathcal{G}$ for all $i \in \{1, \dots, k\}$. -/
  g_mem : ∀ i : Fin k, g i ∈ G
  /-- Pointwise identity $f(x) = a^{\intercal} x + \beta + \sum_{i=1}^k b_i g_i(x)$ on
  $\{0, 1\}^\iota$. -/
  eq_linearization : ∀ x : ι → Bool, f x = affineFn a β x + ∑ i : Fin k, b i * g i x

/-- Proposition that $f$ admits a linearization of size $k$ with respect to $\mathcal{G}$. -/
def HasLinearizationOfSize {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) (k : ℕ) : Prop :=
  Nonempty (Linearization G f k)

lemma hasLinearizationOfSize_iff {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) (k : ℕ) :
    HasLinearizationOfSize G f k ↔
      ∃ (a : ι → ℝ) (β : ℝ) (b : Fin k → ℝ) (g : Fin k → (ι → Bool) → ℝ),
        (∀ i : Fin k, g i ∈ G) ∧
          ∀ x : ι → Bool, f x = affineFn a β x + ∑ i : Fin k, b i * g i x := by
  constructor
  · rintro ⟨L⟩
    exact ⟨L.a, L.β, L.b, L.g, L.g_mem, L.eq_linearization⟩
  · rintro ⟨a, β, b, g, hg, heq⟩
    exact ⟨⟨a, β, b, g, hg, heq⟩⟩

lemma hasLinearizationOfSize_zero_iff {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    HasLinearizationOfSize G f 0 ↔ IsAffine f := by
  rw [hasLinearizationOfSize_iff, IsAffine]
  constructor
  · rintro ⟨a, β, _, _, _, heq⟩
    exact ⟨a, β, fun x ↦ by simpa using heq x⟩
  · rintro ⟨a, β, heq⟩
    exact ⟨a, β, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun x ↦ by simpa using heq x⟩

/-- Natural-number valued linearization complexity $\mathrm{lc}_{\mathcal{G}}(f) \in
\mathbb{N}$, defined as $\inf \{k \in \mathbb{N} \mid \text{HasLinearizationOfSize } \mathcal{G}\;
f\;k\}$. -/
noncomputable def linComplexityNat {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) : ℕ :=
  sInf {k : ℕ | HasLinearizationOfSize G f k}

/-- The linearization complexity $\mathrm{lc}_{\mathcal{G}}(f) \in \mathbb{N}_\infty$,
defined as the minimum size $k$ of a linearization of $f$ with respect to $\mathcal{G}$ (and $\top$
if no linearization exists). -/
noncomputable def linComplexity {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | HasLinearizationOfSize G f k})

/-- Definitional unfolding of `linComplexityNat`. -/
lemma linComplexityNat_def {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    linComplexityNat G f = sInf {k : ℕ | HasLinearizationOfSize G f k} := rfl

/-- Definitional unfolding of `linComplexity`. -/
lemma linComplexity_def {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    linComplexity G f =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | HasLinearizationOfSize G f k}) := rfl

lemma linComplexity_le_of_hasLinearizationOfSize {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (h : HasLinearizationOfSize G f k) :
    linComplexity G f ≤ (k : ℕ∞) :=
  sInf_le ⟨k, h, rfl⟩

lemma linComplexityNat_le_of_hasLinearizationOfSize {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (h : HasLinearizationOfSize G f k) :
    linComplexityNat G f ≤ k :=
  Nat.sInf_le h

lemma hasLinearizationOfSize_linComplexityNat {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (h : HasLinearizationOfSize G f k) :
    HasLinearizationOfSize G f (linComplexityNat G f) :=
  Nat.sInf_mem (s := {m : ℕ | HasLinearizationOfSize G f m}) ⟨k, h⟩

lemma le_linComplexityNat_iff {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {m k₀ : ℕ}
    (h₀ : HasLinearizationOfSize G f k₀) :
    m ≤ linComplexityNat G f ↔ ∀ k : ℕ, HasLinearizationOfSize G f k → m ≤ k := by
  constructor
  · intro hm k hk
    exact hm.trans (linComplexityNat_le_of_hasLinearizationOfSize hk)
  · intro h
    exact h (linComplexityNat G f) (hasLinearizationOfSize_linComplexityNat h₀)

lemma le_linComplexity_iff {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {m : ℕ} :
    (m : ℕ∞) ≤ linComplexity G f ↔ ∀ k : ℕ, HasLinearizationOfSize G f k → m ≤ k := by
  unfold linComplexity
  rw [le_sInf_iff]
  constructor
  · intro h k hk
    exact Nat.cast_le.mp (h (k : ℕ∞) ⟨k, hk, rfl⟩)
  · rintro h _ ⟨k, hk, rfl⟩
    exact Nat.cast_le.mpr (h k hk)

lemma coe_linComplexityNat_eq_of_hasLinearizationOfSize {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (h : HasLinearizationOfSize G f k) :
    (linComplexityNat G f : ℕ∞) = linComplexity G f := by
  refine le_antisymm ?_ ?_
  · rw [le_linComplexity_iff]
    intro m hm
    exact linComplexityNat_le_of_hasLinearizationOfSize hm
  · exact linComplexity_le_of_hasLinearizationOfSize (hasLinearizationOfSize_linComplexityNat h)

lemma linComplexity_ne_top_of_hasLinearizationOfSize {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (h : HasLinearizationOfSize G f k) :
    linComplexity G f ≠ ⊤ := by
  rw [← coe_linComplexityNat_eq_of_hasLinearizationOfSize h]
  exact ENat.natCast_ne_top _

lemma hasLinearizationOfSize_of_linComplexity_eq_coe {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (h : linComplexity G f = (k : ℕ∞)) :
    HasLinearizationOfSize G f k := by
  have hne : {m : ℕ | HasLinearizationOfSize G f m}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : linComplexity G f = ⊤ := by
      unfold linComplexity
      rw [hemp, Set.image_empty, sInf_empty]
    rw [htop] at h
    exact ENat.natCast_ne_top k h.symm
  rcases hne with ⟨m, hm⟩
  have hcoe := coe_linComplexityNat_eq_of_hasLinearizationOfSize hm
  have heq : linComplexityNat G f = k := Nat.cast_injective (hcoe.trans h)
  rw [← heq]
  exact hasLinearizationOfSize_linComplexityNat hm

end LinearizationDefs

/-! ### Boolean Function Families $\mathcal{B}$, $\mathcal{C}$, $\mathcal{M}$ and IP Formulations -/

section FamiliesAndFormulations

/-- A pseudo-Boolean function $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is Boolean-valued if
$g(x) \in \{0, 1\}$ for all $x \in \{0, 1\}^\iota$. -/
def IsBooleanValued {ι : Type*} (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x : ι → Bool, g x = 0 ∨ g x = 1

/-- The family $\mathcal{B}$ of all Boolean functions $g : \{0, 1\}^\iota \to \{0, 1\}$. -/
def booleanFamily (ι : Type*) : Set ((ι → Bool) → ℝ) :=
  {g | IsBooleanValued g}

@[simp]
lemma mem_booleanFamily_iff {ι : Type*} {g : (ι → Bool) → ℝ} :
    g ∈ booleanFamily ι ↔ ∀ x : ι → Bool, g x = 0 ∨ g x = 1 := Iff.rfl

/-- Product of potentially complemented variables (`\eqref{eq_complement_products}`):
$$g_{I,J}(x) \coloneqq \prod_{i \in I} x_i \cdot \prod_{j \in J} (1 - x_j).$$ -/
def complementProduct {ι : Type*} (I J : Finset ι) (x : ι → Bool) : ℝ :=
  (∏ i ∈ I, (x i).toReal) * (∏ j ∈ J, (1 - (x j).toReal))

/-- Definitional unfolding of `complementProduct`. -/
lemma complementProduct_def {ι : Type*} (I J : Finset ι) (x : ι → Bool) :
    complementProduct I J x =
      (∏ i ∈ I, (x i).toReal) * (∏ j ∈ J, (1 - (x j).toReal)) := rfl

/-- Explicit $\{0, 1\}$-indicator evaluation of $g_{I,J}(x)$ on the Boolean hypercube. -/
lemma complementProduct_eq_ite {ι : Type*} (I J : Finset ι) (x : ι → Bool) :
    complementProduct I J x =
      if (∀ i ∈ I, x i = true) ∧ (∀ j ∈ J, x j = false) then 1 else 0 := by
  unfold complementProduct
  split_ifs with h
  · rcases h with ⟨hI, hJ⟩
    have hpI : (∏ i ∈ I, (x i).toReal) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [hI i hi]
    have hpJ : (∏ j ∈ J, (1 - (x j).toReal)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [hJ j hj]
    rw [hpI, hpJ, mul_one]
  · rw [not_and_or] at h
    rcases h with hI | hJ
    · push Not at hI
      rcases hI with ⟨i, hi, hxi⟩
      have h0 : (∏ i' ∈ I, (x i').toReal) = 0 :=
        Finset.prod_eq_zero hi (by simp [Bool.eq_false_iff.mpr hxi])
      rw [h0, zero_mul]
    · push Not at hJ
      rcases hJ with ⟨j, hj, hxj⟩
      have h0 : (∏ j' ∈ J, (1 - (x j').toReal)) = 0 :=
        Finset.prod_eq_zero hj (by simp [Bool.eq_true_of_not_eq_false hxj])
      rw [h0, mul_zero]

lemma complementProduct_mem_booleanFamily {ι : Type*} (I J : Finset ι) :
    complementProduct I J ∈ booleanFamily ι := by
  intro x
  rw [complementProduct_eq_ite]
  split_ifs <;> simp

/-- The family $\mathcal{C} \subseteq \mathcal{B}$ of products of potentially complemented
variables $g_{I,J}$. -/
def complementProductFamily (ι : Type*) : Set ((ι → Bool) → ℝ) :=
  {g | ∃ I J : Finset ι, g = complementProduct I J}

@[simp]
lemma mem_complementProductFamily_iff {ι : Type*} {g : (ι → Bool) → ℝ} :
    g ∈ complementProductFamily ι ↔ ∃ I J : Finset ι, g = complementProduct I J := Iff.rfl

/-- The monomial function $g_{I,\varnothing}(x) = \prod_{i \in I} x_i$. -/
def monomialFn {ι : Type*} (I : Finset ι) (x : ι → Bool) : ℝ :=
  complementProduct I ∅ x

lemma monomialFn_def {ι : Type*} (I : Finset ι) (x : ι → Bool) :
    monomialFn I x = ∏ i ∈ I, (x i).toReal := by
  simp [monomialFn, complementProduct]

lemma monomialFn_eq_ite {ι : Type*} (I : Finset ι) (x : ι → Bool) :
    monomialFn I x = if ∀ i ∈ I, x i = true then 1 else 0 := by
  simpa [monomialFn] using complementProduct_eq_ite I ∅ x

/-- The family $\mathcal{M} \subseteq \mathcal{C}$ of monomials $g_{I,\varnothing}$. -/
def monomialFamily (ι : Type*) : Set ((ι → Bool) → ℝ) :=
  {g | ∃ I : Finset ι, g = monomialFn I}

@[simp]
lemma mem_monomialFamily_iff {ι : Type*} {g : (ι → Bool) → ℝ} :
    g ∈ monomialFamily ι ↔ ∃ I : Finset ι, g = monomialFn I := Iff.rfl

/-- Inclusion $\mathcal{M} \subseteq \mathcal{C}$. -/
lemma monomialFamily_subset_complementProductFamily {ι : Type*} :
    monomialFamily ι ⊆ complementProductFamily ι := by
  rintro _ ⟨I, rfl⟩
  exact ⟨I, ∅, rfl⟩

/-- Inclusion $\mathcal{C} \subseteq \mathcal{B}$. -/
lemma complementProductFamily_subset_booleanFamily {ι : Type*} :
    complementProductFamily ι ⊆ booleanFamily ι := by
  rintro _ ⟨I, J, rfl⟩
  exact complementProduct_mem_booleanFamily I J

/-- Inclusion $\mathcal{M} \subseteq \mathcal{B}$. -/
lemma monomialFamily_subset_booleanFamily {ι : Type*} :
    monomialFamily ι ⊆ booleanFamily ι :=
  monomialFamily_subset_complementProductFamily.trans complementProductFamily_subset_booleanFamily

/-- The coordinate-mismatch sum $\sum_{j : \bar{x}_j = 0} x_j + \sum_{j : \bar{x}_j = 1} (1 - x_j)$
appearing in the no-good constraints `\eqref{eq_no_good}`. -/
def hammingMismatchSum {ι : Type*} [Fintype ι] (xBar : ι → Bool) (x : ι → ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j ↦ xBar j = false), x j) +
    (∑ j ∈ Finset.univ.filter (fun j ↦ xBar j = true), (1 - x j))

lemma hammingMismatchSum_toReal_self {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hammingMismatchSum x (fun j ↦ (x j).toReal) = 0 := by
  unfold hammingMismatchSum
  have h1 : (∑ j ∈ Finset.univ.filter (fun j ↦ x j = false), (x j).toReal) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  have h2 : (∑ j ∈ Finset.univ.filter (fun j ↦ x j = true), (1 - (x j).toReal)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [h1, h2, add_zero]

lemma one_le_hammingMismatchSum_toReal_of_ne {ι : Type*} [Fintype ι]
    {xBar x : ι → Bool} (hne : x ≠ xBar) :
    1 ≤ hammingMismatchSum xBar (fun j ↦ (x j).toReal) := by
  classical
  have hex : ∃ j₀ : ι, x j₀ ≠ xBar j₀ := by
    by_contra! h
    exact hne (funext h)
  rcases hex with ⟨j₀, hj₀⟩
  unfold hammingMismatchSum
  have hnn0 : ∀ j ∈ Finset.univ.filter (fun j ↦ xBar j = false), (0 : ℝ) ≤ (x j).toReal :=
    fun j _ ↦ Bool.toReal_nonneg (x j)
  have hnn1 : ∀ j ∈ Finset.univ.filter (fun j ↦ xBar j = true), (0 : ℝ) ≤ 1 - (x j).toReal :=
    fun j _ ↦ sub_nonneg.mpr (Bool.toReal_le_one (x j))
  cases hxBar : xBar j₀
  · have hxj₀ : x j₀ = true := by
      cases hx : x j₀
      · exact False.elim (hj₀ (hx.trans hxBar.symm))
      · rfl
    have hmem : j₀ ∈ Finset.univ.filter (fun j ↦ xBar j = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hxBar⟩
    have hle1 : (x j₀).toReal ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ xBar j = false), (x j).toReal :=
      Finset.single_le_sum hnn0 hmem
    have hle2 : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ xBar j = true), (1 - (x j).toReal) :=
      Finset.sum_nonneg hnn1
    simp only [hxj₀, Bool.toReal_true] at hle1
    linarith
  · have hxj₀ : x j₀ = false := by
      cases hx : x j₀
      · rfl
      · exact False.elim (hj₀ (hx.trans hxBar.symm))
    have hmem : j₀ ∈ Finset.univ.filter (fun j ↦ xBar j = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hxBar⟩
    have hle1 : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ xBar j = false), (x j).toReal :=
      Finset.sum_nonneg hnn0
    have hle2 : 1 - (x j₀).toReal ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ xBar j = true), (1 - (x j).toReal) :=
      Finset.single_le_sum hnn1 hmem
    simp only [hxj₀, Bool.toReal_false, sub_zero] at hle2
    linarith

/-- The $2^n$ no-good constraints `\eqref{eq_no_good}` linking an auxiliary variable $y$ to a
Boolean function $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$:
$$\begin{aligned}
  \sum_{j : \bar{x}_j = 0} x_j + \sum_{j : \bar{x}_j = 1} (1 - x_j) + y &\ge 1
    \quad \forall \bar{x} \in \{0,1\}^\iota : g(\bar{x}) = 1, \\
  \sum_{j : \bar{x}_j = 0} x_j + \sum_{j : \bar{x}_j = 1} (1 - x_j) + (1 - y) &\ge 1
    \quad \forall \bar{x} \in \{0,1\}^\iota : g(\bar{x}) = 0.
\end{aligned}$$ -/
def SatisfiesNoGood {ι : Type*} [Fintype ι]
    (g : (ι → Bool) → ℝ) (x : ι → ℝ) (y : ℝ) : Prop :=
  (∀ xBar : ι → Bool, g xBar = 1 → 1 ≤ hammingMismatchSum xBar x + y) ∧
    (∀ xBar : ι → Bool, g xBar = 0 → 1 ≤ hammingMismatchSum xBar x + (1 - y))

/-- Exactness of the no-good IP constraints `\eqref{eq_no_good}`: for any Boolean function
$g \in \mathcal{B}$, binary vector $x \in \{0, 1\}^\iota$, and $y \in [0, 1]$, `SatisfiesNoGood`
holds if and only if $y = g(x)$. -/
theorem satisfiesNoGood_toReal_iff {ι : Type*} [Fintype ι]
    {g : (ι → Bool) → ℝ} (hg : g ∈ booleanFamily ι)
    (x : ι → Bool) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    SatisfiesNoGood g (fun j ↦ (x j).toReal) y ↔ y = g x := by
  constructor
  · rintro ⟨h1, h0⟩
    rcases hg x with hgx0 | hgx1
    · have h := h0 x hgx0
      rw [hammingMismatchSum_toReal_self, zero_add] at h
      linarith
    · have h := h1 x hgx1
      rw [hammingMismatchSum_toReal_self, zero_add] at h
      linarith
  · rintro rfl
    rcases hg x with hgx0 | hgx1
    · refine ⟨fun xBar hxBar1 ↦ ?_, fun xBar hxBar0 ↦ ?_⟩
      · have hne : x ≠ xBar := by
          rintro rfl
          linarith
        have hm := one_le_hammingMismatchSum_toReal_of_ne hne
        linarith
      · by_cases hne : x = xBar
        · subst hne
          rw [hammingMismatchSum_toReal_self, hgx0]
          norm_num
        · have hm := one_le_hammingMismatchSum_toReal_of_ne hne
          linarith
    · refine ⟨fun xBar hxBar1 ↦ ?_, fun xBar hxBar0 ↦ ?_⟩
      · by_cases hne : x = xBar
        · subst hne
          rw [hammingMismatchSum_toReal_self, hgx1]
          norm_num
        · have hm := one_le_hammingMismatchSum_toReal_of_ne hne
          linarith
      · have hne : x ≠ xBar := by
          rintro rfl
          linarith
        have hm := one_le_hammingMismatchSum_toReal_of_ne hne
        linarith

/-- Binary-$y$ form of `\eqref{eq_no_good}`: for $g \in \mathcal{B}$,
$x \in \{0, 1\}^\iota$, and $y \in \{0, 1\}$, `SatisfiesNoGood` holds iff $y = g(x)$. -/
theorem satisfiesNoGood_toReal_iff_of_bool {ι : Type*} [Fintype ι]
    {g : (ι → Bool) → ℝ} (hg : g ∈ booleanFamily ι)
    (x : ι → Bool) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    SatisfiesNoGood g (fun j ↦ (x j).toReal) y ↔ y = g x := by
  rcases hy with rfl | rfl
  · exact satisfiesNoGood_toReal_iff hg x le_rfl zero_le_one
  · exact satisfiesNoGood_toReal_iff hg x zero_le_one le_rfl

/-- The no-good formulation `\eqref{eq_no_good}` for a Boolean function $g \in \mathcal{B}$ on
$\{0, 1\}^\iota$ consists of $2^{|\iota|}$ linear inequalities. -/
theorem card_noGood_inequalities {ι : Type*} [Fintype ι]
    {g : (ι → Bool) → ℝ} (hg : g ∈ booleanFamily ι) :
    (by classical exact (Finset.univ.filter (fun xBar ↦ g xBar = 1)).card +
      (Finset.univ.filter (fun xBar ↦ g xBar = 0)).card) = 2 ^ Fintype.card ι := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun xBar : ι → Bool ↦ g xBar = 1))
      (Finset.univ.filter (fun xBar : ι → Bool ↦ g xBar = 0)) := by
    rw [Finset.disjoint_left]
    intro xBar h1 h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
    linarith
  have hunion :
      Finset.univ.filter (fun xBar : ι → Bool ↦ g xBar = 1) ∪
        Finset.univ.filter (fun xBar : ι → Bool ↦ g xBar = 0) = Finset.univ := by
    ext xBar
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hg xBar).symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool]

/-- Fortet's linear inequalities `\eqref{eq_complement_linearization}` for a complemented product
$g_{I,J} \in \mathcal{C}$:
$$y \le x_i \;(\forall i \in I), \quad y \le 1 - x_j \;(\forall j \in J), \quad
  1 - y \le \sum_{i \in I} (1 - x_i) + \sum_{j \in J} x_j, \quad y \ge 0.$$ -/
def SatisfiesFortet {ι : Type*} (I J : Finset ι) (x : ι → ℝ) (y : ℝ) : Prop :=
  (∀ i ∈ I, y ≤ x i) ∧
    (∀ j ∈ J, y ≤ 1 - x j) ∧
    (1 - y ≤ (∑ i ∈ I, (1 - x i)) + (∑ j ∈ J, x j)) ∧
    0 ≤ y

/-- Exactness of Fortet's IP formulation `\eqref{eq_complement_linearization}`: for every binary
point $x \in \{0, 1\}^\iota$ and scalar $y \le 1$, `SatisfiesFortet` holds if and only if
$y = g_{I,J}(x)$. -/
theorem satisfiesFortet_toReal_iff {ι : Type*} (I J : Finset ι) (x : ι → Bool)
    {y : ℝ} (hy1 : y ≤ 1) :
    SatisfiesFortet I J (fun i ↦ (x i).toReal) y ↔ y = complementProduct I J x := by
  rw [complementProduct_eq_ite]
  unfold SatisfiesFortet
  split_ifs with h
  · rcases h with ⟨hI, hJ⟩
    have hsumI : (∑ i ∈ I, (1 - (x i).toReal)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hI i hi]
    have hsumJ : (∑ j ∈ J, (x j).toReal) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hJ j hj]
    constructor
    · rintro ⟨_, _, h3, _⟩
      rw [hsumI, hsumJ, add_zero] at h3
      linarith
    · rintro rfl
      refine ⟨fun i hi ↦ by simp [hI i hi], fun j hj ↦ by simp [hJ j hj], ?_, by norm_num⟩
      rw [hsumI, hsumJ]
      norm_num
  · constructor
    · rintro ⟨h1, h2, _, h4⟩
      rw [not_and_or] at h
      rcases h with hI | hJ
      · push Not at hI
        rcases hI with ⟨i₀, hi₀, hxi₀⟩
        have hy0 := h1 i₀ hi₀
        simp only [Bool.eq_false_iff.mpr hxi₀, Bool.toReal_false] at hy0
        linarith
      · push Not at hJ
        rcases hJ with ⟨j₀, hj₀, hxj₀⟩
        have hy0 := h2 j₀ hj₀
        simp only [Bool.eq_true_of_not_eq_false hxj₀, Bool.toReal_true, sub_self] at hy0
        linarith
    · rintro rfl
      refine ⟨fun i _ ↦ Bool.toReal_nonneg (x i),
        fun j _ ↦ sub_nonneg.mpr (Bool.toReal_le_one (x j)), ?_, le_rfl⟩
      rw [sub_zero]
      rw [not_and_or] at h
      have hnnI : ∀ i ∈ I, (0 : ℝ) ≤ 1 - (x i).toReal :=
        fun i _ ↦ sub_nonneg.mpr (Bool.toReal_le_one (x i))
      have hnnJ : ∀ j ∈ J, (0 : ℝ) ≤ (x j).toReal :=
        fun j _ ↦ Bool.toReal_nonneg (x j)
      rcases h with hI | hJ
      · push Not at hI
        rcases hI with ⟨i₀, hi₀, hxi₀⟩
        have hleI : 1 - (x i₀).toReal ≤ ∑ i ∈ I, (1 - (x i).toReal) :=
          Finset.single_le_sum hnnI hi₀
        have hleJ : (0 : ℝ) ≤ ∑ j ∈ J, (x j).toReal := Finset.sum_nonneg hnnJ
        simp only [Bool.eq_false_iff.mpr hxi₀, Bool.toReal_false, sub_zero] at hleI
        linarith
      · push Not at hJ
        rcases hJ with ⟨j₀, hj₀, hxj₀⟩
        have hleI : (0 : ℝ) ≤ ∑ i ∈ I, (1 - (x i).toReal) := Finset.sum_nonneg hnnI
        have hleJ : (x j₀).toReal ≤ ∑ j ∈ J, (x j).toReal :=
          Finset.single_le_sum hnnJ hj₀
        simp only [Bool.eq_true_of_not_eq_false hxj₀, Bool.toReal_true] at hleJ
        linarith

/-- For any non-trivial complemented product ($I \ne \varnothing$ or $J \ne \varnothing$), Fortet's
inequalities `\eqref{eq_complement_linearization}` alone imply $y \le 1$, so `SatisfiesFortet` holds
if and only if $y = g_{I,J}(x)$ without an explicit $y \le 1$ bound. -/
theorem satisfiesFortet_toReal_iff_of_nonempty {ι : Type*} {I J : Finset ι}
    (hne : I.Nonempty ∨ J.Nonempty) (x : ι → Bool) (y : ℝ) :
    SatisfiesFortet I J (fun i ↦ (x i).toReal) y ↔ y = complementProduct I J x := by
  constructor
  · intro hF
    have hy1 : y ≤ 1 := by
      rcases hne with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
      · exact (hF.1 i₀ hi₀).trans (Bool.toReal_le_one (x i₀))
      · have h2 := hF.2.1 j₀ hj₀
        have h0 := Bool.toReal_nonneg (x j₀)
        linarith
    exact (satisfiesFortet_toReal_iff I J x hy1).mp hF
  · rintro rfl
    have hy1 : complementProduct I J x ≤ 1 := by
      rw [complementProduct_eq_ite]
      split_ifs <;> norm_num
    exact (satisfiesFortet_toReal_iff I J x hy1).mpr rfl

end FamiliesAndFormulations

/-! ### Section 2: Nonlinear Part of a Function and Propositions 1–4 -/

section BasicPropositions

/-- The linear coefficient vector $a_i = f(\mathbbm{e}^i) - f(\mathbb{O})$ of the affine part of
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
def linearPartCoeff {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  f (unitExp i) - f (zeroVec ι)

/-- The nonlinear part $\widetilde{f}$ of a pseudo-Boolean function $f : \{0, 1\}^\iota \to
\mathbb{R}$ (Section 2, p. 3):
$$\widetilde{f}(x) \coloneqq f(x) - f(\mathbb{O}) - \sum_{i \in \iota} \big(f(\mathbbm{e}^i) -
  f(\mathbb{O})\big) x_i.$$ -/
def nonlinearPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  f x - f (zeroVec ι) - ∑ i : ι, (f (unitExp i) - f (zeroVec ι)) * (x i).toReal

/-- Definitional unfolding of `nonlinearPart`. -/
lemma nonlinearPart_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    nonlinearPart f x =
      f x - f (zeroVec ι) - ∑ i : ι, (f (unitExp i) - f (zeroVec ι)) * (x i).toReal := rfl

lemma nonlinearPart_eq_sub_affineFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    nonlinearPart f x = f x - affineFn (linearPartCoeff f) (f (zeroVec ι)) x := by
  unfold nonlinearPart affineFn linearPartCoeff
  ring

lemma eq_affineFn_add_nonlinearPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = affineFn (linearPartCoeff f) (f (zeroVec ι)) x + nonlinearPart f x := by
  rw [nonlinearPart_eq_sub_affineFn]
  ring

/-- First part of Proposition 1: $\widetilde{f}(\mathbb{O}) = 0$. -/
@[simp]
lemma nonlinearPart_zeroVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    nonlinearPart f (zeroVec ι) = 0 := by
  rw [nonlinearPart_eq_sub_affineFn, affineFn_zeroVec, sub_self]

/-- First part of Proposition 1: $\widetilde{f}(\mathbbm{e}^i) = 0$
for all $i \in \iota$. -/
@[simp]
lemma nonlinearPart_unitExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) :
    nonlinearPart f (unitExp i) = 0 := by
  rw [nonlinearPart_eq_sub_affineFn, affineFn_unitExp]
  unfold linearPartCoeff
  ring

@[simp]
lemma nonlinearPart_affineFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (β : ℝ) :
    nonlinearPart (affineFn a β) = 0 := by
  ext x
  unfold nonlinearPart
  simp only [affineFn_zeroVec, affineFn_unitExp, add_sub_cancel_right, Pi.zero_apply]
  unfold affineFn
  ring

@[simp]
lemma nonlinearPart_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f₁ f₂ : (ι → Bool) → ℝ) :
    nonlinearPart (f₁ + f₂) = nonlinearPart f₁ + nonlinearPart f₂ := by
  ext x
  unfold nonlinearPart
  simp only [Pi.add_apply]
  have hsum :
      (∑ i : ι, (f₁ (unitExp i) + f₂ (unitExp i) - (f₁ (zeroVec ι) + f₂ (zeroVec ι))) *
          (x i).toReal) =
        (∑ i : ι, (f₁ (unitExp i) - f₁ (zeroVec ι)) * (x i).toReal) +
          (∑ i : ι, (f₂ (unitExp i) - f₂ (zeroVec ι)) * (x i).toReal) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

@[simp]
lemma nonlinearPart_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : (ι → Bool) → ℝ) :
    nonlinearPart (c • f) = c • nonlinearPart f := by
  ext x
  unfold nonlinearPart
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum :
      (∑ i : ι, (c * f (unitExp i) - c * f (zeroVec ι)) * (x i).toReal) =
        c * ∑ i : ι, (f (unitExp i) - f (zeroVec ι)) * (x i).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

lemma nonlinearPart_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    nonlinearPart (∑ a ∈ s, F a) = ∑ a ∈ s, nonlinearPart (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [nonlinearPart]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, nonlinearPart_add, ih, Finset.sum_insert ha]

@[simp]
lemma nonlinearPart_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    nonlinearPart (nonlinearPart f) = nonlinearPart f := by
  ext x
  rw [nonlinearPart_eq_sub_affineFn (nonlinearPart f) x, nonlinearPart_zeroVec]
  have hlin : linearPartCoeff (nonlinearPart f) = 0 := by
    ext i
    simp [linearPartCoeff]
  rw [hlin]
  simp [affineFn]

/-- Equivalence of size-$k$ linearizations between $\widetilde{f}$ and $f$ for any family
$\mathcal{G}$. -/
lemma hasLinearizationOfSize_nonlinearPart_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) (k : ℕ) :
    HasLinearizationOfSize G (nonlinearPart f) k ↔ HasLinearizationOfSize G f k := by
  rw [hasLinearizationOfSize_iff, hasLinearizationOfSize_iff]
  constructor
  · rintro ⟨a, β, b, g, hg, heq⟩
    refine ⟨a + linearPartCoeff f, β + f (zeroVec ι), b, g, hg, fun x ↦ ?_⟩
    rw [eq_affineFn_add_nonlinearPart f x, heq x, affineFn_add]
    ring
  · rintro ⟨a, β, b, g, hg, heq⟩
    refine ⟨a + (-linearPartCoeff f), β + (-f (zeroVec ι)), b, g, hg, fun x ↦ ?_⟩
    rw [nonlinearPart_eq_sub_affineFn f x, heq x, affineFn_add, affineFn_neg]
    ring

/-- Second part of Proposition 1:
$\mathrm{lc}_{\mathcal{G}}(\widetilde{f}) = \mathrm{lc}_{\mathcal{G}}(f)$ for any
family $\mathcal{G}$ of functions. -/
theorem linComplexity_nonlinearPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    linComplexity G (nonlinearPart f) = linComplexity G f := by
  unfold linComplexity
  congr 2
  ext k
  exact hasLinearizationOfSize_nonlinearPart_iff G f k

theorem linComplexityNat_nonlinearPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    linComplexityNat G (nonlinearPart f) = linComplexityNat G f := by
  unfold linComplexityNat
  congr 1
  ext k
  exact hasLinearizationOfSize_nonlinearPart_iff G f k

/-- **Proposition 1**:
Let $f : \{0, 1\}^\iota \to \mathbb{R}$. Then its nonlinear part $\widetilde{f}$ satisfies:
1. $\widetilde{f}(\mathbb{O}) = 0$ and $\widetilde{f}(\mathbbm{e}^i) = 0$ for all $i \in \iota$,
2. $\mathrm{lc}_{\mathcal{G}}(\widetilde{f}) = \mathrm{lc}_{\mathcal{G}}(f)$ for any
   family $\mathcal{G}$ of functions. -/
theorem thm_nonlinear_part {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    (nonlinearPart f (zeroVec ι) = 0 ∧ ∀ i : ι, nonlinearPart f (unitExp i) = 0) ∧
      ∀ G : Set ((ι → Bool) → ℝ), linComplexity G (nonlinearPart f) = linComplexity G f :=
  ⟨⟨nonlinearPart_zeroVec f, nonlinearPart_unitExp f⟩, fun G ↦ linComplexity_nonlinearPart G f⟩

/-- A pseudo-Boolean function $f$ is affine if and only if its nonlinear part $\widetilde{f}$ is
the zero function. -/
theorem isAffine_iff_nonlinearPart_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} :
    IsAffine f ↔ nonlinearPart f = 0 := by
  constructor
  · rintro ⟨a, β, heq⟩
    have hf : f = affineFn a β := funext heq
    rw [hf, nonlinearPart_affineFn]
  · intro h0
    refine ⟨linearPartCoeff f, f (zeroVec ι), fun x ↦ ?_⟩
    have hx : nonlinearPart f x = 0 := congr_fun h0 x
    rw [eq_affineFn_add_nonlinearPart f x, hx, add_zero]

/-- **Proposition 2**:
For any family $\mathcal{G}$ (in particular $\mathcal{G} \subseteq \mathcal{B}$), a function $f$
has $\mathrm{lc}_{\mathcal{G}}(f) = 0$ if and only if $f$ is affine. -/
theorem thm_zero_affine {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    linComplexity G f = 0 ↔ IsAffine f := by
  rw [← hasLinearizationOfSize_zero_iff G f]
  constructor
  · intro h0
    exact hasLinearizationOfSize_of_linComplexity_eq_coe h0
  · intro h0
    exact le_antisymm (linComplexity_le_of_hasLinearizationOfSize h0) zero_le

/-- Rephrasing of Proposition 2 in terms of $\widetilde{f}$ (Section 2, p. 3, line 246):
$\mathrm{lc}_{\mathcal{G}}(\widetilde{f}) = 0$ if and only if $\widetilde{f}$ is the zero
function. -/
theorem linComplexity_nonlinearPart_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    linComplexity G (nonlinearPart f) = 0 ↔ nonlinearPart f = 0 := by
  rw [linComplexity_nonlinearPart, thm_zero_affine, isAffine_iff_nonlinearPart_eq_zero]

@[simp]
lemma boolSupport_zeroVec {ι : Type*} [Fintype ι] :
    BooleanFunction.boolSupport (zeroVec ι) = ∅ :=
  BooleanFunction.boolSupport_const_false

@[simp]
lemma monomialDeg_zeroVec {ι : Type*} [Fintype ι] :
    monomialDeg (zeroVec ι) = 0 :=
  monomialDeg_const_false

private lemma filter_le_zeroVec {ι : Type*} [Fintype ι] :
    (by classical exact Finset.univ.filter (· ≤ zeroVec ι)) = {zeroVec ι} := by
  classical
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hi := h i
  rw [zeroVec_apply] at hi
  cases hβ : β i
  · rfl
  · rw [hβ] at hi
    exact False.elim ((by decide : ¬ (true ≤ false)) hi)

lemma mobiusCoeff_const_false {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    mobiusCoeff f (zeroVec ι) = f (zeroVec ι) := by
  classical
  rw [mobiusCoeff_def]
  have hflt : Finset.univ.filter (· ≤ zeroVec ι) = {zeroVec ι} := filter_le_zeroVec
  rw [hflt, Finset.sum_singleton]
  simp

lemma mobiusCoeff_unitExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) :
    mobiusCoeff f (unitExp i) = f (unitExp i) - f (zeroVec ι) := by
  let S : Finset (ι → Bool) := Finset.univ.filter (· ≤ unitExp i)
  have hS :
      mobiusCoeff f (unitExp i) =
        ∑ β ∈ S, (-1 : ℝ) ^ (monomialDeg (unitExp i) - monomialDeg β) * f β :=
    mobiusCoeff_def f (unitExp i)
  rw [hS, ← Finset.sum_filter_add_sum_filter_not S (fun β ↦ β i = false)]
  have hflt_false :
      S.filter (fun β ↦ β i = false) = {zeroVec ι} := by
    ext β
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hβi⟩
      ext j
      by_cases hji : j = i
      · subst hji; exact hβi
      · have hj := hle j
        rw [unitExp_of_ne hji] at hj
        cases hβj : β j
        · rfl
        · rw [hβj] at hj
          exact False.elim ((by decide : ¬ (true ≤ false)) hj)
    · rintro rfl
      exact ⟨fun _ ↦ Bool.false_le _, rfl⟩
  have hflt_true :
      S.filter (fun β ↦ ¬ β i = false) = {unitExp i} := by
    ext β
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hle, hβi⟩
      ext j
      by_cases hji : j = i
      · subst hji; simpa using Bool.eq_true_of_not_eq_false hβi
      · have hj := hle j
        rw [unitExp_of_ne hji] at hj
        cases hβj : β j
        · simp [unitExp_of_ne hji]
        · rw [hβj] at hj
          exact False.elim ((by decide : ¬ (true ≤ false)) hj)
    · rintro rfl
      exact ⟨le_rfl, by simp⟩
  rw [hflt_false, hflt_true, Finset.sum_singleton, Finset.sum_singleton,
    monomialDeg_unitExp, monomialDeg_zeroVec]
  ring

private lemma unitExp_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (unitExp (ι := ι)) := by
  intro i j hij
  by_contra hne
  have hi := congr_fun hij i
  rw [unitExp_same, unitExp_of_ne hne] at hi
  exact Bool.noConfusion hi

/-- Bridge between `IsAffine f` and `Optimization.PseudoBoolean.IsAffinePoly (mobiusCoeff f)`. -/
theorem isAffine_iff_isAffinePoly_mobiusCoeff {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} :
    IsAffine f ↔ IsAffinePoly (mobiusCoeff f) := by
  classical
  rw [isAffine_iff_nonlinearPart_eq_zero, isAffinePoly_iff]
  have h0_slice : degSlice (ι := ι) 0 0 = {zeroVec ι} := by
    ext β
    rw [mem_degSlice_zero_zero_iff, Finset.mem_singleton]
    rfl
  have h1_slice : Finset.image (unitExp (ι := ι)) Finset.univ = degSlice 1 1 := by
    ext α
    rw [Finset.mem_image, mem_degSlice_one_one_iff_exists_unitExp]
    simp [eq_comm]
  have hdisj : Disjoint (degSlice (ι := ι) 0 0) (degSlice 1 1) := by
    rw [Finset.disjoint_left]
    intro β h0 h1
    rw [mem_degSlice_iff] at h0 h1
    omega
  constructor
  · intro h0 α hα
    have hf : f = affineFn (linearPartCoeff f) (f (zeroVec ι)) := by
      ext x
      have hx : nonlinearPart f x = 0 := congr_fun h0 x
      rw [eq_affineFn_add_nonlinearPart f x, hx, add_zero]
    let c : (ι → Bool) → ℝ := fun β ↦
      if monomialDeg β = 0 then f (zeroVec ι)
      else if monomialDeg β = 1 then
        ∑ i : ι, if β = unitExp i then linearPartCoeff f i else 0
      else 0
    have hc_high : ∀ β : ι → Bool, 2 ≤ monomialDeg β → c β = 0 := by
      intro β hβ
      have hne0 : monomialDeg β ≠ 0 := by omega
      have hne1 : monomialDeg β ≠ 1 := by omega
      simp [c, hne0, hne1]
    have heval : evalCube c = f := by
      ext x
      rw [hf, ← evalReal_toReal, evalReal_eq_sum]
      unfold affineFn
      have hsum_deg :
          (∑ β : ι → Bool, c β * ∏ i ∈ BooleanFunction.boolSupport β, (x i).toReal) =
            (∑ β ∈ degSlice 0 0, c β * ∏ i ∈ BooleanFunction.boolSupport β, (x i).toReal) +
              (∑ β ∈ degSlice 1 1, c β * ∏ i ∈ BooleanFunction.boolSupport β, (x i).toReal) := by
        rw [← Finset.sum_union hdisj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot ↦ ?_
        rw [Finset.mem_union, mem_degSlice_iff, mem_degSlice_iff] at hnot
        have hdeg2 : 2 ≤ monomialDeg β := by omega
        rw [hc_high β hdeg2, zero_mul]
      rw [hsum_deg, h0_slice, Finset.sum_singleton, ← h1_slice,
        Finset.sum_image (fun i _ j _ hij ↦ unitExp_injective hij)]
      have hc0 : c (zeroVec ι) = f (zeroVec ι) := by
        simp [c]
      have hc1 : ∀ i : ι, c (unitExp i) = linearPartCoeff f i := by
        intro i
        dsimp [c]
        rw [monomialDeg_unitExp]
        simp only [one_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : unitExp i ≠ unitExp j := fun h ↦ hji (unitExp_injective h).symm
          simp [hne]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hc0, boolSupport_zeroVec, Finset.prod_empty, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hc1 i, boolSupport_unitExp, Finset.prod_singleton]
    rw [← heval, mobiusCoeff_evalCube]
    exact hc_high α hα
  · intro hpoly
    ext x
    rw [Pi.zero_apply, nonlinearPart_eq_sub_affineFn, sub_eq_zero]
    have heval : f x = evalCube (mobiusCoeff f) x := by
      rw [evalCube_mobiusCoeff]
    rw [heval, ← evalReal_toReal, evalReal_eq_sum]
    unfold affineFn linearPartCoeff
    have hsplit :
        (∑ α : ι → Bool, mobiusCoeff f α *
            ∏ i ∈ BooleanFunction.boolSupport α, (x i).toReal) =
          (∑ α ∈ degSlice 0 0, mobiusCoeff f α *
              ∏ i ∈ BooleanFunction.boolSupport α, (x i).toReal) +
            (∑ α ∈ degSlice 1 1, mobiusCoeff f α *
                ∏ i ∈ BooleanFunction.boolSupport α, (x i).toReal) := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_
      rw [Finset.mem_union, mem_degSlice_iff, mem_degSlice_iff] at hnot
      have hdeg2 : 2 ≤ monomialDeg α := by omega
      rw [hpoly α hdeg2, zero_mul]
    rw [hsplit, h0_slice, Finset.sum_singleton, ← h1_slice,
      Finset.sum_image (fun i _ j _ hij ↦ unitExp_injective hij),
      mobiusCoeff_const_false, boolSupport_zeroVec,
      Finset.prod_empty, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mobiusCoeff_unitExp, boolSupport_unitExp, Finset.prod_singleton]

/-- **Proposition 3**:
Let $\mathcal{G}' \subseteq \mathcal{G}$ and consider $f : \{0, 1\}^\iota \to \mathbb{R}$.
Then $\mathrm{lc}_{\mathcal{G}'}(f) \ge \mathrm{lc}_{\mathcal{G}}(f)$. -/
theorem thm_monotone {ι : Type*} [Fintype ι]
    {G' G : Set ((ι → Bool) → ℝ)} (hsub : G' ⊆ G) (f : (ι → Bool) → ℝ) :
    linComplexity G f ≤ linComplexity G' f := by
  unfold linComplexity
  refine sInf_le_sInf ?_
  rintro _ ⟨k, ⟨L⟩, rfl⟩
  exact ⟨k, ⟨⟨L.a, L.β, L.b, L.g, fun i ↦ hsub (L.g_mem i), L.eq_linearization⟩⟩, rfl⟩

lemma hasLinearizationOfSize_mono {ι : Type*} [Fintype ι]
    {G' G : Set ((ι → Bool) → ℝ)} (hsub : G' ⊆ G)
    {f : (ι → Bool) → ℝ} {k : ℕ} (h : HasLinearizationOfSize G' f k) :
    HasLinearizationOfSize G f k := by
  rcases h with ⟨L⟩
  exact ⟨⟨L.a, L.β, L.b, L.g, fun i ↦ hsub (L.g_mem i), L.eq_linearization⟩⟩

theorem linComplexityNat_mono {ι : Type*} [Fintype ι]
    {G' G : Set ((ι → Bool) → ℝ)} (hsub : G' ⊆ G)
    {f : (ι → Bool) → ℝ} {k : ℕ} (h : HasLinearizationOfSize G' f k) :
    linComplexityNat G f ≤ linComplexityNat G' f :=
  linComplexityNat_le_of_hasLinearizationOfSize
    (hasLinearizationOfSize_mono hsub (hasLinearizationOfSize_linComplexityNat h))

/-- The characteristic vector $\chi(X) \in \{0, 1\}^\iota$ of a subset $X \subseteq \iota$,
defined via $\chi(X)_i = \mathrm{true} \iff i \in X$ (Section 2, proof of Proposition 4). -/
def charVec {ι : Type*} [DecidableEq ι] (X : Finset ι) : ι → Bool :=
  fun i ↦ decide (i ∈ X)

@[simp]
lemma charVec_apply {ι : Type*} [DecidableEq ι] (X : Finset ι) (i : ι) :
    charVec X i = decide (i ∈ X) := rfl

@[simp]
lemma boolSupport_charVec {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Finset ι) :
    BooleanFunction.boolSupport (charVec X) = X := by
  ext i
  simp [charVec]

@[simp]
lemma charVec_boolSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    charVec (BooleanFunction.boolSupport x) = x := by
  ext i
  simp [charVec]

/-- The Lagrange characteristic polynomial expansion from the proof of Proposition 4
(, Section 2, p. 3):
$$p(x) \coloneqq \sum_{X \subseteq \iota} f(\chi(X)) \cdot \prod_{i \in X} x_i \cdot
  \prod_{i \notin X} (1 - x_i).$$ -/
def lagrangeCubeExpansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ X : Finset ι, f (charVec X) * complementProduct X Xᶜ x

/-- As stated in the proof of Proposition 4, the Lagrange expansion
coincides with $f(x)$ for every $x \in \{0, 1\}^\iota$. -/
theorem lagrangeCubeExpansion_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    lagrangeCubeExpansion f x = f x := by
  unfold lagrangeCubeExpansion
  rw [Finset.sum_eq_single (BooleanFunction.boolSupport x)]
  · rw [charVec_boolSupport, complementProduct_eq_ite]
    have htrue : (∀ i ∈ BooleanFunction.boolSupport x, x i = true) ∧
        (∀ j ∈ (BooleanFunction.boolSupport x)ᶜ, x j = false) := by
      refine ⟨fun i hi ↦ BooleanFunction.mem_boolSupport_iff.mp hi, fun j hj ↦ ?_⟩
      rw [Finset.mem_compl, BooleanFunction.mem_boolSupport_iff] at hj
      exact Bool.eq_false_iff.mpr hj
    split_ifs
    exact mul_one _
  · intro X _ hne
    rw [complementProduct_eq_ite]
    have hfalse : ¬ ((∀ i ∈ X, x i = true) ∧ (∀ j ∈ Xᶜ, x j = false)) := by
      rintro ⟨hI, hJ⟩
      apply hne
      ext i
      rw [BooleanFunction.mem_boolSupport_iff]
      constructor
      · exact hI i
      · intro hxi
        by_contra hnot
        have h0 := hJ i (Finset.mem_compl.mpr hnot)
        exact Bool.noConfusion (hxi.symm.trans h0)
    split_ifs
    exact mul_zero _
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- The finite set of exponents $\alpha : \iota \to \mathrm{Bool}$ of multilinear degree at least
$2$. -/
noncomputable def highDegExponents (ι : Type*) [Fintype ι] : Finset (ι → Bool) := by
  classical exact Finset.univ.filter fun α : ι → Bool ↦ 2 ≤ monomialDeg α

@[simp]
lemma mem_highDegExponents_iff {ι : Type*} [Fintype ι] {α : ι → Bool} :
    α ∈ highDegExponents ι ↔ 2 ≤ monomialDeg α := by
  classical simp [highDegExponents]

lemma card_highDegExponents {ι : Type*} [Fintype ι] :
    (highDegExponents ι).card = 2 ^ Fintype.card ι - Fintype.card ι - 1 := by
  classical
  have hpart :
      (Finset.univ : Finset (ι → Bool)) =
        degSlice 0 0 ∪ (degSlice 1 1 ∪ highDegExponents ι) := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, mem_degSlice_iff, mem_highDegExponents_iff,
      true_iff]
    omega
  have hdisj1 : Disjoint (degSlice (ι := ι) 0 0) (degSlice 1 1 ∪ highDegExponents ι) := by
    rw [Finset.disjoint_left]
    intro α h0 h1
    rw [mem_degSlice_iff] at h0
    rcases Finset.mem_union.mp h1 with h1 | h2
    · rw [mem_degSlice_iff] at h1; omega
    · rw [mem_highDegExponents_iff] at h2; omega
  have hdisj2 : Disjoint (degSlice (ι := ι) 1 1) (highDegExponents ι) := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    rw [mem_degSlice_iff] at h1
    rw [mem_highDegExponents_iff] at h2
    omega
  have hcard_univ : (Finset.univ : Finset (ι → Bool)).card = 2 ^ Fintype.card ι := by
    simp
  have hcard0 : (degSlice (ι := ι) 0 0).card = 1 := by
    have h0 : degSlice (ι := ι) 0 0 = {zeroVec ι} := by
      ext α
      rw [mem_degSlice_zero_zero_iff, Finset.mem_singleton]
      rfl
    rw [h0, Finset.card_singleton]
  have hcard1 : (degSlice (ι := ι) 1 1).card = Fintype.card ι := by
    have himg : Finset.image (unitExp (ι := ι)) Finset.univ = degSlice 1 1 := by
      ext α
      rw [Finset.mem_image, mem_degSlice_one_one_iff_exists_unitExp]
      simp [eq_comm]
    rw [← himg, Finset.card_image_of_injective _ unitExp_injective, Finset.card_univ]
  have hsum := congr_arg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    hcard_univ, hcard0, hcard1] at hsum
  omega

/-- Every function $f : \{0, 1\}^\iota \to \mathbb{R}$ admits a monomial linearization of size
equal to the cardinality of any subset $S \subseteq \{\alpha \mid |\alpha| \ge 2\}$ containing the
degree-$\ge 2$ support of `mobiusCoeff f`. -/
lemma hasLinearizationOfSize_monomialFamily_of_highDeg_support {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (S : Finset (ι → Bool))
    (hS : ∀ α : ι → Bool, 2 ≤ monomialDeg α → mobiusCoeff f α ≠ 0 → α ∈ S) :
    HasLinearizationOfSize (monomialFamily ι) f S.card := by
  classical
  rw [hasLinearizationOfSize_iff]
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨linearPartCoeff f, f (zeroVec ι), fun r ↦ if 2 ≤ monomialDeg (e r).1 then
      mobiusCoeff f (e r).1 else 0,
    fun r ↦ monomialFn (BooleanFunction.boolSupport (e r).1),
    fun r ↦ ⟨BooleanFunction.boolSupport (e r).1, rfl⟩, fun x ↦ ?_⟩
  rw [eq_affineFn_add_nonlinearPart f x]
  congr 1
  have heval : nonlinearPart f x = evalCube (mobiusCoeff (nonlinearPart f)) x := by
    rw [evalCube_mobiusCoeff]
  rw [heval, ← evalReal_toReal, evalReal_eq_sum]
  have hmob_nl : ∀ α : ι → Bool,
      mobiusCoeff (nonlinearPart f) α =
        if 2 ≤ monomialDeg α then mobiusCoeff f α else 0 := by
    intro α
    have hlin : f = affineFn (linearPartCoeff f) (f (zeroVec ι)) + nonlinearPart f :=
      funext (eq_affineFn_add_nonlinearPart f)
    have haff : IsAffine (affineFn (linearPartCoeff f) (f (zeroVec ι))) :=
      ⟨linearPartCoeff f, f (zeroVec ι), fun _ ↦ rfl⟩
    have haff_poly := isAffine_iff_isAffinePoly_mobiusCoeff.mp haff
    by_cases hdeg : 2 ≤ monomialDeg α
    · simp only [hdeg, ↓reduceIte]
      have hmap : mobiusCoeff f α =
          mobiusCoeff (affineFn (linearPartCoeff f) (f (zeroVec ι))) α +
            mobiusCoeff (nonlinearPart f) α := by
        have h1 := congr_fun (evalCubeLinearEquiv.symm.map_add
          (affineFn (linearPartCoeff f) (f (zeroVec ι))) (nonlinearPart f)) α
        simpa [← hlin] using h1
      rw [hmap, haff_poly α hdeg, zero_add]
    · have hlt2 : monomialDeg α < 2 := Nat.lt_of_not_ge hdeg
      simp only [hdeg, ↓reduceIte]
      have hle1 : monomialDeg α = 0 ∨ monomialDeg α = 1 := by omega
      rcases hle1 with h0 | h1
      · have hα0 : α = zeroVec ι := monomialDeg_eq_zero_iff.mp h0
        rw [hα0, mobiusCoeff_const_false, nonlinearPart_zeroVec]
      · have hmem1 : α ∈ degSlice 1 1 := mem_degSlice_iff.mpr ⟨by omega, by omega⟩
        obtain ⟨i, rfl⟩ := mem_degSlice_one_one_iff_exists_unitExp.mp hmem1
        rw [mobiusCoeff_unitExp, nonlinearPart_unitExp, nonlinearPart_zeroVec, sub_zero]
  have hsum_S :
      (∑ α : ι → Bool, mobiusCoeff (nonlinearPart f) α *
          ∏ i ∈ BooleanFunction.boolSupport α, (x i).toReal) =
        ∑ α ∈ S, (if 2 ≤ monomialDeg α then mobiusCoeff f α else 0) *
          monomialFn (BooleanFunction.boolSupport α) x := by
    simp_rw [hmob_nl, ← monomialFn_def]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun α _ hnot ↦ ?_
    split_ifs with hdeg
    · have h0 : mobiusCoeff f α = 0 := by
        by_contra hne
        exact hnot (hS α hdeg hne)
      rw [h0, zero_mul]
    · rw [zero_mul]
  rw [hsum_S]
  rw [← Finset.sum_attach S]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp

/-- **Proposition 4 upper bound**:
Every function $f : \{0, 1\}^\iota \to \mathbb{R}$ satisfies
$\mathrm{lc}_{\mathcal{M}}(f) \le 2^{|\iota|} - |\iota| - 1$. -/
theorem thm_trivial_upper {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    linComplexity (monomialFamily ι) f ≤
      ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  rw [← card_highDegExponents (ι := ι)]
  refine linComplexity_le_of_hasLinearizationOfSize ?_
  refine hasLinearizationOfSize_monomialFamily_of_highDeg_support f (highDegExponents ι) ?_
  intro α hdeg _
  exact mem_highDegExponents_iff.mpr hdeg

theorem hasLinearizationOfSize_monomialFamily_trivial_upper {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    HasLinearizationOfSize (monomialFamily ι) f (2 ^ Fintype.card ι - Fintype.card ι - 1) := by
  rw [← card_highDegExponents (ι := ι)]
  refine hasLinearizationOfSize_monomialFamily_of_highDeg_support f (highDegExponents ι) ?_
  intro α hdeg _
  exact mem_highDegExponents_iff.mpr hdeg

theorem linComplexityNat_monomialFamily_le {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    linComplexityNat (monomialFamily ι) f ≤ 2 ^ Fintype.card ι - Fintype.card ι - 1 :=
  linComplexityNat_le_of_hasLinearizationOfSize
    (hasLinearizationOfSize_monomialFamily_trivial_upper f)

theorem linComplexity_ne_top_of_monomialFamily_subset {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} (hMG : monomialFamily ι ⊆ G) (f : (ι → Bool) → ℝ) :
    linComplexity G f ≠ ⊤ :=
  linComplexity_ne_top_of_hasLinearizationOfSize
    (hasLinearizationOfSize_mono hMG (hasLinearizationOfSize_monomialFamily_trivial_upper f))

theorem coe_linComplexityNat_eq_of_monomialFamily_subset {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} (hMG : monomialFamily ι ⊆ G) (f : (ι → Bool) → ℝ) :
    (linComplexityNat G f : ℕ∞) = linComplexity G f :=
  coe_linComplexityNat_eq_of_hasLinearizationOfSize
    (hasLinearizationOfSize_mono hMG (hasLinearizationOfSize_monomialFamily_trivial_upper f))

end BasicPropositions

end Papers.arxiv_2301_06207
