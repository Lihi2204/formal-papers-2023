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

public import Papers.arxiv_2301_06207.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generic Linearization Complexity, Monomial Characterization, Separation, and Arbitrary Families

This module formalizes the main theorems of Section 2 and the Section 1 separation example of
Matthias Walter, *The Binary Linearization Complexity of Pseudo-Boolean Functions*
(`arXiv:2301.06207v3`):

1. **Linear system `\eqref{eq_system}`, Theorem 6, and Corollary 7**
   (Section 2, `Binary-Linearizations.tex:247-276`):
   - The linear equation system `\eqref{eq_system}` (`SatisfiesLinearizationSystem`) and its
     equivalence with size-$k$ linearizations
     (`hasLinearizationOfSize_of_satisfiesLinearizationSystem`,
     `exists_satisfiesLinearizationSystem_of_hasLinearizationOfSize`,
     `hasLinearizationOfSize_iff_exists_satisfiesLinearizationSystem`).
   - Finiteness of $\mathcal{B}$ (`finite_booleanFamily`) and **Theorem 6 (`thm_null_set`)**:
     for any family $\mathcal{G}$ with $\mathcal{M} \subseteq \mathcal{G} \subseteq \mathcal{B}$,
     the set of pseudo-Boolean functions $f : \{0, 1\}^\iota \to \mathbb{R}$ with
     $\mathrm{lc}_{\mathcal{G}}(f) < 2^{|\iota|} - |\iota| - 1$ has Lebesgue measure $0$.
   - **Corollary 7 (`thm_random_polynomial`)**: under any probability measure $\mu$ on the
     multilinear coefficient space (or function space) that is absolutely continuous with respect
     to Lebesgue measure, $\mathrm{lc}_{\mathcal{G}}(f) = 2^{|\iota|} - |\iota| - 1$ holds
     with $\mu$-probability $1$ (`thm_random_polynomial`, `thm_random_polynomial_mvPolynomial`,
     `thm_random_polynomial_valueSpace`).
2. **Proposition 4 and Proposition 5
   (Section 2, `Binary-Linearizations.tex:213-241`)**:
   - Degree-$\ge 2$ multilinear support `highDegSupport`, Möbius coefficients of monomials
     (`mobiusCoeff_monomialFn`), and **Proposition 4 (`thm_lc_monomials`, `thm_monomial_lc`,
     `linComplexityNat_monomialFamily_eq`, `thm_monomial_lc_of_mvPolynomial`)**, together with
     `existsUnique_multilinear_mvPolynomial_eval_eq` and
     `card_highDegSupport_eq_card_mvPolynomial_highDeg`.
   - **Proposition 5 (`thm_lc_finite`)** and `hasLinearizationOfSize_of_linComplexity_lt_top`:
     $\mathrm{lc}_{\mathcal{G}}(f) < \infty$ for all $f$ if and only if
     $\mathrm{lc}_{\mathcal{G}}(g_{I,\varnothing}) < \infty$ for all $I \subseteq \iota$.
3. **Section 1 Example and Exponential Separation Between $\mathrm{lc}_{\mathcal{M}}$ and
   $\mathrm{lc}_{\mathcal{C}}$ (Section 1, `Binary-Linearizations.tex:144-151`)**:
   - Concrete $3$-variable function $f(x) = x_1 x_2 + x_1 x_3 + x_2 x_3 - x_1 x_2 x_3$
     (`exampleFn3`) satisfying $\mathrm{lc}_{\mathcal{M}}(f) = 4$ and
     $\mathrm{lc}_{\mathcal{C}}(f) = 1$, and arbitrary-$n$ extension `orComplementFn`
     achieving $\mathrm{lc}_{\mathcal{C}}(f) = 1$ and
     $\mathrm{lc}_{\mathcal{M}}(f) = 2^{|\iota|} - |\iota| - 1$ for $|\iota| \ge 2$.
4. **Partial Sum Sets $\mathrm{pss}(w)$ and Theorem 8 (, Section 2,
   `Binary-Linearizations.tex:284-323`)**:
   - Partial sum set `partialSumSet` ($\mathrm{pss}(w)$) and nonlinear-part range
     `nonlinearRange`.
   - Forward upper bound `thm_arbitrary_le` ($\mathrm{pss}(w) \supseteq Y \implies
     \mathrm{lc}_{\mathcal{B}}(f) \le k$).
   - Repaired exact characterizations `thm_arbitrary_pureNonlinear` (for pure-nonlinear Boolean
     auxiliaries $\widetilde{g}_i = g_i \in \{0, 1\}$) and `thm_arbitrary_affineShift` (for
     general $g_i \in \mathcal{B}$ via affine shifts $f - \text{affineFn } a\;\beta$), plus the
     $n = 3$ counterexample `counterexample_thm_arbitrary_fin3`, literal negation
     `not_thm_arbitrary` (documented in `Papers/arxiv_2301_06207/README.md`
     `## Formalization Notes`), and unconditional non-vacuity witness
     `nonvacuity_section1_section2`.
-/

@[expose] public section

namespace Papers.arxiv_2301_06207

open scoped BigOperators
open Optimization.PseudoBoolean MeasureTheory

/-! ### System `\eqref{eq_system}`, Theorem 6 (`thm_null_set`), and Corollary 7 -/

section RandomPolynomials

/-- The linear equation system `\eqref{eq_system}` from the proof of Theorem 6
(, Section 2, `Binary-Linearizations.tex:259`):
$\bar{x}^{\intercal} a + \beta + \sum_{g \in \mathcal{G}} c_g g(\bar{x}) = f(\bar{x})$ for all
$\bar{x} \in \{0, 1\}^\iota$, with $\mathrm{supp}(c) \subseteq \mathcal{G}$. -/
def SatisfiesLinearizationSystem {ι : Type*} [Fintype ι]
    (G : Set ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ)
    (a : ι → ℝ) (β : ℝ) (c : ((ι → Bool) → ℝ) →₀ ℝ) : Prop :=
  (↑c.support : Set ((ι → Bool) → ℝ)) ⊆ G ∧
    ∀ xBar : ι → Bool, affineFn a β xBar + c.sum (fun g cg ↦ cg * g xBar) = f xBar

/-- When $\mathcal{G} \subseteq \mathcal{B}$, the auxiliary sum $\sum_g c_g g(\bar{x})$ in
`\eqref{eq_system}` equals $\sum_{g \in \mathrm{supp}(c) : g(\bar{x}) = 1} c_g$. -/
lemma sum_eq_sum_filter_eq_one_of_subset_booleanFamily {ι : Type*}
    {G : Set ((ι → Bool) → ℝ)} (hGB : G ⊆ booleanFamily ι)
    {c : ((ι → Bool) → ℝ) →₀ ℝ} (hc : (↑c.support : Set ((ι → Bool) → ℝ)) ⊆ G)
    (xBar : ι → Bool) :
    c.sum (fun g cg ↦ cg * g xBar) =
      ∑ g ∈ (by classical exact c.support.filter (fun g ↦ g xBar = 1)), c g := by
  classical
  rw [Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rcases hGB (hc hg) xBar with h | h <;> simp [h]

/-- Every solution $(a, \beta, c)$ to `\eqref{eq_system}` yields a linearization of size
$|\mathrm{supp}(c)|$ (Section 2, proof of Theorem 6, `Binary-Linearizations.tex:262-263`). -/
lemma hasLinearizationOfSize_of_satisfiesLinearizationSystem {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ}
    {a : ι → ℝ} {β : ℝ} {c : ((ι → Bool) → ℝ) →₀ ℝ}
    (hsys : SatisfiesLinearizationSystem G f a β c) :
    HasLinearizationOfSize G f c.support.card := by
  classical
  rcases hsys with ⟨hsupp, heq⟩
  let e : Fin c.support.card ≃ c.support := c.support.equivFin.symm
  refine ⟨⟨a, β, fun i ↦ c (e i).1, fun i ↦ (e i).1, fun i ↦ hsupp (e i).2, fun xBar ↦ ?_⟩⟩
  rw [← heq xBar]; congr 1
  rw [Finsupp.sum, ← Finset.sum_attach c.support]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Conversely, every linearization of size $k$ yields a solution $(a, \beta, c)$ to
`\eqref{eq_system}` with $|\mathrm{supp}(c)| \le k$ (Section 2, proof of Theorem 6,
`Binary-Linearizations.tex:264`). -/
lemma exists_satisfiesLinearizationSystem_of_hasLinearizationOfSize {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (h : HasLinearizationOfSize G f k) :
    ∃ (a : ι → ℝ) (β : ℝ) (c : ((ι → Bool) → ℝ) →₀ ℝ),
      SatisfiesLinearizationSystem G f a β c ∧ c.support.card ≤ k := by
  classical
  rcases h with ⟨L⟩
  let c : ((ι → Bool) → ℝ) →₀ ℝ := ∑ i : Fin k, Finsupp.single (L.g i) (L.b i)
  have hsub : c.support ⊆ Finset.univ.image L.g := by
    intro g hg
    rw [Finsupp.mem_support_iff] at hg
    have hsum : c g = ∑ i : Fin k, Finsupp.single (L.g i) (L.b i) g := by simp [c]
    rw [hsum] at hg
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    rw [Finsupp.single_apply] at hi
    split_ifs at hi with heq
    · subst heq; exact Finset.mem_image_of_mem L.g (Finset.mem_univ i)
    · exact False.elim (hi rfl)
  refine ⟨L.a, L.β, c, ⟨?_, ?_⟩,
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))⟩
  · intro g hg
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsub hg)
    exact L.g_mem i
  · intro xBar
    rw [L.eq_linearization xBar]; congr 1; dsimp [c]
    rw [Finsupp.sum_finsetSum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index (zero_mul _)

/-- Equivalence between `HasLinearizationOfSize G f k` and solutions $(a, \beta, c)$ of
`\eqref{eq_system}` with $|\mathrm{supp}(c)| \le k$ for any nonempty family $\mathcal{G}$. -/
theorem hasLinearizationOfSize_iff_exists_satisfiesLinearizationSystem {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} (hG : G.Nonempty) (f : (ι → Bool) → ℝ) (k : ℕ) :
    HasLinearizationOfSize G f k ↔
      ∃ (a : ι → ℝ) (β : ℝ) (c : ((ι → Bool) → ℝ) →₀ ℝ),
        SatisfiesLinearizationSystem G f a β c ∧ c.support.card ≤ k := by
  constructor
  · exact exists_satisfiesLinearizationSystem_of_hasLinearizationOfSize
  · rintro ⟨a, β, c, hsys, hcard⟩
    obtain ⟨L₀⟩ := hasLinearizationOfSize_of_satisfiesLinearizationSystem hsys
    rcases hG with ⟨g₀, hg₀⟩
    refine ⟨⟨L₀.a, L₀.β,
      fun i : Fin k ↦ if h : (i : ℕ) < c.support.card then L₀.b ⟨i, h⟩ else 0,
      fun i : Fin k ↦ if h : (i : ℕ) < c.support.card then L₀.g ⟨i, h⟩ else g₀,
      fun i ↦ by
        split_ifs with h
        · exact L₀.g_mem ⟨i, h⟩
        · exact hg₀,
      fun xBar ↦ ?_⟩⟩
    rw [L₀.eq_linearization xBar]; congr 1
    have hite :
        (∑ i : Fin k,
          (if h : (i : ℕ) < c.support.card then L₀.b ⟨i, h⟩ else 0) *
            (if h : (i : ℕ) < c.support.card then L₀.g ⟨i, h⟩ else g₀) xBar) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < c.support.card),
          (if h : (i : ℕ) < c.support.card then L₀.b ⟨i, h⟩ * L₀.g ⟨i, h⟩ xBar else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hite]
    refine Finset.sum_bij (fun (j : Fin c.support.card) _ ↦ (⟨j.1, j.2.trans_le hcard⟩ : Fin k))
      (fun j _ ↦ by simp [j.2]) (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.injEq .. ▸ h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [j.2])

/-- The family $\mathcal{B}$ of all Boolean functions $g : \{0, 1\}^\iota \to \{0, 1\}$ is
finite. -/
theorem finite_booleanFamily (ι : Type*) [Finite ι] :
    (booleanFamily ι).Finite := by
  refine (Set.finite_range (fun (h : (ι → Bool) → Bool) (x : ι → Bool) ↦ (h x).toReal)).subset ?_
  intro g hg
  refine ⟨fun x ↦ decide (g x = 1), funext fun x ↦ ?_⟩
  rcases hg x with h | h <;> simp [h]

private noncomputable def affineBasisFinset (ι : Type*) [Fintype ι] :
    Finset ((ι → Bool) → ℝ) := by
  classical
  exact insert (fun _ ↦ (1 : ℝ))
    (Finset.univ.image (fun i : ι ↦ fun x : ι → Bool ↦ (x i).toReal))

private lemma card_affineBasisFinset_le (ι : Type*) [Fintype ι] :
    (affineBasisFinset ι).card ≤ Fintype.card ι + 1 := by
  classical
  unfold affineBasisFinset
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)

private noncomputable def linSpanSubmodule (ι : Type*) [Fintype ι]
    (S : Finset ((ι → Bool) → ℝ)) : Submodule ℝ ((ι → Bool) → ℝ) := by
  classical
  exact Submodule.span ℝ (((affineBasisFinset ι ∪ S : Finset ((ι → Bool) → ℝ)) :
    Set ((ι → Bool) → ℝ)))

private lemma affineFn_mem_linSpanSubmodule {ι : Type*} [Fintype ι]
    (S : Finset ((ι → Bool) → ℝ)) (a : ι → ℝ) (β : ℝ) :
    affineFn a β ∈ linSpanSubmodule ι S := by
  classical
  have h1 : (fun _ : ι → Bool ↦ (1 : ℝ)) ∈ linSpanSubmodule ι S :=
    Submodule.subset_span (by simp [affineBasisFinset])
  have coord_mem : ∀ i : ι, (fun x : ι → Bool ↦ (x i).toReal) ∈ linSpanSubmodule ι S := fun i ↦
    Submodule.subset_span (by
      rw [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hEq : affineFn a β =
      (∑ i : ι, a i • (fun x : ι → Bool ↦ (x i).toReal)) + β • (fun _ : ι → Bool ↦ (1 : ℝ)) := by
    ext x; simp [affineFn_def, Finset.sum_apply, smul_eq_mul]
  rw [hEq]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (a i) (coord_mem i))
    (Submodule.smul_mem _ β h1)

private lemma mem_linSpanSubmodule_of_linearization {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ} {k : ℕ}
    (L : Linearization G f k) :
    f ∈ linSpanSubmodule ι (by classical exact Finset.univ.image L.g) := by
  classical
  let S : Finset ((ι → Bool) → ℝ) := Finset.univ.image L.g
  change f ∈ linSpanSubmodule ι S
  have hf : f = affineFn L.a L.β + ∑ i : Fin k, L.b i • L.g i := by
    ext x; simp [L.eq_linearization x, Finset.sum_apply, smul_eq_mul]
  rw [hf]
  refine Submodule.add_mem _ (affineFn_mem_linSpanSubmodule S L.a L.β)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (L.b i) (Submodule.subset_span ?_))
  rw [Finset.coe_union, Set.mem_union]
  exact Or.inr (Finset.mem_image_of_mem L.g (Finset.mem_univ i))

private lemma linSpanSubmodule_ne_top_of_card_lt {ι : Type*} [Fintype ι]
    {S : Finset ((ι → Bool) → ℝ)}
    (hS : S.card < 2 ^ Fintype.card ι - Fintype.card ι - 1) :
    linSpanSubmodule ι S ≠ ⊤ := by
  classical
  intro htop
  have hcard_aff := card_affineBasisFinset_le ι
  have hcard_union : (affineBasisFinset ι ∪ S).card < 2 ^ Fintype.card ι := by
    have hu := Finset.card_union_le (affineBasisFinset ι) S
    omega
  have hspan_le : Module.finrank ℝ (linSpanSubmodule ι S) ≤ (affineBasisFinset ι ∪ S).card := by
    unfold linSpanSubmodule
    simpa using finrank_span_le_card (R := ℝ)
      ((affineBasisFinset ι ∪ S : Finset ((ι → Bool) → ℝ)) : Set ((ι → Bool) → ℝ))
  have hfinrank_top : Module.finrank ℝ (linSpanSubmodule ι S) = 2 ^ Fintype.card ι := by
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_bool]
  omega

private noncomputable def linTupleSubmodule {ι : Type*} [Fintype ι]
    (p : Σ k : Fin (2 ^ Fintype.card ι - Fintype.card ι - 1), (Fin k.1 → booleanFamily ι)) :
    Submodule ℝ ((ι → Bool) → ℝ) := by
  classical
  exact linSpanSubmodule ι (Finset.univ.image (fun i : Fin p.1.1 ↦ (p.2 i).1))

private lemma linTupleSubmodule_ne_top {ι : Type*} [Fintype ι]
    (p : Σ k : Fin (2 ^ Fintype.card ι - Fintype.card ι - 1), (Fin k.1 → booleanFamily ι)) :
    linTupleSubmodule p ≠ ⊤ := by
  classical
  apply linSpanSubmodule_ne_top_of_card_lt
  exact (Finset.card_image_le.trans (by simp)).trans_lt p.1.2

/-- Natural-number version of **Theorem 6** (Section 2,
`Binary-Linearizations.tex:247-251`): for any family
$\mathcal{M} \subseteq \mathcal{G} \subseteq \mathcal{B}$, the set of functions
$f : \{0, 1\}^\iota \to \mathbb{R}$ with $\mathrm{lc}_{\mathcal{G}}(f) <
2^{|\iota|} - |\iota| - 1$ has Lebesgue measure $0$. -/
theorem thm_null_set_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Set ((ι → Bool) → ℝ)}
    (hMG : monomialFamily ι ⊆ G) (hGB : G ⊆ booleanFamily ι) :
    volume {f : (ι → Bool) → ℝ |
      linComplexityNat G f < 2 ^ Fintype.card ι - Fintype.card ι - 1} = 0 := by
  classical
  have : Finite (booleanFamily ι) := (finite_booleanFamily ι).to_subtype
  have hsub :
      {f : (ι → Bool) → ℝ |
        linComplexityNat G f < 2 ^ Fintype.card ι - Fintype.card ι - 1} ⊆
      ⋃ p : Σ k : Fin (2 ^ Fintype.card ι - Fintype.card ι - 1), (Fin k.1 → booleanFamily ι),
        (linTupleSubmodule p : Set ((ι → Bool) → ℝ)) := by
    intro f hf
    have hhas : HasLinearizationOfSize G f (linComplexityNat G f) :=
      hasLinearizationOfSize_linComplexityNat
        (hasLinearizationOfSize_mono hMG (hasLinearizationOfSize_monomialFamily_trivial_upper f))
    rcases hhas with ⟨L⟩
    refine Set.mem_iUnion.mpr
      ⟨⟨⟨linComplexityNat G f, hf⟩, fun i ↦ ⟨L.g i, hGB (L.g_mem i)⟩⟩, ?_⟩
    exact mem_linSpanSubmodule_of_linearization L
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  exact Measure.addHaar_submodule volume (linTupleSubmodule p) (linTupleSubmodule_ne_top p)

/-- **Theorem 6** (Section 2, `Binary-Linearizations.tex:247-251`):
Consider a family $\mathcal{G}$ of functions with $\mathcal{M} \subseteq \mathcal{G} \subseteq
\mathcal{B}$. Then the subset of pseudo-Boolean functions $f : \{0, 1\}^\iota \to \mathbb{R}$ with
$\mathrm{lc}_{\mathcal{G}}(f) < 2^{|\iota|} - |\iota| - 1$ is a Lebesgue null set. -/
theorem thm_null_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Set ((ι → Bool) → ℝ)}
    (hMG : monomialFamily ι ⊆ G) (hGB : G ⊆ booleanFamily ι) :
    volume {f : (ι → Bool) → ℝ |
      linComplexity G f < ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} = 0 := by
  have heq :
      {f : (ι → Bool) → ℝ |
        linComplexity G f < ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} =
      {f : (ι → Bool) → ℝ |
        linComplexityNat G f < 2 ^ Fintype.card ι - Fintype.card ι - 1} := by
    ext f
    change linComplexity G f < ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) ↔
      linComplexityNat G f < 2 ^ Fintype.card ι - Fintype.card ι - 1
    rw [← coe_linComplexityNat_eq_of_monomialFamily_subset hMG f, Nat.cast_lt]
  rw [heq]
  exact thm_null_set_nat hMG hGB

/-- In the multilinear coefficient space $(\iota \to \mathrm{Bool}) \to \mathbb{R}$, the set of
coefficient vectors $c$ whose pseudo-Boolean polynomial `evalCube c` has
$\mathrm{lc}_{\mathcal{G}}(\text{evalCube } c) < 2^{|\iota|} - |\iota| - 1$ has Lebesgue
measure $0$. -/
theorem volume_coeff_linComplexity_lt_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Set ((ι → Bool) → ℝ)}
    (hMG : monomialFamily ι ⊆ G) (hGB : G ⊆ booleanFamily ι) :
    volume {c : (ι → Bool) → ℝ |
      linComplexity G (evalCube c) <
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} = 0 := by
  classical
  have : Finite (booleanFamily ι) := (finite_booleanFamily ι).to_subtype
  have hsub :
      {c : (ι → Bool) → ℝ |
        linComplexity G (evalCube c) <
          ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} ⊆
      ⋃ p : Σ k : Fin (2 ^ Fintype.card ι - Fintype.card ι - 1), (Fin k.1 → booleanFamily ι),
        (((linTupleSubmodule p).comap evalCubeLinearEquiv.toLinearMap :
          Submodule ℝ ((ι → Bool) → ℝ)) : Set ((ι → Bool) → ℝ)) := by
    intro c hc
    change linComplexity G (evalCube c) <
      ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) at hc
    rw [← coe_linComplexityNat_eq_of_monomialFamily_subset hMG (evalCube c), Nat.cast_lt] at hc
    have hhas : HasLinearizationOfSize G (evalCube c) (linComplexityNat G (evalCube c)) :=
      hasLinearizationOfSize_linComplexityNat
        (hasLinearizationOfSize_mono hMG
          (hasLinearizationOfSize_monomialFamily_trivial_upper (evalCube c)))
    rcases hhas with ⟨L⟩
    refine Set.mem_iUnion.mpr
      ⟨⟨⟨linComplexityNat G (evalCube c), hc⟩, fun i ↦ ⟨L.g i, hGB (L.g_mem i)⟩⟩, ?_⟩
    exact mem_linSpanSubmodule_of_linearization L
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  have hne : (linTupleSubmodule p).comap evalCubeLinearEquiv.toLinearMap ≠ ⊤ := by
    intro htop
    apply linTupleSubmodule_ne_top p
    rw [eq_top_iff]
    intro f _
    have hmem : evalCubeLinearEquiv.symm f ∈
        (linTupleSubmodule p).comap evalCubeLinearEquiv.toLinearMap := by
      rw [htop]; trivial
    simpa [Submodule.mem_comap, evalCube_mobiusCoeff] using hmem
  exact Measure.addHaar_submodule volume
    ((linTupleSubmodule p).comap evalCubeLinearEquiv.toLinearMap) hne

/-- **Corollary 7** (multilinear polynomial coefficient form,
Section 2, `Binary-Linearizations.tex:272-276`):
for any family $\mathcal{M} \subseteq \mathcal{G} \subseteq \mathcal{B}$ and any probability
measure $\mu$ on the multilinear coefficient space $(\iota \to \mathrm{Bool}) \to \mathbb{R}$ that
is absolutely continuous with respect to Lebesgue measure ($\mu \ll \text{volume}$), a random
multilinear polynomial `evalCube c` satisfies
$\mathrm{lc}_{\mathcal{G}}(\text{evalCube } c) = 2^{|\iota|} - |\iota| - 1$ with
$\mu$-probability $1$. -/
theorem thm_random_polynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Set ((ι → Bool) → ℝ)}
    (hMG : monomialFamily ι ⊆ G) (hGB : G ⊆ booleanFamily ι)
    (μ : Measure ((ι → Bool) → ℝ)) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    μ {c : (ι → Bool) → ℝ |
      linComplexity G (evalCube c) =
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} = 1 := by
  let E : Set ((ι → Bool) → ℝ) :=
    {c : (ι → Bool) → ℝ |
      linComplexity G (evalCube c) =
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)}
  have hcompl : Eᶜ =
      {c : (ι → Bool) → ℝ |
        linComplexity G (evalCube c) <
          ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} := by
    ext c
    change ¬ linComplexity G (evalCube c) =
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) ↔
      linComplexity G (evalCube c) <
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)
    have hle : linComplexity G (evalCube c) ≤
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) :=
      (thm_monotone hMG (evalCube c)).trans (thm_trivial_upper (evalCube c))
    exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩
  have hnull : μ Eᶜ = 0 := hcompl ▸ hμ (volume_coeff_linComplexity_lt_eq_zero hMG hGB)
  refine le_antisymm (prob_le_one (μ := μ)) ?_
  calc
    (1 : ENNReal) = μ Set.univ := IsProbabilityMeasure.measure_univ.symm
    _ = μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
    _ = μ E := by rw [hnull, add_zero]

/-- **Corollary 7** (`MvPolynomial` evaluation form,
Section 2, `Binary-Linearizations.tex:272-276`):
for any family $\mathcal{M} \subseteq \mathcal{G} \subseteq \mathcal{B}$ and any probability
measure $\mu$ on the multilinear coefficient space $(\iota \to \mathrm{Bool}) \to \mathbb{R}$ that
is absolutely continuous with respect to Lebesgue measure ($\mu \ll \text{volume}$), evaluating the
squarefree polynomial `toMvPolynomial c` on $\{0, 1\}^\iota$ yields
$\mathrm{lc}_{\mathcal{G}}(\cdot) = 2^{|\iota|} - |\iota| - 1$ with $\mu$-probability $1$. -/
theorem thm_random_polynomial_mvPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Set ((ι → Bool) → ℝ)}
    (hMG : monomialFamily ι ⊆ G) (hGB : G ⊆ booleanFamily ι)
    (μ : Measure ((ι → Bool) → ℝ)) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    μ {c : (ι → Bool) → ℝ |
      linComplexity G (fun x : ι → Bool ↦
        MvPolynomial.eval (fun i ↦ (x i).toReal) (toMvPolynomial c)) =
          ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} = 1 := by
  have hEq : ∀ c : (ι → Bool) → ℝ,
      (fun x : ι → Bool ↦ MvPolynomial.eval (fun i ↦ (x i).toReal) (toMvPolynomial c)) =
        evalCube c := by
    intro c
    ext x
    rw [eval_toMvPolynomial, evalReal_toReal]
  simp_rw [hEq]
  exact thm_random_polynomial hMG hGB μ hμ

/-- **Corollary 7** (value-table distribution form,
Section 2, `Binary-Linearizations.tex:272-276`):
for any family $\mathcal{M} \subseteq \mathcal{G} \subseteq \mathcal{B}$ and any probability
measure $\mu$ on the function space $(\iota \to \mathrm{Bool}) \to \mathbb{R}$ that is absolutely
continuous with respect to Lebesgue measure, $\mathrm{lc}_{\mathcal{G}}(f) =
2^{|\iota|} - |\iota| - 1$ holds with $\mu$-probability $1$. -/
theorem thm_random_polynomial_valueSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Set ((ι → Bool) → ℝ)}
    (hMG : monomialFamily ι ⊆ G) (hGB : G ⊆ booleanFamily ι)
    (μ : Measure ((ι → Bool) → ℝ)) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    μ {f : (ι → Bool) → ℝ |
      linComplexity G f =
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} = 1 := by
  let E : Set ((ι → Bool) → ℝ) :=
    {f : (ι → Bool) → ℝ |
      linComplexity G f =
        ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)}
  have hcompl : Eᶜ =
      {f : (ι → Bool) → ℝ |
        linComplexity G f <
          ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)} := by
    ext f
    change ¬ linComplexity G f = ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) ↔
      linComplexity G f < ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞)
    have hle : linComplexity G f ≤ ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) :=
      (thm_monotone hMG f).trans (thm_trivial_upper f)
    exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩
  have hnull : μ Eᶜ = 0 := hcompl ▸ hμ (thm_null_set hMG hGB)
  refine le_antisymm (prob_le_one (μ := μ)) ?_
  calc
    (1 : ENNReal) = μ Set.univ := IsProbabilityMeasure.measure_univ.symm
    _ = μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
    _ = μ E := by rw [hnull, add_zero]

end RandomPolynomials

/-! ### Proposition 4: Monomial Characterization -/

section MonomialComplexity

private lemma mobiusCoeff_add {ι : Type*} [Fintype ι]
    (f g : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (f + g) α = mobiusCoeff f α + mobiusCoeff g α :=
  congr_fun (evalCubeLinearEquiv.symm.map_add f g) α

private lemma mobiusCoeff_sub {ι : Type*} [Fintype ι]
    (f g : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (f - g) α = mobiusCoeff f α - mobiusCoeff g α :=
  congr_fun (evalCubeLinearEquiv.symm.map_sub f g) α

private lemma mobiusCoeff_smul {ι : Type*} [Fintype ι]
    (c : ℝ) (f : (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (c • f) α = c * mobiusCoeff f α :=
  congr_fun (evalCubeLinearEquiv.symm.map_smul c f) α

private lemma mobiusCoeff_finset_sum {ι γ : Type*} [Fintype ι]
    (s : Finset γ) (F : γ → (ι → Bool) → ℝ) (α : ι → Bool) :
    mobiusCoeff (∑ r ∈ s, F r) α = ∑ r ∈ s, mobiusCoeff (F r) α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change evalCubeLinearEquiv.symm 0 α = 0
    rw [map_zero, Pi.zero_apply]
  | insert r s hr ih =>
    rw [Finset.sum_insert hr, mobiusCoeff_add, ih, Finset.sum_insert hr]

/-- The finite set of multilinear exponents $\alpha : \iota \to \mathrm{Bool}$ of degree at least
$2$ for which the unique multilinear polynomial of $f$ has a nonzero coefficient
$\text{mobiusCoeff } f\;\alpha \ne 0$. -/
noncomputable def highDegSupport {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) : Finset (ι → Bool) := by
  classical
  exact (highDegExponents ι).filter (fun α ↦ mobiusCoeff f α ≠ 0)

@[simp]
lemma mem_highDegSupport_iff {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} {α : ι → Bool} :
    α ∈ highDegSupport f ↔ 2 ≤ monomialDeg α ∧ mobiusCoeff f α ≠ 0 := by
  classical simp [highDegSupport]

/-- The Möbius (multilinear) coefficients of a monomial $g_{I,\varnothing}$ are $1$ at
$\alpha = \chi(I)$ and $0$ elsewhere. -/
lemma mobiusCoeff_monomialFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (α : ι → Bool) :
    mobiusCoeff (monomialFn I) α = if α = charVec I then 1 else 0 := by
  have heval : evalCube (fun β : ι → Bool ↦ if β = charVec I then (1 : ℝ) else 0) =
      monomialFn I := by
    ext x
    rw [evalCube_eq_sum, Finset.sum_filter, monomialFn_eq_ite]
    rw [Finset.sum_eq_single (charVec I)]
    · simp only [↓reduceIte]
      have hiff : charVec I ≤ x ↔ ∀ i ∈ I, x i = true := by
        constructor
        · intro hle i hi
          have hi' := hle i
          simp only [charVec_apply, hi, decide_true] at hi'
          cases hxi : x i
          · rw [hxi] at hi'
            exact False.elim ((by decide : ¬ (true ≤ false)) hi')
          · rfl
        · intro h i
          by_cases hi : i ∈ I <;> simp [charVec_apply, hi, h i]
      simp [hiff]
    · intro β _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have h := congr_fun (mobiusCoeff_evalCube
    (fun β : ι → Bool ↦ if β = charVec I then (1 : ℝ) else 0)) α
  simpa [heval] using h

/-- Natural-number version of **Proposition 4** (Section 2,
`Binary-Linearizations.tex:213-218`): $\mathrm{lc}_{\mathcal{M}}(f)$ equals the
number of degree-$\ge 2$ monomials with nonzero coefficient in the unique multilinear polynomial
representing $f$. -/
theorem linComplexityNat_monomialFamily_eq {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    linComplexityNat (monomialFamily ι) f = (highDegSupport f).card := by
  classical
  have hupper : HasLinearizationOfSize (monomialFamily ι) f (highDegSupport f).card :=
    hasLinearizationOfSize_monomialFamily_of_highDeg_support f (highDegSupport f) fun _ hdeg hne ↦
      mem_highDegSupport_iff.mpr ⟨hdeg, hne⟩
  refine le_antisymm (linComplexityNat_le_of_hasLinearizationOfSize hupper) ?_
  rw [le_linComplexityNat_iff hupper]
  intro k ⟨L⟩
  choose I hI using L.g_mem
  have hsub : highDegSupport f ⊆ Finset.univ.image (fun r : Fin k ↦ charVec (I r)) := by
    intro α hα
    rcases mem_highDegSupport_iff.mp hα with ⟨hdeg, hne⟩
    have hf_eq : f = affineFn L.a L.β + ∑ r : Fin k, L.b r • monomialFn (I r) := by
      ext x
      rw [L.eq_linearization x, Pi.add_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hI r, Pi.smul_apply, smul_eq_mul]
    have hmob : mobiusCoeff f α =
        mobiusCoeff (affineFn L.a L.β) α +
          ∑ r : Fin k, L.b r * mobiusCoeff (monomialFn (I r)) α := by
      have h1 := congr_arg (fun h ↦ mobiusCoeff h α) hf_eq
      rw [mobiusCoeff_add, mobiusCoeff_finset_sum] at h1
      rw [h1]; congr 1
      exact Finset.sum_congr rfl fun r _ ↦ mobiusCoeff_smul (L.b r) (monomialFn (I r)) α
    have haff : IsAffine (affineFn L.a L.β) := ⟨L.a, L.β, fun _ ↦ rfl⟩
    have haff0 : mobiusCoeff (affineFn L.a L.β) α = 0 :=
      isAffine_iff_isAffinePoly_mobiusCoeff.mp haff α hdeg
    rw [haff0, zero_add] at hmob
    rw [hmob] at hne
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [mobiusCoeff_monomialFn] at hr
    split_ifs at hr with heq
    · subst heq; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    · exact False.elim (hr (mul_zero _))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- **Proposition 4** (Section 2,
`Binary-Linearizations.tex:213-218`):
For every pseudo-Boolean function $f : \{0, 1\}^\iota \to \mathbb{R}$,
$\mathrm{lc}_{\mathcal{M}}(f)$ equals the number of monomials of degree at least $2$ with a
nonzero coefficient in the unique multilinear polynomial representing $f$. -/
theorem thm_monomial_lc {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    linComplexity (monomialFamily ι) f = ((highDegSupport f).card : ℕ∞) := by
  rw [← coe_linComplexityNat_eq_of_monomialFamily_subset Set.Subset.rfl f,
    linComplexityNat_monomialFamily_eq]

/-- Bridge between `(highDegSupport f).card` and the number of degree-$\ge 2$ support monomials of
the squarefree `MvPolynomial` `toMvPolynomial (mobiusCoeff f)`. -/
theorem card_highDegSupport_eq_card_mvPolynomial_highDeg {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    (highDegSupport f).card =
      (by classical exact ((toMvPolynomial (mobiusCoeff f)).support.filter
        (fun m : ι →₀ ℕ ↦ 2 ≤ ∑ i : ι, m i)).card) := by
  classical
  have hdeg_boolExp : ∀ α : ι → Bool, (∑ i : ι, boolExp α i) = monomialDeg α := by
    intro α
    rw [monomialDeg_def, Finset.card_eq_sum_ones,
      ← Finset.sum_subset (Finset.subset_univ (BooleanFunction.boolSupport α))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [boolExp_apply, BooleanFunction.mem_boolSupport_iff.mp hi]
    · intro i _ hi
      rw [BooleanFunction.mem_boolSupport_iff] at hi
      simp [boolExp_apply, hi]
  refine Finset.card_bij (fun α _ ↦ boolExp α) ?_ ?_ ?_
  · intro α hα
    rcases mem_highDegSupport_iff.mp hα with ⟨hdeg, hne⟩
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff, coeff_toMvPolynomial_boolExp,
      hdeg_boolExp]
    exact ⟨hne, hdeg⟩
  · intro α₁ _ α₂ _ h
    ext i
    have hi : boolExp α₁ i = boolExp α₂ i := congr_arg (fun m : ι →₀ ℕ ↦ m i) h
    rw [boolExp_apply, boolExp_apply] at hi
    cases h1 : α₁ i <;> cases h2 : α₂ i <;> simp_all
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hms, hmdeg⟩
    have hm1 : ∀ i : ι, m i ≤ 1 :=
      toMvPolynomial_mem_multilinearSubmodule (mobiusCoeff f) m hms
    let α : ι → Bool := fun i ↦ decide (m i = 1)
    have hαm : boolExp α = m := by
      ext i
      have hi : m i = 0 ∨ m i = 1 := by have := hm1 i; omega
      rcases hi with h | h <;> simp [α, h]
    refine ⟨α, mem_highDegSupport_iff.mpr ?_, hαm⟩
    rw [← hdeg_boolExp α, ← coeff_toMvPolynomial_boolExp (mobiusCoeff f) α, hαm]
    exact ⟨hmdeg, MvPolynomial.mem_support_iff.mp hms⟩

/-- Every pseudo-Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ admits a unique
multilinear polynomial $p \in \mathbb{R}[X_i : i \in \iota]$ agreeing with $f$ on
$\{0, 1\}^\iota$. -/
theorem existsUnique_multilinear_mvPolynomial_eval_eq {ι : Type*} [Finite ι]
    (f : (ι → Bool) → ℝ) :
    ∃! p : MvPolynomial ι ℝ,
      p ∈ multilinearSubmodule ∧
        ∀ x : ι → Bool, MvPolynomial.eval (fun i ↦ (x i).toReal) p = f x := by
  have := Fintype.ofFinite ι
  refine ⟨toMvPolynomial (mobiusCoeff f),
    ⟨toMvPolynomial_mem_multilinearSubmodule _, fun x ↦ ?_⟩, ?_⟩
  · rw [eval_toMvPolynomial, evalReal_toReal, evalCube_mobiusCoeff]
  · rintro q ⟨hq, hqeval⟩
    let c : (ι → Bool) → ℝ := multilinearEquiv.symm ⟨q, hq⟩
    have hq_eq : toMvPolynomial c = q :=
      congr_arg Subtype.val (multilinearEquiv.apply_symm_apply ⟨q, hq⟩)
    have heval_c : evalCube c = f := by
      ext x
      rw [← evalReal_toReal, ← eval_toMvPolynomial, hq_eq]
      exact hqeval x
    have hc : c = mobiusCoeff f := by
      rw [← heval_c, mobiusCoeff_evalCube]
    rw [← hc, hq_eq]

/-- **Proposition 4 (`MvPolynomial` form, , Section 2,
`Binary-Linearizations.tex:213-218`)**:
for any $f : \{0, 1\}^\iota \to \mathbb{R}$ and the unique multilinear polynomial $p$ agreeing
with $f$ on $\{0, 1\}^\iota$, $\mathrm{lc}_{\mathcal{M}}(f)$ equals the number of degree-$\ge 2$
monomials in $\mathrm{supp}(p)$. -/
theorem thm_monomial_lc_of_mvPolynomial {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) {p : MvPolynomial ι ℝ}
    (hp : p ∈ multilinearSubmodule)
    (heval : ∀ x : ι → Bool, MvPolynomial.eval (fun i ↦ (x i).toReal) p = f x) :
    linComplexity (monomialFamily ι) f =
      (((by classical exact
        (p.support.filter fun m : ι →₀ ℕ ↦ 2 ≤ ∑ i : ι, m i).card : ℕ)) : ℕ∞) := by
  obtain ⟨_, -, huniq⟩ := existsUnique_multilinear_mvPolynomial_eval_eq f
  have hpq : p = toMvPolynomial (mobiusCoeff f) := by
    have h1 := huniq p ⟨hp, heval⟩
    have h2 := huniq (toMvPolynomial (mobiusCoeff f))
      ⟨toMvPolynomial_mem_multilinearSubmodule _, fun x ↦ by
        rw [eval_toMvPolynomial, evalReal_toReal, evalCube_mobiusCoeff]⟩
    exact h1.trans h2.symm
  rw [hpq, thm_monomial_lc, card_highDegSupport_eq_card_mvPolynomial_highDeg]

/-- **Proposition 4** (Section 2,
`Binary-Linearizations.tex:213-218`):
for every pseudo-Boolean function $f : \{0, 1\}^\iota \to \mathbb{R}$, there exists a unique
multilinear polynomial $p$ agreeing with $f$ on $\{0, 1\}^\iota$; $\mathrm{lc}_{\mathcal{M}}(f)$
equals the number of degree-$\ge 2$ monomials in $\mathrm{supp}(p)$, and in particular
$\mathrm{lc}_{\mathcal{M}}(f) \le 2^{|\iota|} - |\iota| - 1$. -/
theorem thm_lc_monomials {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    ∃! p : MvPolynomial ι ℝ,
      p ∈ multilinearSubmodule ∧
        (∀ x : ι → Bool, MvPolynomial.eval (fun i ↦ (x i).toReal) p = f x) ∧
        linComplexity (monomialFamily ι) f =
          (((by classical exact
            (p.support.filter fun m : ι →₀ ℕ ↦ 2 ≤ ∑ i : ι, m i).card : ℕ)) : ℕ∞) ∧
        linComplexity (monomialFamily ι) f ≤
          ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, ⟨hp_mem, hp_eval⟩, hp_uniq⟩ := existsUnique_multilinear_mvPolynomial_eval_eq f
  refine ⟨p, ⟨hp_mem, hp_eval, thm_monomial_lc_of_mvPolynomial f hp_mem hp_eval,
    thm_trivial_upper f⟩, ?_⟩
  rintro q ⟨hq_mem, hq_eval, -, -⟩
  exact hp_uniq q ⟨hq_mem, hq_eval⟩

end MonomialComplexity

/-! ### Proposition 5: Finiteness Characterization -/

section FinitenessCharacterization

/-- Any function with finite linearization complexity $\mathrm{lc}_{\mathcal{G}}(f) < \infty$
admits a linearization of some finite size $k : \mathbb{N}$ over $\mathcal{G}$. -/
lemma hasLinearizationOfSize_of_linComplexity_lt_top {ι : Type*} [Fintype ι]
    {G : Set ((ι → Bool) → ℝ)} {f : (ι → Bool) → ℝ}
    (h : linComplexity G f < ⊤) :
    ∃ k : ℕ, HasLinearizationOfSize G f k := by
  by_contra hnone
  have hemp : {k : ℕ | HasLinearizationOfSize G f k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp hnone)
  have htop : linComplexity G f = ⊤ := by
    rw [linComplexity_def, hemp, Set.image_empty, sInf_empty]
  exact h.ne htop

/-- **Proposition 5** (Section 2, `Binary-Linearizations.tex:233-241`):
for a family $\mathcal{G}$ of functions mapping $\{0, 1\}^\iota \to \mathbb{R}$,
$\mathrm{lc}_{\mathcal{G}}(f) < \infty$ holds for all $f : \{0, 1\}^\iota \to \mathbb{R}$ if and
only if $\mathrm{lc}_{\mathcal{G}}(g_{I,\varnothing}) < \infty$ holds for all
$I \subseteq \iota$. -/
theorem thm_lc_finite {ι : Type*} [Fintype ι] (G : Set ((ι → Bool) → ℝ)) :
    (∀ f : (ι → Bool) → ℝ, linComplexity G f < ⊤) ↔
      ∀ I : Finset ι, linComplexity G (monomialFn I) < ⊤ := by
  classical
  refine ⟨fun h I ↦ h (monomialFn I), fun hmon f ↦ ?_⟩
  choose k hk using fun α : ι → Bool ↦
    hasLinearizationOfSize_of_linComplexity_lt_top (hmon (BooleanFunction.boolSupport α))
  let L : ∀ α : ι → Bool, Linearization G (monomialFn (BooleanFunction.boolSupport α)) (k α) :=
    fun α ↦ Classical.choice (hk α)
  let K : ℕ := Fintype.card (Σ α : ι → Bool, Fin (k α))
  let e : (Σ α : ι → Bool, Fin (k α)) ≃ Fin K := Fintype.equivFin _
  let a : ι → ℝ := fun i ↦ ∑ α : ι → Bool, mobiusCoeff f α * (L α).a i
  let β : ℝ := ∑ α : ι → Bool, mobiusCoeff f α * (L α).β
  let b : Fin K → ℝ := fun r ↦ mobiusCoeff f (e.symm r).1 * (L (e.symm r).1).b (e.symm r).2
  let g : Fin K → (ι → Bool) → ℝ := fun r ↦ (L (e.symm r).1).g (e.symm r).2
  have heq : ∀ x : ι → Bool, f x = affineFn a β x + ∑ r : Fin K, b r * g r x := by
    intro x
    have hf_exp : f x =
        ∑ α : ι → Bool, mobiusCoeff f α * monomialFn (BooleanFunction.boolSupport α) x := by
      have hev : f x = evalCube (mobiusCoeff f) x := by rw [evalCube_mobiusCoeff]
      rw [hev, ← evalReal_toReal, evalReal_eq_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [monomialFn_def]
    have haff : affineFn a β x =
        ∑ α : ι → Bool, mobiusCoeff f α * affineFn (L α).a (L α).β x := by
      rw [affineFn_def]
      have hlin : (∑ i : ι, a i * (x i).toReal) =
          ∑ α : ι → Bool, mobiusCoeff f α * ∑ i : ι, (L α).a i * (x i).toReal := by
        simp only [a, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hlin]
      dsimp only [β]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [affineFn_def]
      ring
    have haux : (∑ r : Fin K, b r * g r x) =
        ∑ α : ι → Bool, mobiusCoeff f α * ∑ j : Fin (k α), (L α).b j * (L α).g j x := by
      rw [Fintype.sum_equiv e.symm _
        (fun p : (Σ α : ι → Bool, Fin (k α)) ↦
          mobiusCoeff f p.1 * ((L p.1).b p.2 * (L p.1).g p.2 x))
        (fun _ ↦ by dsimp [b, g]; ring)]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hf_exp, haff, haux, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_add, ← (L α).eq_linearization x]
  have hlin : HasLinearizationOfSize G f K :=
    ⟨⟨a, β, b, g, fun r ↦ (L (e.symm r).1).g_mem (e.symm r).2, heq⟩⟩
  exact (linComplexity_le_of_hasLinearizationOfSize hlin).trans_lt (ENat.natCast_lt_top K)

end FinitenessCharacterization

/-! ### Section 1 Example and Exponential Separation Between $\mathcal{M}$ and $\mathcal{C}$ -/

section SeparationExample

/-- General-$n$ OR function $f(x) = 1 - \prod_{j \in \iota} (1 - x_j) =
1 - g_{\varnothing, \iota}(x)$ extending the Section 1 example to arbitrary dimension
(Section 1, `Binary-Linearizations.tex:145-151`). -/
def orComplementFn (ι : Type*) [Fintype ι] (x : ι → Bool) : ℝ :=
  1 - complementProduct ∅ Finset.univ x

lemma orComplementFn_eq_ite {ι : Type*} [Fintype ι] (x : ι → Bool) :
    orComplementFn ι x = if x = zeroVec ι then 0 else 1 := by
  classical
  unfold orComplementFn
  rw [complementProduct_eq_ite]
  by_cases hx : x = zeroVec ι
  · simp [hx]
  · simp only [hx, ↓reduceIte, sub_eq_self, ite_eq_right_iff, one_ne_zero, imp_false, not_and,
      Finset.notMem_empty, IsEmpty.forall_iff, true_implies, not_forall, Finset.mem_univ]
    by_contra! h
    exact hx (funext h.2)

private lemma mobiusCoeff_orComplementFn_of_pos {ι : Type*} [Fintype ι]
    {α : ι → Bool} (hpos : 0 < monomialDeg α) :
    mobiusCoeff (orComplementFn ι) α = -((-1 : ℝ) ^ monomialDeg α) := by
  classical
  have hdecomp : orComplementFn ι =
      evalCube (constPoly 1) - (fun β : ι → Bool ↦ if β = zeroVec ι then (1 : ℝ) else 0) := by
    ext x
    rw [Pi.sub_apply, evalCube_constPoly, orComplementFn_eq_ite]
    split_ifs <;> ring
  rw [hdecomp, mobiusCoeff_sub, mobiusCoeff_evalCube,
    constPoly_of_monomialDeg_pos 1 hpos, zero_sub]
  congr 1
  rw [mobiusCoeff_def, Finset.sum_eq_single (zeroVec ι)]
  · simp
  · intro β _ hne; simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Bool.false_le _⟩))

/-- For any finite variable index set $\iota$ with $|\iota| \ge 2$, `orComplementFn ι` has
$\mathrm{lc}_{\mathcal{C}}(\text{orComplementFn }\iota) = 1$. -/
theorem linComplexity_complementProductFamily_orComplementFn {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) :
    linComplexity (complementProductFamily ι) (orComplementFn ι) = 1 := by
  classical
  have hle : linComplexity (complementProductFamily ι) (orComplementFn ι) ≤ (1 : ℕ∞) := by
    refine linComplexity_le_of_hasLinearizationOfSize ?_
    refine ⟨⟨0, 1, fun _ ↦ -1, fun _ ↦ complementProduct ∅ Finset.univ,
      fun _ ↦ ⟨∅, Finset.univ, rfl⟩, fun x ↦ ?_⟩⟩
    unfold orComplementFn
    rw [affineFn_def]
    simp [sub_eq_add_neg]
  have hne0 : linComplexity (complementProductFamily ι) (orComplementFn ι) ≠ 0 := by
    rw [Ne, thm_zero_affine, isAffine_iff_nonlinearPart_eq_zero]
    intro h0
    have hval := congr_fun h0 (fun _ ↦ true)
    have h0_zero : orComplementFn ι (zeroVec ι) = 0 := by simp [orComplementFn_eq_ite]
    have h0_unit : ∀ i : ι, orComplementFn ι (unitExp i) = 1 := by
      intro i
      rw [orComplementFn_eq_ite]
      have hne : unitExp i ≠ zeroVec ι := fun heq ↦ by have hi := congr_fun heq i; simp at hi
      simp [hne]
    have h0_true : orComplementFn ι (fun _ ↦ true) = 1 := by
      rw [orComplementFn_eq_ite]
      obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      have hne : (fun _ : ι ↦ true) ≠ zeroVec ι := fun heq ↦ by
        have hi := congr_fun heq i₀; simp at hi
      simp [hne]
    rw [nonlinearPart_def] at hval
    simp only [h0_true, h0_zero, h0_unit, sub_zero, Bool.toReal_true, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply] at hval
    have hge2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne0)

/-- For every finite variable index type $\iota$, `orComplementFn ι` attains the maximum possible
monomial linearization complexity $\mathrm{lc}_{\mathcal{M}}(\text{orComplementFn }\iota) =
2^{|\iota|} - |\iota| - 1$, establishing the exponential separation between
$\mathrm{lc}_{\mathcal{M}}$ and $\mathrm{lc}_{\mathcal{C}}$
(Section 1, `Binary-Linearizations.tex:151`). -/
theorem linComplexity_monomialFamily_orComplementFn (ι : Type*) [Fintype ι] :
    linComplexity (monomialFamily ι) (orComplementFn ι) =
      ((2 ^ Fintype.card ι - Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  rw [thm_monomial_lc]
  have hsupp : highDegSupport (orComplementFn ι) = highDegExponents ι := by
    ext α
    rw [mem_highDegSupport_iff, mem_highDegExponents_iff]
    refine ⟨fun h ↦ h.1, fun hdeg ↦ ⟨hdeg, ?_⟩⟩
    rw [mobiusCoeff_orComplementFn_of_pos (by omega)]
    exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  rw [hsupp, card_highDegExponents]

/-- The $3$-variable example function from Section 1 (`Binary-Linearizations.tex:145-149`):
$f(x) = x_1 x_2 + x_1 x_3 + x_2 x_3 - x_1 x_2 x_3$. -/
def exampleFn3 (x : Fin 3 → Bool) : ℝ :=
  (x 0).toReal * (x 1).toReal + (x 0).toReal * (x 2).toReal +
    (x 1).toReal * (x 2).toReal - (x 0).toReal * (x 1).toReal * (x 2).toReal

/-- Section 1 identity:
$f(x) = x_1 + x_2 + x_3 - 1 + (1 - x_1)(1 - x_2)(1 - x_3)$ on $\{0, 1\}^3$. -/
lemma exampleFn3_eq_affine_add_complementProduct (x : Fin 3 → Bool) :
    exampleFn3 x =
      (x 0).toReal + (x 1).toReal + (x 2).toReal - 1 +
        complementProduct ∅ Finset.univ x := by
  unfold exampleFn3
  rw [complementProduct_def, Finset.prod_empty, one_mul, Fin.prod_univ_three]
  ring

private lemma exampleFn3_eq_affineFn_sub_orComplementFn :
    exampleFn3 = affineFn (fun _ : Fin 3 ↦ (1 : ℝ)) 0 - orComplementFn (Fin 3) := by
  ext x
  rw [Pi.sub_apply, exampleFn3_eq_affine_add_complementProduct x, affineFn_def]
  unfold orComplementFn
  rw [Fin.sum_univ_three]
  ring

/-- The Section 1 example has $\mathrm{lc}_{\mathcal{C}}(f) = 1$. -/
theorem linComplexity_complementProductFamily_exampleFn3 :
    linComplexity (complementProductFamily (Fin 3)) exampleFn3 = 1 := by
  have hle : linComplexity (complementProductFamily (Fin 3)) exampleFn3 ≤ (1 : ℕ∞) := by
    refine linComplexity_le_of_hasLinearizationOfSize ?_
    refine ⟨⟨fun _ ↦ 1, -1, fun _ ↦ 1, fun _ ↦ complementProduct ∅ Finset.univ,
      fun _ ↦ ⟨∅, Finset.univ, rfl⟩, fun x ↦ ?_⟩⟩
    rw [exampleFn3_eq_affine_add_complementProduct x, affineFn_def,
      Fin.sum_univ_three, Fin.sum_univ_one]
    ring
  have hne0 : linComplexity (complementProductFamily (Fin 3)) exampleFn3 ≠ 0 := by
    rw [Ne, thm_zero_affine, isAffine_iff_nonlinearPart_eq_zero]
    intro h0
    have hval := congr_fun h0 (fun _ ↦ true)
    simp only [Pi.zero_apply] at hval
    have htrue : nonlinearPart exampleFn3 (fun _ ↦ true) = 2 := by
      rw [nonlinearPart_def, Fin.sum_univ_three]
      unfold exampleFn3
      simp [unitExp_def]
      norm_num
    linarith
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne0)

/-- The Section 1 example has $\mathrm{lc}_{\mathcal{M}}(f) = 4$. -/
theorem linComplexity_monomialFamily_exampleFn3 :
    linComplexity (monomialFamily (Fin 3)) exampleFn3 = 4 := by
  rw [thm_monomial_lc]
  have hsupp : highDegSupport exampleFn3 = highDegExponents (Fin 3) := by
    ext α
    rw [mem_highDegSupport_iff, mem_highDegExponents_iff]
    refine ⟨fun h ↦ h.1, fun hdeg ↦ ⟨hdeg, ?_⟩⟩
    have haff : IsAffine (affineFn (fun _ : Fin 3 ↦ (1 : ℝ)) 0) :=
      ⟨fun _ ↦ 1, 0, fun _ ↦ rfl⟩
    have haff0 : mobiusCoeff (affineFn (fun _ : Fin 3 ↦ (1 : ℝ)) 0) α = 0 :=
      isAffine_iff_isAffinePoly_mobiusCoeff.mp haff α hdeg
    rw [exampleFn3_eq_affineFn_sub_orComplementFn, mobiusCoeff_sub, haff0,
      mobiusCoeff_orComplementFn_of_pos (by omega), zero_sub, neg_neg]
    exact pow_ne_zero _ (by norm_num)
  rw [hsupp, card_highDegExponents]
  norm_num

end SeparationExample

/-! ### Partial Sum Sets $\mathrm{pss}(w)$ and Theorem 8 (`thm_arbitrary`) -/

section ArbitraryFunctions

/-- The partial sum set $\mathrm{pss}(w) = \{\sum_{i \in I} w_i \mid I \subseteq
\{1, \dots, k\}\}$ of a vector $w \in \mathbb{R}^k$
(Section 2, `Binary-Linearizations.tex:284-285`). -/
def partialSumSet {k : ℕ} (w : Fin k → ℝ) : Set ℝ :=
  {s : ℝ | ∃ I : Finset (Fin k), s = ∑ i ∈ I, w i}

@[simp]
lemma mem_partialSumSet_iff {k : ℕ} {w : Fin k → ℝ} {s : ℝ} :
    s ∈ partialSumSet w ↔ ∃ I : Finset (Fin k), s = ∑ i ∈ I, w i := Iff.rfl

lemma zero_mem_partialSumSet {k : ℕ} (w : Fin k → ℝ) :
    (0 : ℝ) ∈ partialSumSet w := ⟨∅, by simp⟩

/-- For $k = 0$, $\mathrm{pss}(w) = \{0\}$ (Section 2, `Binary-Linearizations.tex:285`). -/
@[simp]
lemma partialSumSet_zero (w : Fin 0 → ℝ) :
    partialSumSet w = {0} := by
  ext s
  simp only [mem_partialSumSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨∅, by simp [h]⟩⟩
  rintro ⟨I, rfl⟩
  rw [Subsingleton.elim I ∅, Finset.sum_empty]

/-- The range $Y = \{\widetilde{f}(x) \mid x \in \{0, 1\}^\iota\}$ of the nonlinear part of $f$
(Section 2, Theorem 8, , `Binary-Linearizations.tex:289`). -/
def nonlinearRange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : Set ℝ :=
  Set.range (nonlinearPart f)

/-- The subfamily $\mathcal{B}_0 = \{g \in \mathcal{B} \mid \widetilde{g} = g\}$ of Boolean
functions with zero affine part ($g(\mathbb{O}) = g(\mathbbm{e}^i) = 0$). -/
def pureNonlinearBooleanFamily (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set ((ι → Bool) → ℝ) :=
  {g ∈ booleanFamily ι | nonlinearPart g = g}

lemma pureNonlinearBooleanFamily_subset_booleanFamily {ι : Type*} [Fintype ι] [DecidableEq ι] :
    pureNonlinearBooleanFamily ι ⊆ booleanFamily ι :=
  fun _ hg ↦ hg.1

/-- Given $w \in \mathbb{R}^k$ with $\mathrm{pss}(w) \supseteq Y$, the indicator construction
from the proof of Theorem 8 (`Binary-Linearizations.tex:293-308`) produces a size-$k$
linearization of $f$ over $\mathcal{B}_0 \subseteq \mathcal{B}$. -/
theorem hasLinearizationOfSize_pureNonlinearBooleanFamily_of_nonlinearRange_subset
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {k : ℕ} {w : Fin k → ℝ}
    (hw : nonlinearRange f ⊆ partialSumSet w) :
    HasLinearizationOfSize (pureNonlinearBooleanFamily ι) f k := by
  classical
  have hex : ∀ x : ι → Bool, ∃ I : Finset (Fin k), nonlinearPart f x = ∑ i ∈ I, w i :=
    fun x ↦ hw ⟨x, rfl⟩
  choose I_raw hI_raw using hex
  let I : (ι → Bool) → Finset (Fin k) :=
    fun x ↦ if nonlinearPart f x = 0 then ∅ else I_raw x
  have hI : ∀ x : ι → Bool, nonlinearPart f x = ∑ i ∈ I x, w i := by
    intro x; dsimp [I]
    split_ifs with h0
    · simp [h0]
    · exact hI_raw x
  let g : Fin k → (ι → Bool) → ℝ := fun i x ↦ if i ∈ I x then 1 else 0
  have hg_zero : ∀ i : Fin k, g i (zeroVec ι) = 0 := fun i ↦ by
    simp [g, I, nonlinearPart_zeroVec]
  have hg_unit : ∀ (i : Fin k) (j : ι), g i (unitExp j) = 0 := fun i j ↦ by
    simp [g, I, nonlinearPart_unitExp]
  have hg_mem : ∀ i : Fin k, g i ∈ pureNonlinearBooleanFamily ι := by
    intro i
    refine ⟨fun x ↦ by dsimp [g]; split_ifs <;> simp, ?_⟩
    ext x; rw [nonlinearPart_def]; simp [hg_zero i, hg_unit i]
  have hnl : HasLinearizationOfSize (pureNonlinearBooleanFamily ι) (nonlinearPart f) k := by
    refine ⟨⟨0, 0, w, g, hg_mem, fun x ↦ ?_⟩⟩
    have haff0 : affineFn (0 : ι → ℝ) 0 x = 0 := by simp [affineFn_def]
    rw [haff0, zero_add, hI x]
    dsimp [g]
    rw [← Finset.sum_subset (Finset.subset_univ (I x)) (fun i _ hi ↦ by simp [hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  exact (hasLinearizationOfSize_nonlinearPart_iff
    (pureNonlinearBooleanFamily ι) f k).mp hnl

/-- **Forward direction of Theorem 8 (,
`Binary-Linearizations.tex:287-308`)**:
if $w \in \mathbb{R}^k$ satisfies $\mathrm{pss}(w) \supseteq Y$, then $f$ admits a size-$k$
linearization over $\mathcal{B}$. -/
theorem hasLinearizationOfSize_booleanFamily_of_nonlinearRange_subset
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {k : ℕ} {w : Fin k → ℝ}
    (hw : nonlinearRange f ⊆ partialSumSet w) :
    HasLinearizationOfSize (booleanFamily ι) f k :=
  hasLinearizationOfSize_mono pureNonlinearBooleanFamily_subset_booleanFamily
    (hasLinearizationOfSize_pureNonlinearBooleanFamily_of_nonlinearRange_subset hw)

/-- **Theorem 8 upper bound (, `Binary-Linearizations.tex:287-308`)**:
for every $w \in \mathbb{R}^k$ with $\mathrm{pss}(w) \supseteq Y$,
$\mathrm{lc}_{\mathcal{B}}(f) \le k$. -/
theorem thm_arbitrary_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {k : ℕ} {w : Fin k → ℝ}
    (hw : nonlinearRange f ⊆ partialSumSet w) :
    linComplexity (booleanFamily ι) f ≤ (k : ℕ∞) :=
  linComplexity_le_of_hasLinearizationOfSize
    (hasLinearizationOfSize_booleanFamily_of_nonlinearRange_subset hw)

theorem linComplexityNat_booleanFamily_le_of_nonlinearRange_subset
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {k : ℕ} {w : Fin k → ℝ}
    (hw : nonlinearRange f ⊆ partialSumSet w) :
    linComplexityNat (booleanFamily ι) f ≤ k :=
  linComplexityNat_le_of_hasLinearizationOfSize
    (hasLinearizationOfSize_booleanFamily_of_nonlinearRange_subset hw)

/-- Universal range-cardinality bound: $\mathrm{lc}_{\mathcal{B}}(f)$ is at most the number
of distinct values taken by $\widetilde{f}$. -/
theorem linComplexityNat_booleanFamily_le_card_nonlinearRange
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    linComplexityNat (booleanFamily ι) f ≤
      (by classical exact (Finset.univ.image (nonlinearPart f)).card) := by
  classical
  let Y_fin : Finset ℝ := Finset.univ.image (nonlinearPart f)
  let e : Fin Y_fin.card ≃ Y_fin := Y_fin.equivFin.symm
  let w : Fin Y_fin.card → ℝ := fun i ↦ (e i).1
  refine linComplexityNat_booleanFamily_le_of_nonlinearRange_subset (w := w) ?_
  rintro _ ⟨x, rfl⟩
  have hmem : nonlinearPart f x ∈ Y_fin :=
    Finset.mem_image_of_mem (nonlinearPart f) (Finset.mem_univ x)
  exact ⟨{e.symm ⟨nonlinearPart f x, hmem⟩}, by simp [w]⟩

/-- **Repaired Exact Characterization 1 (`thm_arbitrary_pureNonlinear`)**:
a function $f$ admits a size-$k$ linearization over $\mathcal{B}_0 = \{g \in \mathcal{B} \mid
\widetilde{g} = g\}$ if and only if there exists $w \in \mathbb{R}^k$ with
$\mathrm{pss}(w) \supseteq Y$. -/
theorem hasLinearizationOfSize_pureNonlinearBooleanFamily_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (k : ℕ) :
    HasLinearizationOfSize (pureNonlinearBooleanFamily ι) f k ↔
      ∃ w : Fin k → ℝ, nonlinearRange f ⊆ partialSumSet w := by
  classical
  constructor
  · rintro ⟨L⟩
    refine ⟨L.b, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hf_eq : f = affineFn L.a L.β + ∑ i : Fin k, L.b i • L.g i := by
      ext y; simp [L.eq_linearization y, Finset.sum_apply, smul_eq_mul]
    have hnl : nonlinearPart f x = ∑ i : Fin k, L.b i * L.g i x := by
      have h1 := congr_fun (congr_arg nonlinearPart hf_eq) x
      rw [nonlinearPart_add, nonlinearPart_affineFn, Pi.add_apply, Pi.zero_apply, zero_add,
        nonlinearPart_finset_sum, Finset.sum_apply] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nonlinearPart_smul, (L.g_mem i).2, Pi.smul_apply, smul_eq_mul]
    refine ⟨Finset.univ.filter (fun i : Fin k ↦ L.g i x = 1), ?_⟩
    rw [hnl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (L.g_mem i).1 x with h | h <;> simp [h]
  · rintro ⟨w, hw⟩
    exact hasLinearizationOfSize_pureNonlinearBooleanFamily_of_nonlinearRange_subset hw

/-- Exact linearization complexity identity for $\mathcal{B}_0 = \{g \in \mathcal{B} \mid
\widetilde{g} = g\}$: $\mathrm{lc}_{\mathcal{B}_0}(f)$ equals the minimum dimension $k$ of a
vector $w \in \mathbb{R}^k$ with $\mathrm{pss}(w) \supseteq Y$. -/
theorem thm_arbitrary_pureNonlinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    linComplexity (pureNonlinearBooleanFamily ι) f =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {k : ℕ | ∃ w : Fin k → ℝ, nonlinearRange f ⊆ partialSumSet w}) := by
  rw [linComplexity_def]; congr 2; ext k
  exact hasLinearizationOfSize_pureNonlinearBooleanFamily_iff f k

/-- **Repaired Exact Characterization 2 (`thm_arbitrary_affineShift`)**:
a function $f$ admits a size-$k$ linearization over the full Boolean family $\mathcal{B}$ if and
only if there exist an affine function $\text{affineFn } a\;\beta$ and a vector $w \in
\mathbb{R}^k$ such that $\mathrm{pss}(w) \supseteq \mathrm{range}(f -
\text{affineFn } a\;\beta)$. -/
theorem hasLinearizationOfSize_booleanFamily_iff_exists_affineShift
    {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (k : ℕ) :
    HasLinearizationOfSize (booleanFamily ι) f k ↔
      ∃ (a : ι → ℝ) (β : ℝ) (w : Fin k → ℝ),
        Set.range (f - affineFn a β) ⊆ partialSumSet w := by
  classical
  constructor
  · rintro ⟨L⟩
    refine ⟨L.a, L.β, L.b, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine ⟨Finset.univ.filter (fun i : Fin k ↦ L.g i x = 1), ?_⟩
    rw [Pi.sub_apply, L.eq_linearization x, add_sub_cancel_left, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases L.g_mem i x with h | h <;> simp [h]
  · rintro ⟨a, β, w, hw⟩
    have hex : ∀ x : ι → Bool, ∃ I : Finset (Fin k), f x - affineFn a β x = ∑ i ∈ I, w i :=
      fun x ↦ hw ⟨x, rfl⟩
    choose I hI using hex
    refine ⟨⟨a, β, w, fun i x ↦ if i ∈ I x then 1 else 0,
      fun i x ↦ by dsimp; split_ifs <;> simp, fun x ↦ ?_⟩⟩
    have hsum : (∑ i : Fin k, w i * (if i ∈ I x then (1 : ℝ) else 0)) = ∑ i ∈ I x, w i := by
      rw [← Finset.sum_subset (Finset.subset_univ (I x)) (fun i _ hi ↦ by simp [hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hsum, ← hI x]
    ring

/-- Exact linearization complexity identity for the full Boolean family $\mathcal{B}$ via affine
shifts. -/
theorem thm_arbitrary_affineShift {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    linComplexity (booleanFamily ι) f =
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {k : ℕ | ∃ (a : ι → ℝ) (β : ℝ) (w : Fin k → ℝ),
          Set.range (f - affineFn a β) ⊆ partialSumSet w}) := by
  rw [linComplexity_def]; congr 2; ext k
  exact hasLinearizationOfSize_booleanFamily_iff_exists_affineShift f k

/-- Concrete $3$-variable Boolean function $f : \{0, 1\}^3 \to \{0, 1\}$ showing that when an
auxiliary function $g_1 \in \mathcal{B}$ has a nonzero affine part, $\widetilde{g}_1$ takes values
outside $\{0, 1\}$ and $\mathrm{lc}_{\mathcal{B}}(f)$ can be strictly smaller than
$\min \{k \mid \exists w \in \mathbb{R}^k, \mathrm{pss}(w) \supseteq Y\}$:
$f(x_0, x_1, x_2) = 1$ iff $|x| = 1$ or $x = (1, 1, 0)$. -/
def counterexampleFn3 (x : Fin 3 → Bool) : ℝ :=
  if monomialDeg x = 1 ∨ (x 0 = true ∧ x 1 = true ∧ x 2 = false) then 1 else 0

lemma counterexampleFn3_mem_booleanFamily :
    counterexampleFn3 ∈ booleanFamily (Fin 3) := by
  intro x; unfold counterexampleFn3; split_ifs <;> simp

private def counterexampleNonlinearInt3 (x : Fin 3 → Bool) : ℤ :=
  (if monomialDeg x = 1 ∨ (x 0 = true ∧ x 1 = true ∧ x 2 = false) then 1 else 0) -
    ((if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0))

private lemma nonlinearPart_counterexampleFn3_eq_intCast (x : Fin 3 → Bool) :
    nonlinearPart counterexampleFn3 x = (counterexampleNonlinearInt3 x : ℝ) := by
  have hz : counterexampleFn3 (zeroVec (Fin 3)) = 0 := by
    unfold counterexampleFn3; rw [monomialDeg_zeroVec]; simp
  have hu : ∀ i : Fin 3, counterexampleFn3 (unitExp i) = 1 := by
    intro i; unfold counterexampleFn3; rw [monomialDeg_unitExp]; simp
  rw [nonlinearPart_def, hz, Fin.sum_univ_three, hu 0, hu 1, hu 2]
  unfold counterexampleNonlinearInt3 counterexampleFn3
  simp only [Bool.toReal_def]
  push_cast
  split_ifs <;> ring

private lemma nonlinearPart_counterexampleFn3_tt_f :
    nonlinearPart counterexampleFn3 ![true, true, false] = -1 := by
  rw [nonlinearPart_counterexampleFn3_eq_intCast]
  have h : counterexampleNonlinearInt3 ![true, true, false] = -1 := by decide
  rw [h]; norm_num

private lemma nonlinearPart_counterexampleFn3_tf_t :
    nonlinearPart counterexampleFn3 ![true, false, true] = -2 := by
  rw [nonlinearPart_counterexampleFn3_eq_intCast]
  have h : counterexampleNonlinearInt3 ![true, false, true] = -2 := by decide
  rw [h]; norm_num

/-- `counterexampleFn3` has $\mathrm{lc}_{\mathcal{B}}(f) = 1$ (since $f \in \mathcal{B}$ is
not affine). -/
theorem linComplexity_booleanFamily_counterexampleFn3 :
    linComplexity (booleanFamily (Fin 3)) counterexampleFn3 = 1 := by
  have hle : linComplexity (booleanFamily (Fin 3)) counterexampleFn3 ≤ (1 : ℕ∞) := by
    refine linComplexity_le_of_hasLinearizationOfSize ?_
    refine ⟨⟨0, 0, fun _ ↦ 1, fun _ ↦ counterexampleFn3,
      fun _ ↦ counterexampleFn3_mem_booleanFamily, fun x ↦ ?_⟩⟩
    rw [affineFn_def]; simp
  have hne0 : linComplexity (booleanFamily (Fin 3)) counterexampleFn3 ≠ 0 := by
    rw [Ne, thm_zero_affine, isAffine_iff_nonlinearPart_eq_zero]
    intro h0
    have hval := congr_fun h0 ![true, true, false]
    simp only [Pi.zero_apply, nonlinearPart_counterexampleFn3_tt_f] at hval
    norm_num at hval
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne0)

theorem linComplexityNat_booleanFamily_counterexampleFn3 :
    linComplexityNat (booleanFamily (Fin 3)) counterexampleFn3 = 1 := by
  have hcoe := coe_linComplexityNat_eq_of_monomialFamily_subset
    monomialFamily_subset_booleanFamily counterexampleFn3
  rw [linComplexity_booleanFamily_counterexampleFn3] at hcoe
  exact_mod_cast hcoe

/-- No $1$-dimensional vector $w \in \mathbb{R}^1$ satisfies
$\mathrm{pss}(w) \supseteq Y = \mathrm{range}(\widetilde{f})$ for
`counterexampleFn3`, because $Y = \{0, -1, -2, -3\}$ has $4 > 2^1$ distinct elements. -/
theorem not_exists_fin1_nonlinearRange_counterexampleFn3_subset :
    ¬ ∃ w : Fin 1 → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w := by
  rintro ⟨w, hw⟩
  have hmem1 : (-1 : ℝ) ∈ partialSumSet w :=
    hw ⟨![true, true, false], nonlinearPart_counterexampleFn3_tt_f⟩
  have hmem2 : (-2 : ℝ) ∈ partialSumSet w :=
    hw ⟨![true, false, true], nonlinearPart_counterexampleFn3_tf_t⟩
  have hfin1 : ∀ s ∈ partialSumSet w, s = 0 ∨ s = w 0 := by
    rintro s ⟨I, rfl⟩
    by_cases h0 : (0 : Fin 1) ∈ I
    · right
      have hI : I = {0} := by ext i; fin_cases i; simpa using h0
      rw [hI, Finset.sum_singleton]
    · left
      have hI : I = ∅ := by ext i; fin_cases i; simpa using h0
      rw [hI, Finset.sum_empty]
  rcases hfin1 (-1) hmem1 with h1 | h1 <;> rcases hfin1 (-2) hmem2 with h2 | h2 <;> linarith

/-- The $2$-dimensional vector $w = (-1, -2) \in \mathbb{R}^2$ satisfies
$\mathrm{pss}(w) = \{0, -1, -2, -3\} \supseteq \mathrm{range}(\widetilde{f})$ for
`counterexampleFn3`. -/
theorem exists_fin2_nonlinearRange_counterexampleFn3_subset :
    ∃ w : Fin 2 → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w := by
  let w : Fin 2 → ℝ := ![-1, -2]
  refine ⟨w, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h0 : ((0 : ℤ) : ℝ) ∈ partialSumSet w := ⟨∅, by simp⟩
  have h1 : ((-1 : ℤ) : ℝ) ∈ partialSumSet w := ⟨{0}, by simp [w]⟩
  have h2 : ((-2 : ℤ) : ℝ) ∈ partialSumSet w := ⟨{1}, by simp [w]⟩
  have h3 : ((-3 : ℤ) : ℝ) ∈ partialSumSet w := by
    refine ⟨{0, 1}, ?_⟩
    rw [Finset.sum_pair (by decide)]; simp [w]; norm_num
  have hcases :
      ∀ y : Fin 3 → Bool,
        counterexampleNonlinearInt3 y = 0 ∨
          counterexampleNonlinearInt3 y = -1 ∨
          counterexampleNonlinearInt3 y = -2 ∨
          counterexampleNonlinearInt3 y = -3 := by decide
  rw [nonlinearPart_counterexampleFn3_eq_intCast]
  rcases hcases x with h | h | h | h <;> rw [h]
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Complete counterexample summary for Theorem 8 on $n = 3$:
$\mathrm{lc}_{\mathcal{B}}(f) = 1$, whereas the minimum dimension $k$ of a vector
$w \in \mathbb{R}^k$ with $\mathrm{pss}(w) \supseteq \mathrm{range}(\widetilde{f})$ is
$2 \ne 1$. -/
theorem counterexample_thm_arbitrary_fin3 :
    counterexampleFn3 ∈ booleanFamily (Fin 3) ∧
      linComplexity (booleanFamily (Fin 3)) counterexampleFn3 = 1 ∧
      linComplexityNat (booleanFamily (Fin 3)) counterexampleFn3 = 1 ∧
      (¬ ∃ w : Fin 1 → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w) ∧
      (∃ w : Fin 2 → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w) ∧
      sInf {k : ℕ | ∃ w : Fin k → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w} = 2 := by
  refine ⟨counterexampleFn3_mem_booleanFamily,
    linComplexity_booleanFamily_counterexampleFn3,
    linComplexityNat_booleanFamily_counterexampleFn3,
    not_exists_fin1_nonlinearRange_counterexampleFn3_subset,
    exists_fin2_nonlinearRange_counterexampleFn3_subset, ?_⟩
  refine le_antisymm (Nat.sInf_le exists_fin2_nonlinearRange_counterexampleFn3_subset) ?_
  have hmem : sInf {k : ℕ | ∃ w : Fin k → ℝ,
      nonlinearRange counterexampleFn3 ⊆ partialSumSet w} ∈
      {k : ℕ | ∃ w : Fin k → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w} :=
    Nat.sInf_mem ⟨2, exists_fin2_nonlinearRange_counterexampleFn3_subset⟩
  by_contra hlt
  have hcases :
      sInf {k : ℕ | ∃ w : Fin k → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w} = 0 ∨
      sInf {k : ℕ | ∃ w : Fin k → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w} = 1 := by
    omega
  rcases hcases with h0 | h1
  · rw [h0] at hmem
    rcases hmem with ⟨w, hw⟩
    have hmem1 : (-1 : ℝ) ∈ partialSumSet w :=
      hw ⟨![true, true, false], nonlinearPart_counterexampleFn3_tt_f⟩
    rw [partialSumSet_zero, Set.mem_singleton_iff] at hmem1
    norm_num at hmem1
  · rw [h1] at hmem
    exact not_exists_fin1_nonlinearRange_counterexampleFn3_subset hmem

/-- For `counterexampleFn3`, $\mathrm{lc}_{\mathcal{B}}(f) = 1$ is strictly smaller than the
minimum partial-sum-set dimension $2$ for $\mathrm{range}(\widetilde{f})$. -/
theorem linComplexity_lt_sInf_partialSumSet_counterexampleFn3 :
    linComplexity (booleanFamily (Fin 3)) counterexampleFn3 <
      sInf ((Nat.cast : ℕ → ℕ∞) ''
        {k : ℕ | ∃ w : Fin k → ℝ, nonlinearRange counterexampleFn3 ⊆ partialSumSet w}) := by
  rw [linComplexity_booleanFamily_counterexampleFn3]
  refine lt_of_lt_of_le (by decide : (1 : ℕ∞) < (2 : ℕ∞)) (le_sInf ?_)
  rintro _ ⟨k, hw, rfl⟩
  refine Nat.cast_le.mpr ?_
  by_contra! hlt
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · rcases hw with ⟨w, hw0⟩
    have hmem1 : (-1 : ℝ) ∈ partialSumSet w :=
      hw0 ⟨![true, true, false], nonlinearPart_counterexampleFn3_tt_f⟩
    rw [partialSumSet_zero, Set.mem_singleton_iff] at hmem1
    norm_num at hmem1
  · exact not_exists_fin1_nonlinearRange_counterexampleFn3_subset hw

/-- Direct refutation of the literal unshifted reverse direction of Theorem 8
(, Section 2, `Binary-Linearizations.tex:287-323`; see
`Papers/arxiv_2301_06207/README.md` `## Formalization Notes`): it does not hold in general that
$\mathrm{lc}_{\mathcal{B}}(f)$ equals $\min \{k \mid \exists w \in \mathbb{R}^k,
\mathrm{pss}(w) \supseteq \mathrm{range}(\widetilde{f})\}$. -/
theorem not_thm_arbitrary :
    ¬ ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      linComplexity (booleanFamily (Fin n)) f =
        sInf ((Nat.cast : ℕ → ℕ∞) ''
          {k : ℕ | ∃ w : Fin k → ℝ, nonlinearRange f ⊆ partialSumSet w}) := by
  intro h
  exact linComplexity_lt_sInf_partialSumSet_counterexampleFn3.ne (h 3 counterexampleFn3)

end ArbitraryFunctions

/-! ### Unconditional Non-Vacuity Witness (Sections 1 and 2) -/

section Nonvacuity

/-- Unconditional non-degenerate joint-hypothesis witness for Sections 1 and 2 on
$\iota = \mathrm{Fin}\,3$ and $\mathcal{G} = \mathcal{C}$:
- strict inclusion $\mathcal{M} \subsetneq \mathcal{C} \subsetneq \mathcal{B}$ with separation
  $\mathrm{lc}_{\mathcal{C}}(\text{exampleFn3}) = 1 < 4 =
  \mathrm{lc}_{\mathcal{M}}(\text{exampleFn3})$;
- concrete probability measure $\mu \ll \mathrm{volume}$ on
  $(\mathrm{Fin}\,3 \to \mathrm{Bool}) \to \mathbb{R}$ satisfying Corollary 7
  (`thm_random_polynomial`);
- non-degenerate witnesses for `SatisfiesNoGood`, `SatisfiesFortet`,
  `SatisfiesLinearizationSystem`, and Proposition 5 (`thm_lc_finite`). -/
theorem nonvacuity_section1_section2 :
    let G : Set ((Fin 3 → Bool) → ℝ) := complementProductFamily (Fin 3)
    let μ : Measure ((Fin 3 → Bool) → ℝ) :=
      Measure.restrict volume (Set.pi Set.univ fun _ : Fin 3 → Bool ↦ Set.Icc (0 : ℝ) 1)
    (monomialFamily (Fin 3) ⊆ G ∧ G ⊆ booleanFamily (Fin 3) ∧
      G ≠ monomialFamily (Fin 3) ∧ G ≠ booleanFamily (Fin 3)) ∧
      (linComplexity G exampleFn3 = 1 ∧
        linComplexity (monomialFamily (Fin 3)) exampleFn3 = 4) ∧
      (IsProbabilityMeasure μ ∧ μ ≪ volume ∧
        μ {c : (Fin 3 → Bool) → ℝ | linComplexity G (evalCube c) = 4} = 1) ∧
      SatisfiesNoGood (complementProduct ({0, 1} : Finset (Fin 3)) {2})
        (fun j ↦ ((![true, true, false] : Fin 3 → Bool) j).toReal) 1 ∧
      SatisfiesFortet ({0, 1} : Finset (Fin 3)) {2}
        (fun j ↦ ((![true, true, false] : Fin 3 → Bool) j).toReal) 1 ∧
      (∃ (a : Fin 3 → ℝ) (β : ℝ) (c : ((Fin 3 → Bool) → ℝ) →₀ ℝ),
        SatisfiesLinearizationSystem G exampleFn3 a β c ∧ c.support.card = 1) ∧
      (∀ f : (Fin 3 → Bool) → ℝ, linComplexity G f < ⊤) := by
  intro G μ
  have hMG : monomialFamily (Fin 3) ⊆ G := monomialFamily_subset_complementProductFamily
  have hGB : G ⊆ booleanFamily (Fin 3) := complementProductFamily_subset_booleanFamily
  have hGM : G ≠ monomialFamily (Fin 3) := by
    intro hEq
    have hlex : linComplexity G exampleFn3 = 1 := linComplexity_complementProductFamily_exampleFn3
    have h1 : (1 : ℕ∞) = 4 := by
      rw [← hlex, hEq, linComplexity_monomialFamily_exampleFn3]
    exact absurd h1 (by decide)
  have hGB_ne : G ≠ booleanFamily (Fin 3) := by
    intro hEq
    have hor_mem : orComplementFn (Fin 3) ∈ booleanFamily (Fin 3) := by
      intro x
      rw [orComplementFn_eq_ite]
      split_ifs <;> simp
    rw [← hEq] at hor_mem
    rcases hor_mem with ⟨I, J, hIJ⟩
    have h0 : complementProduct I J (zeroVec (Fin 3)) = 0 := by
      rw [← hIJ, orComplementFn_eq_ite]
      simp
    have hI : I.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have h1 : complementProduct ∅ J (zeroVec (Fin 3)) = 1 := by
        rw [complementProduct_eq_ite]
        simp
      linarith
    rcases hI with ⟨i₀, hi₀⟩
    let j₀ : Fin 3 := if i₀ = 0 then 1 else 0
    have hjne : j₀ ≠ i₀ := by
      fin_cases i₀ <;> simp [j₀]
    have hunit_ne : unitExp j₀ ≠ zeroVec (Fin 3) := by
      intro heq
      have h := congr_fun heq j₀
      simp at h
    have h1 : orComplementFn (Fin 3) (unitExp j₀) = 1 := by
      rw [orComplementFn_eq_ite]
      split_ifs with h
      · exact False.elim (hunit_ne h)
      · rfl
    have h2 : complementProduct I J (unitExp j₀) = 0 := by
      rw [complementProduct_eq_ite]
      split_ifs with h
      · have hi := h.1 i₀ hi₀
        rw [unitExp_of_ne hjne.symm] at hi
        exact False.elim (Bool.noConfusion hi)
      · rfl
    rw [hIJ] at h1
    linarith
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, volume_pi_pi]
        simp [Real.volume_Icc]⟩
  have hac : μ ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hrand : μ {c : (Fin 3 → Bool) → ℝ | linComplexity G (evalCube c) = 4} = 1 := by
    have hrand_raw := @thm_random_polynomial (Fin 3) _ _ G hMG hGB μ hprob hac
    have h4 : ((2 ^ Fintype.card (Fin 3) - Fintype.card (Fin 3) - 1 : ℕ) : ℕ∞) = 4 := by
      decide
    rwa [h4] at hrand_raw
  have hcp : complementProduct ({0, 1} : Finset (Fin 3)) {2} ![true, true, false] = 1 := by
    rw [complementProduct_eq_ite]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      constructor
      · intro i hi
        fin_cases i <;> simp_all
      · intro j hj
        fin_cases j <;> simp_all
  have hnogood :
      SatisfiesNoGood (complementProduct ({0, 1} : Finset (Fin 3)) {2})
        (fun j ↦ ((![true, true, false] : Fin 3 → Bool) j).toReal) 1 :=
    (satisfiesNoGood_toReal_iff (complementProduct_mem_booleanFamily _ _)
      ![true, true, false] zero_le_one le_rfl).mpr hcp.symm
  have hfortet :
      SatisfiesFortet ({0, 1} : Finset (Fin 3)) {2}
        (fun j ↦ ((![true, true, false] : Fin 3 → Bool) j).toReal) 1 :=
    (satisfiesFortet_toReal_iff _ _ _ le_rfl).mpr hcp.symm
  have hsys :
      ∃ (a : Fin 3 → ℝ) (β : ℝ) (c : ((Fin 3 → Bool) → ℝ) →₀ ℝ),
        SatisfiesLinearizationSystem G exampleFn3 a β c ∧ c.support.card = 1 := by
    refine ⟨fun _ ↦ 1, -1, Finsupp.single (complementProduct ∅ Finset.univ) 1, ⟨?_, ?_⟩, ?_⟩
    · intro g hg
      rw [Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
        Set.mem_singleton_iff] at hg
      subst hg
      exact ⟨∅, Finset.univ, rfl⟩
    · intro xBar
      rw [exampleFn3_eq_affine_add_complementProduct xBar, affineFn_def, Fin.sum_univ_three,
        Finsupp.sum_single_index (zero_mul _)]
      ring
    · rw [Finsupp.support_single _ one_ne_zero, Finset.card_singleton]
  have hfin : ∀ f : (Fin 3 → Bool) → ℝ, linComplexity G f < ⊤ :=
    (thm_lc_finite G).mpr fun I ↦
      (thm_monotone hMG (monomialFn I)).trans_lt
        ((thm_trivial_upper (monomialFn I)).trans_lt (ENat.natCast_lt_top _))
  exact ⟨⟨hMG, hGB, hGM, hGB_ne⟩,
    ⟨linComplexity_complementProductFamily_exampleFn3, linComplexity_monomialFamily_exampleFn3⟩,
    ⟨hprob, hac, hrand⟩, hnogood, hfortet, hsys, hfin⟩

end Nonvacuity

end Papers.arxiv_2301_06207
