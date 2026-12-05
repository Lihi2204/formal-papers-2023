module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.Combinatorics.Hypergraph.CutNorm
public import Papers.arxiv_2305_03012.GowersUniformity

/-!
# Cayley Hypergraphs, Cut-Norm Translation Invariance, and Forward Uniformity Implication

This module formalizes the foundational Cayley hypergraph constructions, cut-norm translation
invariance, the octahedral-to-Gowers identity, and the forward implication from additive set
uniformity to Cayley hypergraph quasirandomness from Davi Castro-Silva, *Quasirandom additive sets
and Cayley hypergraphs* (`arXiv:2305.03012v1`), proved entirely under standard Lean axioms:

1. **Summing operator and Cayley $k$-graphs**: `sumOp`, weighted Cayley $k$-graphs
   `cayleyWeight`, unweighted Cayley $k$-graphs `cayleyHypergraph`, coordinate-permutation
   symmetry, edge indicators, tuple edge densities, and $d$-discrepancy formulas.
2. **Cut-norm translation invariance**: `cutNorm_cayleyWeight_translateOp`, showing
   $\|\Gamma^{(k)}_{\mathrm{T}^a f}\|_{\square^k_d} = \|\Gamma^{(k)}_f\|_{\square^k_d}$ for
   $k \ge 1$.
3. **Octahedral-to-Gowers identity**: `octDiag_cayleyWeight` and `octNorm_cayleyWeight`,
   establishing $\|\Gamma^{(k)}_f\|_{\mathrm{oct}^k} = \|f\|_{U^k}$ for $k \ge 1$.
4. **Forward uniformity-to-quasirandomness implication**:
   `cutNorm_cayleyWeight_le_realGowersNorm` and
   `isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet`, showing that every
   $\varepsilon$-uniform subset $A \subseteq G$ of degree $d \ge 1$ yields an
   $\varepsilon$-quasirandom Cayley $k$-graph $\Gamma^{(k)}_A$ of order $d$ for all
   $k \ge d + 1$.

## Main declarations

* `Papers.arxiv_2305_03012.sumOp`, `Papers.arxiv_2305_03012.cayleyWeight`,
  `Papers.arxiv_2305_03012.cayleyHypergraph`.
* `Papers.arxiv_2305_03012.indicator_cayleyHypergraph`,
  `Papers.arxiv_2305_03012.edgeDensity_cayleyHypergraph`,
  `Papers.arxiv_2305_03012.discrepancy_cayleyHypergraph`.
* `Papers.arxiv_2305_03012.cutNorm_cayleyWeight_translateOp`.
* `Papers.arxiv_2305_03012.octDiag_cayleyWeight`,
  `Papers.arxiv_2305_03012.octNorm_cayleyWeight`.
* `Papers.arxiv_2305_03012.cutNorm_cayleyWeight_le_realGowersNorm`,
  `Papers.arxiv_2305_03012.isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet`.

## Source correspondence

* `intro.tex` (`arXiv:2305.03012v1`, Theorem 1(i) /
  `\label{thm:mainintro}`):
  `Papers.arxiv_2305_03012.isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet`.
* `unif_qsr.tex` (`arXiv:2305.03012v1`,
  Section 3.1):
  * `Papers.arxiv_2305_03012.sumOp`, `Papers.arxiv_2305_03012.cayleyWeight`,
    `Papers.arxiv_2305_03012.cayleyHypergraph`,
    `Papers.arxiv_2305_03012.cutNorm_cayleyWeight_translateOp`.
  * `\label{RelationUkOctk}`: `Papers.arxiv_2305_03012.octDiag_cayleyWeight`,
    `Papers.arxiv_2305_03012.octNorm_cayleyWeight`.
  * Section 3.1 (`\label{thm:main}`, Theorem 4(i)):
    `Papers.arxiv_2305_03012.cutNorm_cayleyWeight_le_realGowersNorm`,
    `Papers.arxiv_2305_03012.isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet`.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup
open scoped BigOperators

/-! ### Cayley Hypergraphs, Translation Invariance, and Octahedral-to-Gowers Identity -/

section CayleyHypergraphs

/-- Summing operator $\Sigma(x_1, \dots, x_k) = \sum_{i=1}^k x_i$ on $G^k$. -/
def sumOp (k : ℕ) {G : Type*} [AddCommMonoid G] (x : Fin k → G) : G :=
  ∑ i : Fin k, x i

/-- Definitional unfolding of `sumOp`. -/
lemma sumOp_def (k : ℕ) {G : Type*} [AddCommMonoid G] (x : Fin k → G) :
    sumOp k x = ∑ i : Fin k, x i := by rfl

/-- Coordinate-permutation invariance of `sumOp`. -/
lemma isSymmetricTupleFun_sumOp (k : ℕ) (G : Type*) [AddCommMonoid G] :
    ∀ (x : Fin k → G) (σ : Equiv.Perm (Fin k)), sumOp k (x ∘ σ) = sumOp k x := fun x σ ↦ by
  simpa [sumOp_def] using Equiv.sum_comp σ x

/-- Weighted Cayley $k$-graph $\Gamma^{(k)}_f(x) = f(\Sigma(x))$ associated to
$f : G \to \mathbb{R}$. -/
def cayleyWeight (k : ℕ) {G : Type*} [AddCommMonoid G] (f : G → ℝ) : (Fin k → G) → ℝ :=
  fun x ↦ f (sumOp k x)

/-- Definitional unfolding of `cayleyWeight`. -/
lemma cayleyWeight_def (k : ℕ) {G : Type*} [AddCommMonoid G] (f : G → ℝ) (x : Fin k → G) :
    cayleyWeight k f x = f (sumOp k x) := by rfl

/-- Coordinate-permutation invariance of `cayleyWeight`. -/
theorem isSymmetricTupleFun_cayleyWeight (k : ℕ) {G : Type*} [AddCommMonoid G] (f : G → ℝ) :
    Hypergraph.IsSymmetricTupleFun (cayleyWeight k f) := by
  rw [Hypergraph.isSymmetricTupleFun_iff]
  intro x σ
  rw [cayleyWeight_def, cayleyWeight_def, isSymmetricTupleFun_sumOp]

/-- The Cayley $k$-graph $\Gamma^{(k)}_A$ associated to an additive subset $A \subseteq G$, whose
edges are $k$-tuples $(x_1, \dots, x_k)$ with $x_1 + \dots + x_k \in A$. -/
def cayleyHypergraph (k : ℕ) {G : Type*} [AddCommMonoid G] (A : Set G) :
    Hypergraph.SymUniform k G where
  edgeSet := {x : Fin k → G | sumOp k x ∈ A}
  isSymm' x hx σ := by
    change sumOp k (x ∘ σ) ∈ A
    rw [isSymmetricTupleFun_sumOp]
    exact hx

/-- Definitional unfolding of `cayleyHypergraph`. -/
lemma cayleyHypergraph_def (k : ℕ) {G : Type*} [AddCommMonoid G] (A : Set G) :
    (cayleyHypergraph k A).edgeSet = {x : Fin k → G | sumOp k x ∈ A} := by rfl

/-- Membership characterization for `cayleyHypergraph`. -/
@[simp, grind =]
lemma mem_cayleyHypergraph_edgeSet {k : ℕ} {G : Type*} [AddCommMonoid G] {A : Set G}
    {x : Fin k → G} : x ∈ (cayleyHypergraph k A).edgeSet ↔ sumOp k x ∈ A := by exact Iff.rfl

/-- Indicator identity $(\Gamma^{(k)}_A).\mathrm{indicator} = \Gamma^{(k)}_{1_A}$. -/
@[simp, grind =]
theorem indicator_cayleyHypergraph (k : ℕ) {G : Type*} [AddCommMonoid G] (A : Set G) :
    (cayleyHypergraph k A).indicator = cayleyWeight k (setIndicator A) := by
  classical
  ext x
  by_cases hx : sumOp k x ∈ A
  · rw [Hypergraph.SymUniform.indicator_of_mem (mem_cayleyHypergraph_edgeSet.mpr hx),
      cayleyWeight_def, setIndicator_of_mem hx]
  · rw [Hypergraph.SymUniform.indicator_of_notMem
        (mt mem_cayleyHypergraph_edgeSet.mp hx),
      cayleyWeight_def, setIndicator_of_notMem hx]

/-- For $k \ge 1$, the tuple edge density of $\Gamma^{(k)}_A$ equals the set density $|A| / |G|$.
-/
@[simp, grind =]
theorem edgeDensity_cayleyHypergraph {k : ℕ} (hk : 1 ≤ k) {G : Type*} [AddCommGroup G]
    [Fintype G] (A : Set G) :
    (cayleyHypergraph k A).edgeDensity = setDensity A := by
  have hne : Nonempty G := ⟨0⟩
  rw [Hypergraph.SymUniform.edgeDensity_eq_expect_indicator, indicator_cayleyHypergraph,
    setDensity_eq_expect_setIndicator]
  exact expect_sum_fin_eq_expect hk (setIndicator A)

/-- For $k \ge 1$, the $d$-discrepancy of $\Gamma^{(k)}_A$ equals
$\|\Gamma^{(k)}_{A - \delta}\|_{{\square^k_d}}$. -/
theorem discrepancy_cayleyHypergraph {k : ℕ} (hk : 1 ≤ k) (d : ℕ) {G : Type*} [AddCommGroup G]
    [Fintype G] (A : Set G) :
    (cayleyHypergraph k A).discrepancy d =
      Hypergraph.cutNorm d (cayleyWeight k (balancedIndicator A)) := by
  rw [Hypergraph.SymUniform.discrepancy_def, edgeDensity_cayleyHypergraph hk]
  congr 1
  ext x
  rw [indicator_cayleyHypergraph, cayleyWeight_def, cayleyWeight_def, balancedIndicator_apply]

/-- Cut-norm translation invariance: for $k \ge 1$,
$\|\Gamma^{(k)}_{\mathrm{T}^a f}\|_{\square^k_d} = \|\Gamma^{(k)}_f\|_{\square^k_d}$. -/
@[simp, grind =]
theorem cutNorm_cayleyWeight_translateOp {k : ℕ} (hk : 1 ≤ k) (d : ℕ) {G : Type*}
    [AddCommGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    Hypergraph.cutNorm d (cayleyWeight k (translateOp a f)) =
      Hypergraph.cutNorm d (cayleyWeight k f) := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  have haux (b : G) (g : G → ℝ) :
      Hypergraph.cutNorm d (cayleyWeight k (translateOp b g)) ≤
        Hypergraph.cutNorm d (cayleyWeight k g) := by
    rw [Hypergraph.cutNorm_le_iff]
    intro S
    let shiftB : (Fin k → G) ≃ (Fin k → G) :=
      { toFun x i := if i = i₀ then x i + b else x i
        invFun x i := if i = i₀ then x i - b else x i
        left_inv x := by ext i; dsimp only; split_ifs <;> simp
        right_inv x := by ext i; dsimp only; split_ifs <;> simp }
    have hsumB (x : Fin k → G) : sumOp k (shiftB x) = sumOp k x + b := by
      rw [sumOp_def, sumOp_def, Fintype.sum_eq_add_sum_subtype_ne _ i₀,
        Fintype.sum_eq_add_sum_subtype_ne _ i₀]
      have hrest : (∑ j : {i : Fin k // i ≠ i₀}, shiftB x j.1) =
          ∑ j : {i : Fin k // i ≠ i₀}, x j.1 :=
        sum_congr rfl fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h j.2
      rw [hrest]
      simp only [shiftB, Equiv.coe_fn_mk, ↓reduceIte]
      abel
    let T : ∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.1 → G) := fun B ↦
      {z | (fun j : ↥B.1 ↦ if j.1 = i₀ then z j - b else z j) ∈ S B}
    have hexp_eq :
        (𝔼 x : Fin k → G, cayleyWeight k (translateOp b g) x *
            ∏ B : {B : Finset (Fin k) // B.card = d},
              if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0) =
          𝔼 y : Fin k → G, cayleyWeight k g y *
            ∏ B : {B : Finset (Fin k) // B.card = d},
              if (fun j : ↥B.1 ↦ y j.1) ∈ T B then (1 : ℝ) else 0 := by
      refine Fintype.expect_equiv shiftB _ _ fun x ↦ ?_
      rw [cayleyWeight_def, cayleyWeight_def, translateOp_apply, hsumB]
      congr 1
      refine prod_congr rfl fun B _ ↦ ?_
      have hmem :
          ((fun j : ↥B.1 ↦ shiftB x j.1) ∈ T B) ↔ ((fun j : ↥B.1 ↦ x j.1) ∈ S B) := by
        simp only [T, Set.mem_ofPred_eq, shiftB, Equiv.coe_fn_mk]
        have heq : (fun j : ↥B.1 ↦
            if j.1 = i₀ then (if j.1 = i₀ then x j.1 + b else x j.1) - b
            else if j.1 = i₀ then x j.1 + b else x j.1) = fun j : ↥B.1 ↦ x j.1 := by
          ext j
          split_ifs <;> simp
        rw [heq]
      simp [hmem]
    rw [hexp_eq]
    exact Hypergraph.le_cutNorm d (cayleyWeight k g) T
  refine le_antisymm (haux a f) ?_
  have hneg : translateOp (-a) (translateOp a f) = f := by
    ext x
    simp [translateOp_apply]
  calc
    Hypergraph.cutNorm d (cayleyWeight k f)
        = Hypergraph.cutNorm d (cayleyWeight k (translateOp (-a) (translateOp a f))) := by
          rw [hneg]
    _ ≤ Hypergraph.cutNorm d (cayleyWeight k (translateOp a f)) := haux (-a) (translateOp a f)

/-- Octahedral-to-Gowers diagonal identity: for $k \ge 1$ and any $f : G \to \mathbb{R}$,
$\langle \Gamma^{(k)}_f \rangle_{\mathrm{oct}^k} = \Lambda_{\square^k}(f)$. -/
theorem octDiag_cayleyWeight {k : ℕ} (hk : 1 ≤ k) {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) :
    Hypergraph.octDiag (cayleyWeight k f) = realGowersDiag k f := by
  rw [Hypergraph.octDiag_def, Hypergraph.octInner_def, realGowersDiag_def]
  have hsum_oct (x₀ x₁ : Fin k → G) (ω : Fin k → Bool) :
      sumOp k (Hypergraph.octTuple x₀ x₁ ω) = sumOp k x₀ + cubeShift ω (x₁ - x₀) := by
    rw [sumOp_def, sumOp_def, cubeShift_def, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    cases hω : ω i <;> simp [Hypergraph.octTuple_apply, hω]
  have hinner (x₀ : Fin k → G) :
      (𝔼 x₁ : Fin k → G, ∏ ω : Fin k → Bool, cayleyWeight k f (Hypergraph.octTuple x₀ x₁ ω)) =
        𝔼 h : Fin k → G, ∏ ω : Fin k → Bool, f (sumOp k x₀ + cubeShift ω h) := by
    refine (Fintype.expect_equiv (Equiv.addLeft x₀)
      (fun h ↦ ∏ ω : Fin k → Bool, f (sumOp k x₀ + cubeShift ω h))
      (fun x₁ ↦ ∏ ω : Fin k → Bool, cayleyWeight k f (Hypergraph.octTuple x₀ x₁ ω))
      fun h ↦ prod_congr rfl fun ω _ ↦ ?_).symm
    rw [cayleyWeight_def, hsum_oct]
    have hsub : (x₀ + h) - x₀ = h := by ext i; simp
    rw [Equiv.coe_addLeft, hsub]
  simp_rw [hinner]
  exact expect_sum_fin_eq_expect hk
    (fun y : G ↦ 𝔼 h : Fin k → G, ∏ ω : Fin k → Bool, f (y + cubeShift ω h))

/-- Octahedral-to-Gowers norm identity: for $k \ge 1$ and any $f : G \to \mathbb{R}$,
$\|\Gamma^{(k)}_f\|_{\mathrm{oct}^k} = \|f\|_{U^k}$. -/
@[simp, grind =]
theorem octNorm_cayleyWeight {k : ℕ} (hk : 1 ≤ k) {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) :
    Hypergraph.octNorm (cayleyWeight k f) = realGowersNorm k f := by
  rw [Hypergraph.octNorm_def, realGowersNorm_def, octDiag_cayleyWeight hk]

end CayleyHypergraphs

/-! ### Forward Uniformity-to-Quasirandomness Implication -/

section ForwardUniformity

/-- Cut-to-Gowers bound for weighted Cayley hypergraphs: for $1 \le d$ and $d + 1 \le k$,
$\|\Gamma^{(k)}_f\|_{\square^k_d} \le \|f\|_{U^{d+1}}$. -/
theorem cutNorm_cayleyWeight_le_realGowersNorm {d k : ℕ} (hd : 1 ≤ d) (hdk : d + 1 ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    Hypergraph.cutNorm d (cayleyWeight k f) ≤ realGowersNorm (d + 1) f := by
  classical
  rw [Hypergraph.cutNorm_le_iff]
  intro S
  let headIdx : Fin (d + 1) → Fin k := fun i ↦ ⟨i.1, by omega⟩
  let tailIdx : Fin (k - (d + 1)) → Fin k := fun j ↦ ⟨d + 1 + j.1, by omega⟩
  have hhead_inj : Function.Injective headIdx := fun i₁ i₂ h ↦
    Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
  let eSplit : (Fin k → G) ≃ (Fin (d + 1) → G) × (Fin (k - (d + 1)) → G) :=
    { toFun x := (fun i ↦ x (headIdx i), fun j ↦ x (tailIdx j))
      invFun p i :=
        if hi : i.1 < d + 1 then p.1 ⟨i.1, hi⟩
        else p.2 ⟨i.1 - (d + 1), by omega⟩
      left_inv x := by
        ext i
        by_cases hi : i.1 < d + 1
        · simp [hi, headIdx]
        · have hsub : d + 1 + (i.1 - (d + 1)) = i.1 := by omega
          simp [hi, tailIdx, hsub]
      right_inv p := by
        ext i
        · simp [headIdx, i.isLt]
        · have hnot : ¬(d + 1 + i.1 < d + 1) := by omega
          simp [tailIdx, hnot] }
  have hsum_split (x : Fin (d + 1) → G) (z : Fin (k - (d + 1)) → G) :
      sumOp k (eSplit.symm (x, z)) = sumOp (d + 1) x + sumOp (k - (d + 1)) z := by
    rw [sumOp_def, sumOp_def, sumOp_def]
    let eFin : Fin k ≃ Fin (d + 1) ⊕ Fin (k - (d + 1)) :=
      { toFun i := if hi : i.1 < d + 1 then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - (d + 1), by omega⟩
        invFun s := match s with
          | Sum.inl i => headIdx i
          | Sum.inr j => tailIdx j
        left_inv i := by
          by_cases hi : i.1 < d + 1
          · simp [hi, headIdx]
          · dsimp only
            rw [dite_eq_right hi]
            exact Fin.ext (by dsimp [tailIdx]; omega)
        right_inv s := by
          rcases s with i | j
          · simp [headIdx, i.isLt]
          · have hnot : ¬(d + 1 + j.1 < d + 1) := by omega
            simp [tailIdx, hnot] }
    rw [Fintype.sum_equiv eFin _ (fun s ↦ match s with
        | Sum.inl i => x i
        | Sum.inr j => z j) (fun i ↦ by
        by_cases hi : i.1 < d + 1
        · have h1 : eSplit.symm (x, z) i = x ⟨i.1, hi⟩ := by
            dsimp only [eSplit]; exact dite_eq_left hi
          have h2 : eFin i = Sum.inl ⟨i.1, hi⟩ := by
            dsimp only [eFin]; exact dite_eq_left hi
          rw [h1, h2]
        · have h1 : eSplit.symm (x, z) i = z ⟨i.1 - (d + 1), by omega⟩ := by
            dsimp only [eSplit]; exact dite_eq_right hi
          have h2 : eFin i = Sum.inr ⟨i.1 - (d + 1), by omega⟩ := by
            dsimp only [eFin]; exact dite_eq_right hi
          rw [h1, h2]),
      Fintype.sum_sum_type]
  have hexp_split :
      (𝔼 x : Fin k → G, cayleyWeight k f x *
          ∏ B : {B : Finset (Fin k) // B.card = d},
            if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0) =
        𝔼 z : Fin (k - (d + 1)) → G,
          𝔼 x : Fin (d + 1) → G,
            cayleyWeight (d + 1) (translateOp (sumOp (k - (d + 1)) z) f) x *
              ∏ B : {B : Finset (Fin k) // B.card = d},
                if (fun j : ↥B.1 ↦ eSplit.symm (x, z) j.1) ∈ S B then (1 : ℝ) else 0 := by
    rw [← Fintype.expect_equiv eSplit.symm
      (fun p ↦ cayleyWeight k f (eSplit.symm p) *
        ∏ B : {B : Finset (Fin k) // B.card = d},
          if (fun j : ↥B.1 ↦ eSplit.symm p j.1) ∈ S B then (1 : ℝ) else 0)
      (fun x ↦ cayleyWeight k f x *
        ∏ B : {B : Finset (Fin k) // B.card = d},
          if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0)
      (fun _ ↦ rfl), ← univ_product_univ, expect_product, expect_comm]
    refine expect_congr rfl fun z _ ↦ expect_congr rfl fun x _ ↦ ?_
    rw [cayleyWeight_def, cayleyWeight_def, translateOp_apply, hsum_split]
  rw [hexp_split]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ ↦ ?_)
  have hhead_sub (B : {B : Finset (Fin k) // B.card = d}) :
      ∃ D : {D : Finset (Fin (d + 1)) // D.card = d},
        ∀ i : Fin (d + 1), headIdx i ∈ B.1 → i ∈ D.1 := by
    let S0 : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun i : Fin (d + 1) ↦ headIdx i ∈ B.1
    have hcard_le : S0.card ≤ d := by
      have hinj_emb : S0.map ⟨headIdx, hhead_inj⟩ ⊆ B.1 := by
        intro j hj
        rw [mem_map] at hj
        obtain ⟨i, hi, rfl⟩ := hj
        exact (mem_filter.mp hi).2
      have hc := card_le_card hinj_emb
      rw [card_map, B.2] at hc
      exact hc
    obtain ⟨D0, hSD, _, hDc⟩ := Finset.exists_subsuperset_card_eq (subset_univ S0) hcard_le
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨D0, hDc⟩, fun i hi ↦ hSD (mem_filter.mpr ⟨mem_univ i, hi⟩)⟩
  choose D_of hD_of using hhead_sub
  let u : ∀ D : {D : Finset (Fin (d + 1)) // D.card = d}, (↥D.1 → G) → ℝ := fun D w ↦
    ∏ B ∈ Finset.univ.filter (fun B ↦ D_of B = D),
      if hB : D_of B = D then
        if (fun j : ↥B.1 ↦
            if hj : j.1.1 < d + 1 then
              w ⟨⟨j.1.1, hj⟩, hB ▸ hD_of B ⟨j.1.1, hj⟩ (by
                change (⟨j.1.1, _⟩ : Fin k) ∈ B.1
                exact j.2)⟩
            else z ⟨j.1.1 - (d + 1), by omega⟩) ∈ S B then (1 : ℝ) else 0
      else 1
  have hu_icc : ∀ D w, u D w ∈ Set.Icc 0 1 := fun D w ↦ by
    dsimp only [u]
    refine ⟨prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
      prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num) fun _ _ ↦ by split_ifs <;> norm_num⟩
  have hprod_eq (x : Fin (d + 1) → G) :
      (∏ B : {B : Finset (Fin k) // B.card = d},
          if (fun j : ↥B.1 ↦ eSplit.symm (x, z) j.1) ∈ S B then (1 : ℝ) else 0) =
        ∏ D : {D : Finset (Fin (d + 1)) // D.card = d}, u D (fun i ↦ x i.1) := by
    have hfib := prod_fiberwise (s := (Finset.univ : Finset {B : Finset (Fin k) // B.card = d}))
      (g := D_of)
      (f := fun B ↦ if (fun j : ↥B.1 ↦ eSplit.symm (x, z) j.1) ∈ S B then (1 : ℝ) else 0)
    rw [← hfib]
    refine prod_congr rfl fun D _ ↦ ?_
    dsimp only [u]
    refine prod_congr rfl fun B hB ↦ ?_
    have hBD : D_of B = D := (mem_filter.mp hB).2
    rw [dite_eq_left hBD]
    refine congrArg (fun g : ↥B.1 → G ↦ if g ∈ S B then (1 : ℝ) else 0) ?_
    ext j
    rfl
  simp_rw [hprod_eq]
  have hcut := Hypergraph.abs_expect_mul_prod_Icc_zero_one_le_cutNorm d
    (cayleyWeight (d + 1) (translateOp (sumOp (k - (d + 1)) z) f)) u hu_icc
  have htrans :
      Hypergraph.cutNorm d (cayleyWeight (d + 1) (translateOp (sumOp (k - (d + 1)) z) f)) =
        Hypergraph.cutNorm d (cayleyWeight (d + 1) f) :=
    cutNorm_cayleyWeight_translateOp (Nat.le_add_left 1 d) d _ f
  have hoct : Hypergraph.cutNorm d (cayleyWeight (d + 1) f) ≤ realGowersNorm (d + 1) f := by
    have hc := Hypergraph.cutNorm_pred_le_octNorm (by omega : 2 ≤ d + 1) (cayleyWeight (d + 1) f)
    rw [octNorm_cayleyWeight (Nat.le_add_left 1 d)] at hc
    exact hc
  exact hcut.trans (htrans.le.trans hoct)

/-- Forward uniformity-to-quasirandomness implication: if $A \subseteq G$ is $\varepsilon$-uniform
of degree $d \ge 1$, then for every $k \ge d + 1$ the Cayley $k$-graph $\Gamma^{(k)}_A$ is
$\varepsilon$-quasirandom of order $d$. -/
theorem isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    {G : Type*} [AddCommGroup G] [Fintype G] {A : Set G} (hA : IsUniformSet d ε A)
    {k : ℕ} (hk : d + 1 ≤ k) :
    (cayleyHypergraph k A).IsQuasirandomOfOrder d ε := by
  rw [Hypergraph.SymUniform.isQuasirandomOfOrder_iff, discrepancy_cayleyHypergraph (by omega)]
  exact (cutNorm_cayleyWeight_le_realGowersNorm hd hk (balancedIndicator A)).trans
    (isUniformSet_iff.mp hA)

end ForwardUniformity

end Papers.arxiv_2305_03012
