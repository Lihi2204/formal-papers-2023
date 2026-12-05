module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2305_03012.Cayley
public import Papers.arxiv_2305_03012.CompleteSystem

/-!
# 7-Way Quantitative Equivalence for Quasirandom Cayley Hypergraphs

This module formalizes the 7-way polynomial equivalence theorem of Davi Castro-Silva, *Quasirandom
additive sets and Cayley hypergraphs* (`arXiv:2305.03012v1`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, and `Quot.sound`):

1. **Polynomial equivalence predicates for additive sets**:
   `ArePolynomiallyEquivalent`, `ArePairwisePolynomiallyEquivalent`, and `PolyImplies`, quantified
   universe-polymorphically over finite additive abelian groups `G : Type u`.
2. **The seven quasirandomness properties `cayleyEquivProp`**:
   `(0)` degree-`d` additive set uniformity, `(1)` few $\Phi_{k, d}$ patterns, `(2)` small
   `d`-discrepancy of $\Gamma^{(k)}_A$, `(3)` counting all `d`-linear `k`-graphs, `(4)` counting
   all `(d + 1)`-simple `k`-graphs, `(5)` few squashed octahedra $\mathrm{Oct}^{(k)}_{d+1}$, and
   `(6)` small `(d + 1)`-deviation of $\Gamma^{(k)}_A$, polymorphic in both the ambient group
   universe `u` and the pattern hypergraph vertex universe `v`.
3. **7-Way Equivalence Theorem (`cayley_equivalence`)**:
   pairwise polynomial equivalence of all seven properties for $1 \le d$ and $d + 1 \le k$.
4. **Joint non-degenerate non-vacuity witness (`exists_cayley_equivalence_nonvacuous_witness`)**:
   constructing for every $1 \le d$, $d + 1 \le k$, $K \in \mathbb{R}$, and $\varepsilon > 0$ an
   odd modulus $N \ge 5$ on which $\{0, 1\} \subseteq \mathbb{Z}/N\mathbb{Z}$ is not a subgroup
   coset and satisfies $K / \varepsilon^K \le |\mathbb{Z}/N\mathbb{Z}|$, non-trivial density,
   strictly positive $U^{d+1}$-norm, and all seven properties at threshold $\varepsilon$.

## Source correspondence

* `intro.tex` (`arXiv:2305.03012v1`):
  `Papers.arxiv_2305_03012.cayleyEquivProp`, `Papers.arxiv_2305_03012.cayley_equivalence`.
* `equiv.tex` (`arXiv:2305.03012v1`):
  `Papers.arxiv_2305_03012.ArePolynomiallyEquivalent`,
  `Papers.arxiv_2305_03012.ArePairwisePolynomiallyEquivalent`,
  `Papers.arxiv_2305_03012.PolyImplies`, `Papers.arxiv_2305_03012.cayleyEquivProp`,
  `Papers.arxiv_2305_03012.cayley_equivalence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup TauCeti
open scoped BigOperators

/-! ### Polynomial Equivalence of Additive-Set Properties and the 7-Way Equivalence -/

section CayleyEquivalence

/-- Unbundled polynomial equivalence for error-indexed properties on subsets `A ⊆ G` of finite
additive abelian groups `G : Type u` (sized by `Fintype.card G`). -/
def ArePolynomiallyEquivalent.{u}
    (P₁ P₂ : ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (ε : ℝ),
    0 < ε → ε ≤ 1 → K / ε ^ K ≤ (Fintype.card G : ℝ) →
      (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ A c → P₂ A ε) ∧
        (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₂ A c → P₁ A ε)
/-- Definitional characterization of `ArePolynomiallyEquivalent`. -/
lemma arePolynomiallyEquivalent_def.{u}
    (P₁ P₂ : ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop) :
    ArePolynomiallyEquivalent.{u} P₁ P₂ ↔
      ∃ K : ℝ, 0 < K ∧ ∀ {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (ε : ℝ),
        0 < ε → ε ≤ 1 → K / ε ^ K ≤ (Fintype.card G : ℝ) →
          (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ A c → P₂ A ε) ∧
            (∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₂ A c → P₁ A ε) := Iff.rfl

/-- Unbundled pairwise polynomial equivalence for a finite family of additive-set properties. -/
def ArePairwisePolynomiallyEquivalent.{u} {m : ℕ}
    (P : Fin m → ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop) : Prop :=
  ∀ i j : Fin m, ArePolynomiallyEquivalent.{u} (P i) (P j)
/-- Definitional characterization of `ArePairwisePolynomiallyEquivalent`. -/
lemma arePairwisePolynomiallyEquivalent_def.{u} {m : ℕ}
    (P : Fin m → ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop) :
    ArePairwisePolynomiallyEquivalent.{u} P ↔
      ∀ i j : Fin m, ArePolynomiallyEquivalent.{u} (P i) (P j) := Iff.rfl

/-- Unbundled one-directional polynomial implication for additive-set properties. -/
def PolyImplies.{u}
    (P₁ P₂ : ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (ε : ℝ),
    0 < ε → ε ≤ 1 → K / ε ^ K ≤ (Fintype.card G : ℝ) →
      ∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ A c → P₂ A ε
/-- Definitional characterization of `PolyImplies`. -/
lemma polyImplies_def.{u}
    (P₁ P₂ : ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop) :
    PolyImplies.{u} P₁ P₂ ↔
      ∃ K : ℝ, 0 < K ∧ ∀ {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (ε : ℝ),
        0 < ε → ε ≤ 1 → K / ε ^ K ≤ (Fintype.card G : ℝ) →
          ∀ c : ℝ, 0 < c → c ≤ 1 → c ≤ ε ^ K / K → P₁ A c → P₂ A ε := Iff.rfl

private abbrev CayleyObj.{u} := Σ (G : Type u), AddCommGroup G × Fintype G × Set G
private def cayleySize.{u} (X : CayleyObj.{u}) : ℕ := @Fintype.card X.1 X.2.2.1
private def liftCayleyProp.{u}
    (P : ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop)
    (X : CayleyObj.{u}) (c : ℝ) : Prop := @P X.1 X.2.1 X.2.2.1 X.2.2.2 c

private lemma arePolynomiallyEquivalent_eq_lift.{u}
    (P₁ P₂ : ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop) :
    ArePolynomiallyEquivalent.{u} P₁ P₂ ↔
      Hypergraph.ArePolynomiallyEquivalent cayleySize.{u}
        (liftCayleyProp.{u} P₁) (liftCayleyProp.{u} P₂) := by
  rw [arePolynomiallyEquivalent_def, Hypergraph.arePolynomiallyEquivalent_def]
  exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun X ε hε0 hε1 hsz ↦
      @h X.1 X.2.1 X.2.2.1 X.2.2.2 ε hε0 hε1 hsz⟩,
    fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun {G} hG hF A ε hε0 hε1 hsz ↦
      h ⟨G, hG, hF, A⟩ ε hε0 hε1 hsz⟩⟩

/-- The seven quasirandomness properties for an additive subset `A ⊆ G` and its Cayley `k`-graph
`Γ^{(k)}_A` (`d + 1 ≤ k`):
`(0)` degree-`d` set uniformity, `(1)` few `Φ_{k, d}` patterns, `(2)` small `d`-discrepancy of
`Γ^{(k)}_A`, `(3)` counting all `d`-linear `k`-graphs, `(4)` counting all `(d + 1)`-simple
`k`-graphs, `(5)` few squashed octahedra `Oct^{(k)}_{d+1}`, and `(6)` small `(d + 1)`-deviation of
`Γ^{(k)}_A`. -/
def cayleyEquivProp.{u, v} (k d : ℕ) (hk : d + 1 ≤ k) :
    Fin 7 → ∀ {G : Type u} [AddCommGroup G] [Fintype G], Set G → ℝ → Prop
  | 0, _, _, _, A, c => IsUniformSet d c A
  | 1, _, _, _, A, c => completeSystemProb k d A ≤ setDensity A ^ (2 ^ (k.choose d)) + c
  | 2, _, _, _, A, c => (cayleyHypergraph k A).discrepancy d ≤ c
  | 3, _, _, _, A, c => ∀ (U : Type v) [Fintype U] (F : UniformHypergraph k U),
      F.IsLinearOfOrder d →
        |(cayleyHypergraph k A).homDensity F - setDensity A ^ #F.edges| ≤ (#F.edges : ℝ) * c
  | 4, _, _, _, A, c => ∀ (U : Type v) [Fintype U] (F : UniformHypergraph k U),
      F.IsSimpleOfOrder (d + 1) →
        |(cayleyHypergraph k A).homDensity F - setDensity A ^ #F.edges| ≤ (#F.edges : ℝ) * c
  | 5, _, _, _, A, c =>
      (cayleyHypergraph k A).homDensity (UniformHypergraph.squashedOctahedron k (d + 1) hk) ≤
        setDensity A ^ (2 ^ (d + 1)) + c
  | 6, _, _, _, A, c => (cayleyHypergraph k A).deviation (d + 1) hk ≤ c
/-- Item `(0)` of `cayleyEquivProp`: degree-`d` additive set uniformity of `A`. -/
@[simp, grind =] theorem cayleyEquivProp_zero.{u, v} {k d : ℕ} (hk : d + 1 ≤ k)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ) :
    cayleyEquivProp.{u, v} k d hk 0 A c ↔ IsUniformSet d c A := Iff.rfl
/-- Item `(1)` of `cayleyEquivProp`: upper bound on the $\Phi_{k, d}$ pattern probability. -/
@[simp, grind =] theorem cayleyEquivProp_one.{u, v} {k d : ℕ} (hk : d + 1 ≤ k)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ) :
    cayleyEquivProp.{u, v} k d hk 1 A c ↔
      completeSystemProb k d A ≤ setDensity A ^ (2 ^ (k.choose d)) + c := Iff.rfl
/-- Item `(2)` of `cayleyEquivProp`: order-`d` discrepancy bound on `cayleyHypergraph k A`. -/
@[simp, grind =] theorem cayleyEquivProp_two.{u, v} {k d : ℕ} (hk : d + 1 ≤ k)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ) :
    cayleyEquivProp.{u, v} k d hk 2 A c ↔ (cayleyHypergraph k A).discrepancy d ≤ c := Iff.rfl
/-- Item `(3)` of `cayleyEquivProp`: counting all `d`-linear `k`-uniform hypergraphs. -/
@[simp, grind =] theorem cayleyEquivProp_three.{u, v} {k d : ℕ} (hk : d + 1 ≤ k)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ) :
    cayleyEquivProp.{u, v} k d hk 3 A c ↔
      ∀ (U : Type v) [Fintype U] (F : UniformHypergraph k U), F.IsLinearOfOrder d →
        |(cayleyHypergraph k A).homDensity F - setDensity A ^ #F.edges| ≤
          (#F.edges : ℝ) * c := Iff.rfl
/-- Item `(4)` of `cayleyEquivProp`: counting all `(d + 1)`-simple `k`-uniform hypergraphs. -/
@[simp, grind =] theorem cayleyEquivProp_four.{u, v} {k d : ℕ} (hk : d + 1 ≤ k)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ) :
    cayleyEquivProp.{u, v} k d hk 4 A c ↔
      ∀ (U : Type v) [Fintype U] (F : UniformHypergraph k U), F.IsSimpleOfOrder (d + 1) →
        |(cayleyHypergraph k A).homDensity F - setDensity A ^ #F.edges| ≤
          (#F.edges : ℝ) * c := Iff.rfl
/-- Item `(5)` of `cayleyEquivProp`: upper bound on squashed octahedron homomorphism density. -/
@[simp, grind =] theorem cayleyEquivProp_five.{u, v} {k d : ℕ} (hk : d + 1 ≤ k)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ) :
    cayleyEquivProp.{u, v} k d hk 5 A c ↔
      (cayleyHypergraph k A).homDensity (UniformHypergraph.squashedOctahedron k (d + 1) hk) ≤
        setDensity A ^ (2 ^ (d + 1)) + c := Iff.rfl
/-- Item `(6)` of `cayleyEquivProp`: order-`(d + 1)` deviation bound on `cayleyHypergraph k A`. -/
@[simp, grind =] theorem cayleyEquivProp_six.{u, v} {k d : ℕ} (hk : d + 1 ≤ k)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ) :
    cayleyEquivProp.{u, v} k d hk 6 A c ↔ (cayleyHypergraph k A).deviation (d + 1) hk ≤ c := Iff.rfl

private theorem cayleyEquivProp_mono.{u, v} {k d : ℕ} (hk : d + 1 ≤ k) (i : Fin 7)
    {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    cayleyEquivProp.{u, v} k d hk i A c₁ → cayleyEquivProp.{u, v} k d hk i A c₂ := by
  fin_cases i <;> dsimp only [cayleyEquivProp]
  · exact fun h ↦ isUniformSet_iff.mpr ((isUniformSet_iff.mp h).trans hc)
  · exact fun h ↦ h.trans (add_le_add_right hc _)
  · exact fun h ↦ h.trans hc
  · exact fun h U _ F hF ↦ (h U F hF).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  · exact fun h U _ F hF ↦ (h U F hF).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  · exact fun h ↦ h.trans (add_le_add_right hc _)
  · exact fun h ↦ h.trans hc

private lemma cayleyPowerLaw.{u, v} {k d : ℕ} (hk : d + 1 ≤ k) (i j : Fin 7) {M a : ℝ}
    (hM : 1 ≤ M) (ha : 0 < a)
    (h : ∀ {G : Type u} [AddCommGroup G] [Fintype G] (A : Set G) (c : ℝ),
      0 < c → c ≤ 1 → cayleyEquivProp.{u, v} k d hk i A c →
        cayleyEquivProp.{u, v} k d hk j A (M * c ^ a)) :
    Hypergraph.PolyImplies cayleySize.{u}
      (liftCayleyProp.{u} (cayleyEquivProp.{u, v} k d hk i))
      (liftCayleyProp.{u} (cayleyEquivProp.{u, v} k d hk j)) :=
  Hypergraph.polyImplies_of_power_law cayleySize.{u} _ _
    (fun X _ _ _ hle _ ↦ @cayleyEquivProp_mono.{u, v} k d hk j X.1 X.2.1 X.2.2.1 X.2.2.2 _ _ hle)
    hM ha fun X c hc0 hc1 hi ↦ @h X.1 X.2.1 X.2.2.1 X.2.2.2 c hc0 hc1.le hi

/-- **7-Way Quantitative Equivalence for Quasirandom Cayley Hypergraphs**: for `1 ≤ d` and
`d + 1 ≤ k`, the seven additive-set and Cayley-hypergraph quasirandomness properties
`cayleyEquivProp k d hk` are pairwise polynomially equivalent. -/
theorem cayley_equivalence.{u, v} {k d : ℕ} (hd : 1 ≤ d) (hk : d + 1 ≤ k) :
    ArePairwisePolynomiallyEquivalent.{u} (cayleyEquivProp.{u, v} k d hk) := by
  have hdk : d < k := by omega
  let L (i : Fin 7) := liftCayleyProp.{u} (cayleyEquivProp.{u, v} k d hk i)
  have hrefl (i : Fin 7) : Hypergraph.PolyImplies cayleySize.{u} (L i) (L i) :=
    Hypergraph.polyImplies_refl cayleySize.{u} (L i)
      (fun X _ _ _ hle _ ↦ @cayleyEquivProp_mono.{u, v} k d hk i X.1 X.2.1 X.2.2.1 X.2.2.2 _ _ hle)
  have h02 : Hypergraph.PolyImplies cayleySize.{u} (L 0) (L 2) :=
    cayleyPowerLaw.{u, v} hk 0 2 le_rfl zero_lt_one fun A c _ _ h0 ↦ by
      change (cayleyHypergraph k A).discrepancy d ≤ 1 * c ^ (1 : ℝ)
      rw [Real.rpow_one, one_mul, ← Hypergraph.SymUniform.isQuasirandomOfOrder_iff d c _]
      exact isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet hd h0 hk
  have h23 : Hypergraph.PolyImplies cayleySize.{u} (L 2) (L 3) :=
    cayleyPowerLaw.{u, v} hk 2 3 le_rfl zero_lt_one fun {G} _ _ A c _ _ h2 ↦ by
      have hne : Nonempty G := ⟨0⟩
      intro U _ F hF
      have hlin := Hypergraph.SymUniform.abs_homDensity_sub_pow_le_card_edges_mul_discrepancy hdk F
        hF (cayleyHypergraph k A)
      rw [edgeDensity_cayleyHypergraph (by omega : 1 ≤ k) A] at hlin
      simpa only [Real.rpow_one, one_mul] using
        hlin.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have h31 : Hypergraph.PolyImplies cayleySize.{u} (L 3) (L 1) := by
    let M : ℝ := ((2 ^ (k.choose d) : ℕ) : ℝ)
    have hM1 : 1 ≤ M := Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 zero_lt_two)
    refine cayleyPowerLaw.{u, v} hk 3 1 hM1 zero_lt_one fun A c _ _ h3 ↦ ?_
    change completeSystemProb k d A ≤ setDensity A ^ (2 ^ (k.choose d)) + M * c ^ (1 : ℝ)
    rw [Real.rpow_one, completeSystemProb_eq_homDensity_towsnerGraph hdk A]
    let eU : UniformHypergraph.towsnerVertex k d ≃
        ULift.{v} (UniformHypergraph.towsnerVertex k d) := Equiv.ulift.symm
    have hM := (le_abs_self _).trans (h3 (ULift.{v} (UniformHypergraph.towsnerVertex k d))
      ((UniformHypergraph.towsnerGraph k d).mapEquiv eU)
      ((UniformHypergraph.isLinearOfOrder_mapEquiv_iff eU
        (UniformHypergraph.towsnerGraph k d)).mpr
        (UniformHypergraph.towsnerGraph_isLinearOfOrder k d)))
    rw [Hypergraph.SymUniform.homDensity_mapEquiv eU (UniformHypergraph.towsnerGraph k d)
        (cayleyHypergraph k A),
      UniformHypergraph.card_edges_mapEquiv eU (UniformHypergraph.towsnerGraph k d),
      UniformHypergraph.card_edges_towsnerGraph hdk] at hM
    dsimp only [M]; linarith
  have h12 : Hypergraph.PolyImplies cayleySize.{u} (L 1) (L 2) := by
    let a : ℝ := (1 : ℝ) / ((2 ^ (k.choose d) : ℕ) : ℝ)
    let B : ℝ := (2 : ℝ) ^ (2 ^ (k.choose d + 1))
    have ha0 : 0 < a := by positivity
    have hBa1 : 1 ≤ B ^ a := Real.one_le_rpow (one_le_pow₀ (by norm_num)) ha0.le
    refine cayleyPowerLaw.{u, v} hk 1 2 hBa1 (mul_pos ha0 ha0) fun {G} _ _ A c hc0 _ h1 ↦ ?_
    have hne : Nonempty G := ⟨0⟩
    let H := cayleyHypergraph k A
    have h1' : H.homDensity (UniformHypergraph.towsnerGraph k d) ≤
        H.edgeDensity ^ (2 ^ (k.choose d)) + c := by
      have h10 : completeSystemProb k d A ≤ setDensity A ^ (2 ^ (k.choose d)) + c := h1
      rwa [completeSystemProb_eq_homDensity_towsnerGraph hdk A,
        ← edgeDensity_cayleyHypergraph (by omega : 1 ≤ k) A] at h10
    have hdev := Hypergraph.SymUniform.weightedHomDensity_towsnerGraph_sub_le hdk H h1'
    let g : (Fin k → G) → ℝ := fun x ↦ H.indicator x - H.edgeDensity
    have hdiag : Hypergraph.towsnerDiag d g ≤ B * c ^ a := by
      rwa [Hypergraph.towsnerDiag_eq_weightedHomDensity hdk
        H.isSymmetricTupleFun_indicator_sub_edgeDensity]
    have hcut : H.discrepancy d ≤ Hypergraph.towsnerNorm d g := by
      rw [Hypergraph.SymUniform.discrepancy_def]; exact Hypergraph.cutNorm_le_towsnerNorm hdk g
    have hnorm : Hypergraph.towsnerNorm d g ≤ B ^ a * c ^ (a * a) := by
      rw [Hypergraph.towsnerNorm_def]
      calc (Hypergraph.towsnerDiag d g) ^ a ≤ (B * c ^ a) ^ a :=
            Real.rpow_le_rpow (Hypergraph.towsnerDiag_nonneg hdk.le g) hdiag ha0.le
        _ = B ^ a * (c ^ a) ^ a := Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le a)
        _ = B ^ a * c ^ (a * a) := by rw [← Real.rpow_mul hc0.le]
    exact hcut.trans hnorm
  have h20 : Hypergraph.PolyImplies cayleySize.{u} (L 2) (L 0) :=
    cayleyPowerLaw.{u, v} hk 2 0 (by norm_num : (1 : ℝ) ≤ 2) (cayleyUniformExponent_pos k d)
      fun A c _ _ h2 ↦ isUniformSet_of_isQuasirandomOfOrder_cayleyHypergraph hd hk
        ((Hypergraph.SymUniform.isQuasirandomOfOrder_iff d c _).mpr h2)
  have h04 : Hypergraph.PolyImplies cayleySize.{u} (L 0) (L 4) :=
    cayleyPowerLaw.{u, v} hk 0 4 le_rfl zero_lt_one fun A c _ _ h0 U _ F hF ↦ by
      have hsimp := abs_homDensity_cayleyHypergraph_sub_pow_le_of_isSimpleOfOrder hd F hF A
      simpa only [Real.rpow_one, one_mul] using
        hsimp.trans (mul_le_mul_of_nonneg_left (isUniformSet_iff.mp h0) (Nat.cast_nonneg _))
  have h45 : Hypergraph.PolyImplies cayleySize.{u} (L 4) (L 5) := by
    let M : ℝ := ((2 ^ (d + 1) : ℕ) : ℝ)
    have hM1 : 1 ≤ M := Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 zero_lt_two)
    refine cayleyPowerLaw.{u, v} hk 4 5 hM1 zero_lt_one fun A c _ _ h4 ↦ ?_
    change (cayleyHypergraph k A).homDensity (UniformHypergraph.squashedOctahedron k (d + 1) hk) ≤
      setDensity A ^ (2 ^ (d + 1)) + M * c ^ (1 : ℝ)
    rw [Real.rpow_one]
    let eU : ((Fin (d + 1) × Bool) ⊕ Fin (k - (d + 1))) ≃
        ULift.{v} ((Fin (d + 1) × Bool) ⊕ Fin (k - (d + 1))) := Equiv.ulift.symm
    have hoct := (le_abs_self _).trans (h4 (ULift.{v} ((Fin (d + 1) × Bool) ⊕ Fin (k - (d + 1))))
      ((UniformHypergraph.squashedOctahedron k (d + 1) hk).mapEquiv eU)
      ((UniformHypergraph.isSimpleOfOrder_mapEquiv_iff eU
        (UniformHypergraph.squashedOctahedron k (d + 1) hk)).mpr
        (UniformHypergraph.squashedOctahedron_isSimpleOfOrder hk)))
    rw [Hypergraph.SymUniform.homDensity_mapEquiv eU
        (UniformHypergraph.squashedOctahedron k (d + 1) hk) (cayleyHypergraph k A),
      UniformHypergraph.card_edges_mapEquiv eU
        (UniformHypergraph.squashedOctahedron k (d + 1) hk),
      UniformHypergraph.card_edges_squashedOctahedron k (d + 1) hk] at hoct
    dsimp only [M]; linarith
  have h56 : Hypergraph.PolyImplies cayleySize.{u} (L 5) (L 6) :=
    cayleyPowerLaw.{u, v} hk 5 6 (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (d + 2)))
      (by positivity : (0 : ℝ) < (1 : ℝ) / ((2 ^ (d + 1) : ℕ) : ℝ)) fun _ _ _ _ h5 ↦
      deviation_cayleyHypergraph_le_of_homDensity_squashedOctahedron_le hk h5
  have h60 : Hypergraph.PolyImplies cayleySize.{u} (L 6) (L 0) :=
    cayleyPowerLaw.{u, v} hk 6 0 le_rfl
      (by positivity : (0 : ℝ) < (1 : ℝ) / ((2 ^ (d + 1) : ℕ) : ℝ)) fun A c _ _ h6 ↦ by
      change IsUniformSet d (1 * c ^ _) A; rw [one_mul]
      exact isUniformSet_of_deviation_cayleyHypergraph_le hk h6
  have hto0 : ∀ i : Fin 7, Hypergraph.PolyImplies cayleySize.{u} (L i) (L 0) := fun i ↦ by
    fin_cases i
    · exact hrefl 0
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h12 h20
    · exact h20
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h31
        (Hypergraph.polyImplies_trans cayleySize.{u} h12 h20)
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h45
        (Hypergraph.polyImplies_trans cayleySize.{u} h56 h60)
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h56 h60
    · exact h60
  have hfrom0 : ∀ j : Fin 7, Hypergraph.PolyImplies cayleySize.{u} (L 0) (L j) := fun j ↦ by
    fin_cases j
    · exact hrefl 0
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h02
        (Hypergraph.polyImplies_trans cayleySize.{u} h23 h31)
    · exact h02
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h02 h23
    · exact h04
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h04 h45
    · exact Hypergraph.polyImplies_trans cayleySize.{u} h04
        (Hypergraph.polyImplies_trans cayleySize.{u} h45 h56)
  intro i j
  rw [arePolynomiallyEquivalent_eq_lift, Hypergraph.arePolynomiallyEquivalent_iff_polyImplies]
  exact ⟨Hypergraph.polyImplies_trans cayleySize.{u} (hto0 i) (hfrom0 j),
    Hypergraph.polyImplies_trans cayleySize.{u} (hto0 j) (hfrom0 i)⟩

end CayleyEquivalence

/-! ### Joint Non-Degenerate Intended-Domain Non-Vacuity Witness -/
section NonVacuityWitness
/-- Joint non-vacuity witness for `cayley_equivalence`: for every `1 ≤ d`, `d + 1 ≤ k`, `K : ℝ`,
and `ε > 0`, there exists an odd modulus `N ≥ 5` such that `A = {0, 1}` in `ZMod N` satisfies
`K / ε ^ K ≤ |ZMod N|`, `0 < setDensity A < 1`, `A` is not a coset of any additive subgroup of
`ZMod N`, `0 < ‖A - δ‖_{U^{d+1}}`, and all seven properties of `cayleyEquivProp.{0, v} k d hk`
hold at threshold `ε`. -/
theorem exists_cayley_equivalence_nonvacuous_witness.{v} {k d : ℕ} (hd : 1 ≤ d)
    (hk : d + 1 ≤ k) {K ε : ℝ} (hε0 : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N),
      5 ≤ N ∧ Odd N ∧
        let A : Set (ZMod N) := {0, 1}
        K / ε ^ K ≤ (Fintype.card (ZMod N) : ℝ) ∧
          0 < setDensity A ∧ setDensity A < 1 ∧
          (¬ ∃ (H : AddSubgroup (ZMod N)) (g : ZMod N),
            A = (fun h : H ↦ g + (h : ZMod N)) '' (Set.univ : Set H)) ∧
          0 < realGowersNorm (d + 1) (balancedIndicator A) ∧
          ∀ i : Fin 7, cayleyEquivProp.{0, v} k d hk i A ε := by
  let p₂ : ℝ := (2 : ℝ) ^ (k.choose d + d + 1); let η : ℝ := min 1 (ε / p₂)
  have hp₂_pos : 0 < p₂ := by positivity
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε0 hp₂_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _; have hη_le_div : η ≤ ε / p₂ := min_le_right _ _
  have hη_le_ε : η ≤ ε := hη_le_div.trans (div_le_self hε0.le (one_le_pow₀ (by norm_num)))
  let c₀ : ℕ := Nat.ceil (K / ε ^ K); let c₁ : ℕ := Nat.ceil (4 / η ^ (2 ^ (d + 1)))
  let N : ℕ := 2 * (c₀ + c₁ + 2) + 1
  have hN5 : 5 ≤ N := by dsimp [N]; omega
  let _ : NeZero N := ⟨by omega⟩; let _ : Fact (1 < N) := ⟨by omega⟩
  have hNodd : Odd N := ⟨c₀ + c₁ + 2, rfl⟩
  have hN_ge_K : K / ε ^ K ≤ (Fintype.card (ZMod N) : ℝ) := by
    rw [ZMod.card N]; exact (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [N]; omega : c₀ ≤ N))
  let A : Set (ZMod N) := {0, 1}; let Afin : Finset (ZMod N) := {0, 1}
  have hmemA (x : ZMod N) : x ∈ Afin ↔ x ∈ A := by simp [Afin, A]
  let _ : Fintype A := Fintype.ofFinset Afin hmemA
  have hcardA : Nat.card A = 2 := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_ofFinset Afin hmemA]; exact Finset.card_pair zero_ne_one
  have hdens : setDensity A = 2 / (N : ℝ) := by
    rw [setDensity_def, hcardA, ZMod.card N, Nat.cast_ofNat]
  have hdens_pos : 0 < setDensity A := by rw [hdens]; positivity
  have hdens_lt1 : setDensity A < 1 := by
    rw [hdens, div_lt_one (by positivity)]; exact_mod_cast (by omega : 2 < N)
  have hnot_coset : ¬ ∃ (H : AddSubgroup (ZMod N)) (g : ZMod N),
      A = (fun h : H ↦ g + (h : ZMod N)) '' (Set.univ : Set H) := by
    rintro ⟨H, g, hcos⟩
    have hg_mem : g ∈ A := by rw [hcos]; exact ⟨0, trivial, by simp⟩
    have h0_mem : (0 : ZMod N) ∈ (fun h : H ↦ g + (h : ZMod N)) '' Set.univ := by
      rw [← hcos]; simp [A]
    have h1_mem : (1 : ZMod N) ∈ (fun h : H ↦ g + (h : ZMod N)) '' Set.univ := by
      rw [← hcos]; simp [A]
    rcases h0_mem with ⟨h₀, -, hh₀⟩; rcases h1_mem with ⟨h₁, -, hh₁⟩; dsimp only at hh₀ hh₁
    have h1_eq : (1 : ZMod N) = (h₁ : ZMod N) - (h₀ : ZMod N) := by
      calc (1 : ZMod N) = (g + (h₁ : ZMod N)) - (g + (h₀ : ZMod N)) := by rw [hh₁, hh₀, sub_zero]
        _ = (h₁ : ZMod N) - (h₀ : ZMod N) := by abel
    have h1H : (1 : ZMod N) ∈ H := h1_eq ▸ H.sub_mem h₁.2 h₀.2
    have h2_mem : (2 : ZMod N) ∈ A := by
      rcases hg_mem with rfl | rfl
      · rw [hcos]
        exact ⟨⟨2, by simpa only [one_add_one_eq_two] using H.add_mem h1H h1H⟩, trivial, by simp⟩
      · rw [hcos]; exact ⟨⟨1, h1H⟩, trivial, one_add_one_eq_two⟩
    have hval2 : ((2 : ℕ) : ZMod N).val = 2 := ZMod.val_natCast_of_lt (by omega)
    rcases h2_mem with h20 | h21
    · have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod N) = 0 from by simpa using h20)
      rw [hval2, ZMod.val_zero] at hv; omega
    · have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod N) = 1 from by simpa using h21)
      rw [hval2, ZMod.val_one] at hv; omega
  have hbal_ne : balancedIndicator A ≠ 0 := by
    intro h0; have hval := congrFun h0 (0 : ZMod N)
    rw [balancedIndicator_apply, setIndicator_of_mem (by simp [A] : (0 : ZMod N) ∈ A),
      hdens, Pi.zero_apply] at hval
    have hlt := hdens_lt1; rw [hdens] at hlt; linarith
  have hnorm_pos : 0 < realGowersNorm (d + 1) (balancedIndicator A) := by
    have hne0 : realGowersNorm (d + 1) (balancedIndicator A) ≠ 0 :=
      mt (realGowersNorm_eq_zero_iff (by omega)).mp hbal_ne
    exact lt_of_le_of_ne (realGowersNorm_nonneg (by omega) _) hne0.symm
  have hdiag_le : realGowersDiag (d + 1) (balancedIndicator A) ≤ 4 / (N : ℝ) := by
    rw [realGowersDiag_def]; let ω₀ : Fin (d + 1) → Bool := fun _ ↦ false
    have hprod_le (x : ZMod N) (h : Fin (d + 1) → ZMod N) :
        (∏ ω : Fin (d + 1) → Bool, balancedIndicator A (x + cubeShift ω h)) ≤
          |balancedIndicator A x| := by
      refine (le_abs_self _).trans ?_
      rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀),
        show |balancedIndicator A (x + cubeShift ω₀ h)| = |balancedIndicator A x| by simp [ω₀]]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_balancedIndicator_le_one A _)
    have hexp_le :
        (𝔼 x : ZMod N, 𝔼 h : Fin (d + 1) → ZMod N,
            ∏ ω : Fin (d + 1) → Bool, balancedIndicator A (x + cubeShift ω h)) ≤
          𝔼 x : ZMod N, |balancedIndicator A x| :=
      Finset.expect_le_expect fun x _ ↦
        (Finset.expect_le_expect fun h _ ↦ hprod_le x h).trans_eq (Fintype.expect_const _)
    refine hexp_le.trans ?_
    calc (𝔼 x : ZMod N, |balancedIndicator A x|)
        ≤ 𝔼 x : ZMod N, (setIndicator A x + setDensity A) :=
          Finset.expect_le_expect fun x _ ↦ by
            rw [balancedIndicator_apply]
            exact (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (setIndicator_nonneg A x), abs_of_nonneg (setDensity_nonneg A)])
      _ = 2 * setDensity A := by
          rw [Finset.expect_add_distrib, ← setDensity_eq_expect_setIndicator,
            Fintype.expect_const]; ring
      _ = 4 / (N : ℝ) := by rw [hdens]; ring
  have hnorm_le_η : realGowersNorm (d + 1) (balancedIndicator A) ≤ η := by
    have h4N : 4 / (N : ℝ) ≤ η ^ (2 ^ (d + 1)) := by
      have hc₁ : 4 / η ^ (2 ^ (d + 1)) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [N]; omega : c₁ ≤ N))
      rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ (pow_pos hη_pos _)] at hc₁; linarith
    have hpow : realGowersNorm (d + 1) (balancedIndicator A) ^ (2 ^ (d + 1)) ≤
        η ^ (2 ^ (d + 1)) := by
      rw [realGowersNorm_pow_two_pow (Nat.le_add_left 1 d)]; exact hdiag_le.trans h4N
    exact le_of_pow_le_pow_left₀ (pow_ne_zero (d + 1) two_ne_zero) hη_pos.le hpow
  have hUnif_η : IsUniformSet d η A := isUniformSet_iff.mpr hnorm_le_η
  have hdisc_η : (cayleyHypergraph k A).discrepancy d ≤ η :=
    (Hypergraph.SymUniform.isQuasirandomOfOrder_iff d η _).mp
      (isQuasirandomOfOrder_cayleyHypergraph_of_isUniformSet hd hUnif_η hk)
  have hmul_pow_le (m : ℕ) (hm : m ≤ k.choose d + d + 1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ η) :
      ((2 ^ m : ℕ) : ℝ) * x ≤ ε := by
    have hpow_le : ((2 ^ m : ℕ) : ℝ) ≤ p₂ := by
      dsimp only [p₂]; push_cast; exact pow_le_pow_right₀ (by norm_num) hm
    calc ((2 ^ m : ℕ) : ℝ) * x ≤ p₂ * η := mul_le_mul hpow_le hx hx0 (by positivity)
      _ ≤ p₂ * (ε / p₂) := mul_le_mul_of_nonneg_left hη_le_div hp₂_pos.le
      _ = ε := mul_div_cancel₀ ε hp₂_pos.ne'
  refine ⟨N, ‹NeZero N›, hN5, hNodd, hN_ge_K, hdens_pos, hdens_lt1, hnot_coset, hnorm_pos,
    fun i ↦ ?_⟩
  fin_cases i <;> dsimp only [cayleyEquivProp]
  · exact isUniformSet_iff.mpr (hnorm_le_η.trans hη_le_ε)
  · rw [completeSystemProb_eq_homDensity_towsnerGraph (by omega : d < k) A]
    have hlin := Hypergraph.SymUniform.abs_homDensity_sub_pow_le_card_edges_mul_discrepancy
      (by omega : d < k) (UniformHypergraph.towsnerGraph k d)
      (UniformHypergraph.towsnerGraph_isLinearOfOrder k d) (cayleyHypergraph k A)
    rw [edgeDensity_cayleyHypergraph (by omega : 1 ≤ k) A,
      UniformHypergraph.card_edges_towsnerGraph (by omega : d < k)] at hlin
    have hle1 := (le_abs_self _).trans hlin
    have hmul := hmul_pow_le (k.choose d) (by omega)
      (Hypergraph.SymUniform.discrepancy_nonneg _ _) hdisc_η
    linarith
  · exact hdisc_η.trans hη_le_ε
  · intro U _ F hF
    have hlin := Hypergraph.SymUniform.abs_homDensity_sub_pow_le_card_edges_mul_discrepancy
      (by omega : d < k) F hF (cayleyHypergraph k A)
    rw [edgeDensity_cayleyHypergraph (by omega : 1 ≤ k) A] at hlin
    exact hlin.trans (mul_le_mul_of_nonneg_left (hdisc_η.trans hη_le_ε) (Nat.cast_nonneg _))
  · intro U _ F hF
    exact (abs_homDensity_cayleyHypergraph_sub_pow_le_of_isSimpleOfOrder hd F hF A).trans
      (mul_le_mul_of_nonneg_left (hnorm_le_η.trans hη_le_ε) (Nat.cast_nonneg _))
  · have hoct := (le_abs_self _).trans
      (abs_homDensity_cayleyHypergraph_sub_pow_le_of_isSimpleOfOrder hd
        (UniformHypergraph.squashedOctahedron k (d + 1) hk)
        (UniformHypergraph.squashedOctahedron_isSimpleOfOrder hk) A)
    rw [UniformHypergraph.card_edges_squashedOctahedron k (d + 1) hk] at hoct
    have hmul := hmul_pow_le (d + 1) (by omega)
      (realGowersNorm_nonneg (Nat.le_add_left 1 d) _) hnorm_le_η
    linarith
  · rw [deviation_cayleyHypergraph (Nat.le_add_left 1 d) hk A]
    have hpow1 : η ^ (2 ^ (d + 1)) ≤ η := by
      simpa using pow_le_pow_of_le_one hη_pos.le hη_le1 (Nat.one_le_pow _ 2 zero_lt_two)
    exact (pow_le_pow_left₀ (realGowersNorm_nonneg (Nat.le_add_left 1 d) _) hnorm_le_η _).trans
      (hpow1.trans hη_le_ε)
end NonVacuityWitness
end Papers.arxiv_2305_03012
