module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v2), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Papers.arxiv_2310_13449.HypergraphKoszul

/-!
# Exterior-Power Rank Bounds and Section 3 Examples 3.9–3.10

Formalization of general exterior-power vanishing/nontriviality bounds and Section 3 Examples 3.9
and 3.10 (`lines 894–1001`) of Shiquan Ren, *Differential Calculus on Hypergraphs and Mayer-Vietoris
Sequences for the Constrained Persistent Homology* (`arXiv:2310.13449v2`), including compiling
counterexamples and sharp evaluations under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CategoryTheory CliffordAlgebra
open scoped BigOperators Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Exterior-Power Vanishing and Nontriviality Bounds -/

section ExteriorBounds

/-- For a finite linearly ordered index type `α`, `⋀[R]^k (α →₀ R)` vanishes whenever
`Fintype.card α < k`. -/
theorem subsingleton_exteriorPower_of_card_lt {α R : Type*} [LinearOrder α] [Fintype α]
    [CommRing R] {k : ℕ} (hk : Fintype.card α < k) : Subsingleton (⋀[R]^k (α →₀ R)) := by
  classical
  let b : Module.Basis α R (α →₀ R) := Finsupp.basisSingleOne
  have : IsEmpty (Set.powersetCard α k) :=
    not_nonempty_iff.mp (mt Set.powersetCard.nonempty_iff.mp (by omega))
  exact (b.exteriorPower k).repr.toEquiv.subsingleton

/-- Over a nontrivial commutative ring `R`, `⋀[R]^k (α →₀ R)` is nontrivial whenever `α` contains a
`Finset` of cardinality `k`. -/
theorem nontrivial_exteriorPower_of_exists_finset_card {α R : Type*} [LinearOrder α] [CommRing R]
    [Nontrivial R] {k : ℕ} (h : ∃ s : Finset α, s.card = k) : Nontrivial (⋀[R]^k (α →₀ R)) := by
  classical
  obtain ⟨s, hs⟩ := h
  let b : Module.Basis α R (α →₀ R) := Finsupp.basisSingleOne
  let s₀ : Set.powersetCard α k := ⟨s, Set.powersetCard.mem_iff.mpr hs⟩
  exact ⟨0, b.exteriorPower k s₀, ((b.exteriorPower k).ne_zero s₀).symm⟩

/-- Over a nontrivial commutative ring `R` on a finite linearly ordered `α`, `⋀[R]^k (α →₀ R)` is
nontrivial whenever `k ≤ Fintype.card α`. -/
theorem nontrivial_exteriorPower_of_le_card {α R : Type*} [LinearOrder α] [Fintype α] [CommRing R]
    [Nontrivial R] {k : ℕ} (hk : k ≤ Fintype.card α) : Nontrivial (⋀[R]^k (α →₀ R)) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (by simpa)
  exact nontrivial_exteriorPower_of_exists_finset_card ⟨s, hs⟩

end ExteriorBounds

/-! ### 2. Example 3.9(1)–(2): Infinite Hypergraphs on `ℤ` (`lines 894–925`) -/

section Example39

/-- Family of consecutive-$1,2,3$ subsets `{{n}} ∪ {{n, n+1}} ∪ {{n, n+1, n+2}}` of `ℤ` from
Example 3.9(1) (`lines 898–900`). -/
def intConsecutive123Set : Set (Finset ℤ) :=
  {σ : Finset ℤ | (∃ n : ℤ, σ = {n}) ∨ (∃ n : ℤ, σ = {n, n + 1}) ∨
    (∃ n : ℤ, σ = {n, n + 1, n + 2})}

/-- Hypergraph $\mathcal{K}$ on `ℤ` from Example 3.9(1) (`lines 898–900`). -/
def intConsecutive123Hypergraph : Hypergraph ℤ :=
  ofFinsets intConsecutive123Set

private lemma mem_finEdges_intConsecutive123_three (n : ℤ) :
    ({n, n + 1, n + 2} : Finset ℤ) ∈ finEdges intConsecutive123Hypergraph := by
  rw [intConsecutive123Hypergraph, finEdges_ofFinsets]
  exact ⟨Or.inr (Or.inr ⟨n, rfl⟩), ⟨n, by simp⟩⟩

private lemma notMem_finEdges_intConsecutive123_gap (m : ℤ) :
    ({m - 1, m + 1} : Finset ℤ) ∉ finEdges intConsecutive123Hypergraph := by
  rw [intConsecutive123Hypergraph, finEdges_ofFinsets]
  rintro ⟨hset, -⟩
  rcases hset with ⟨n, heq⟩ | ⟨n, heq⟩ | ⟨n, heq⟩
  · have h1 : m - 1 ∈ ({n} : Finset ℤ) := heq ▸ by simp
    have h2 : m + 1 ∈ ({n} : Finset ℤ) := heq ▸ by simp
    simp only [Finset.mem_singleton] at h1 h2; omega
  · have h1 : m - 1 ∈ ({n, n + 1} : Finset ℤ) := heq ▸ by simp
    have h2 : m + 1 ∈ ({n, n + 1} : Finset ℤ) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  · have h0 : n ∈ ({m - 1, m + 1} : Finset ℤ) := heq.symm ▸ by simp
    have h1 : n + 1 ∈ ({m - 1, m + 1} : Finset ℤ) := heq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1; omega

/-- Counterexample in Example 3.9(1) (`lines 898–908`): `intConsecutive123Hypergraph` is NOT a
simplicial hypergraph (`{0, 1, 2}` is an edge while `{0, 2}` is not), and over any nontrivial
commutative ring `R` its lower-admissible vertex set $V_\mathcal{K}$ is empty (`{m - 1, m, m + 1}`
is an edge whose `m`-erasure `{m - 1, m + 1}` is not). -/
theorem ex39_1_not_simplicial_and_admissible_empty (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSimplicialHypergraph intConsecutive123Hypergraph ∧
      lowerAdmissibleVertices intConsecutive123Hypergraph R = ∅ := by
  refine ⟨fun hsimp ↦ notMem_finEdges_intConsecutive123_gap 1 ?_, ?_⟩
  · have h3 : ({0, 1, 2} : Finset ℤ) ∈ finEdges intConsecutive123Hypergraph := by
      simpa using mem_finEdges_intConsecutive123_three 0
    have hsub : ({(1 : ℤ) - 1, 1 + 1} : Finset ℤ) ⊆ {0, 1, 2} := by decide
    exact hsimp.2 h3 ⟨0, by decide⟩ hsub
  · ext m; simp only [Set.mem_empty_iff_false, iff_false]
    rw [mem_lowerAdmissibleVertices_iff]; intro hm
    have h3 : ({m - 1, m, m + 1} : Finset ℤ) ∈ finEdges intConsecutive123Hypergraph := by
      have heq : ({m - 1, m, m + 1} : Finset ℤ) = {m - 1, m - 1 + 1, m - 1 + 2} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact heq ▸ mem_finEdges_intConsecutive123_three (m - 1)
    have her : ({m - 1, m, m + 1} : Finset ℤ).erase m = {m - 1, m + 1} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
    have hbad := hm _ h3 (by simp) (by rw [her]; exact ⟨m - 1, by simp⟩)
    rw [her] at hbad; exact notMem_finEdges_intConsecutive123_gap m hbad

/-- On the simplicial closure `upperSimplicial intConsecutive123Hypergraph`, every vertex of `ℤ` is
lower-admissible, and over any nontrivial commutative ring `R` its lower Koszul complex is
nontrivial in EVERY degree `k : ℕ` (not truncated above degree `3`). -/
theorem ex39_1_upperSimplicial_admissible_and_nontrivial_all_degrees (R : Type*) [CommRing R]
    [Nontrivial R] :
    lowerAdmissibleVertices
        (simplicialToHypergraph (upperSimplicial intConsecutive123Hypergraph)) R = Set.univ ∧
      ∀ k : ℕ, Nontrivial (⋀[R]^k (lowerAdmissibleVertices
        (simplicialToHypergraph (upperSimplicial intConsecutive123Hypergraph)) R →₀ R)) := by
  have huniv := lowerAdmissibleVertices_simplicialToHypergraph
    (upperSimplicial intConsecutive123Hypergraph) (R := R)
  refine ⟨huniv, fun k ↦ nontrivial_exteriorPower_of_exists_finset_card ?_⟩
  let emb : ℕ ↪ lowerAdmissibleVertices
      (simplicialToHypergraph (upperSimplicial intConsecutive123Hypergraph)) R :=
    ⟨fun i ↦ ⟨(i : ℤ), huniv.symm ▸ Set.mem_univ _⟩, fun i j h ↦
      Int.ofNat.inj (congrArg Subtype.val h)⟩
  exact ⟨(Finset.range k).map emb, by simp⟩

/-- Upward-closed independence hypergraph $\mathcal{L} = \{\tau \subseteq \mathbb{Z} \mid \tau
\text{ finite}, \sigma \subseteq \tau\}$ generated by a nonempty finite subset `σ : Finset ℤ` in
Example 3.9(2) (`lines 910–914`). -/
def intSupersetIndependence (σ : Finset ℤ) : IndependenceHypergraph ℤ :=
  upperIndependence (ofFinsets {σ})

@[simp] theorem mem_intSupersetIndependence_iff {σ τ : Finset ℤ} (hσ : σ.Nonempty) :
    τ ∈ intSupersetIndependence σ ↔ σ ⊆ τ := by
  rw [intSupersetIndependence, mem_upperIndependence_iff]
  refine ⟨fun ⟨ρ, hρ, hρτ⟩ ↦ ?_, fun hστ ↦ ⟨σ, ?_, hστ⟩⟩
  · rw [finEdges_ofFinsets] at hρ; exact (Set.mem_singleton_iff.mp hρ.1) ▸ hρτ
  · rw [finEdges_ofFinsets]; exact ⟨Set.mem_singleton σ, hσ⟩

/-- Counterexample and sharp evaluation in Example 3.9(2) (`lines 910–924`): for any nonempty
`σ : Finset ℤ`, every vertex `v : ℤ` (including `v ∈ σ`, where $dv$ vanishes on $R_*(\mathcal{L})$)
is upper-admissible, so $V^\mathcal{L} = \mathbb{Z} \neq \mathbb{Z} \setminus \sigma$, and over any
nontrivial commutative ring `R` every Koszul degree `k : ℕ` is nontrivial. -/
theorem ex39_2_upperAdmissible_eq_univ {σ : Finset ℤ} (hσ : σ.Nonempty) (R : Type*) [CommRing R] :
    upperAdmissibleVertices (intSupersetIndependence σ).toHypergraph R = Set.univ ∧
      (Set.univ : Set ℤ) ≠ (σ : Set ℤ)ᶜ ∧
      (Nontrivial R → ∀ k : ℕ, Nontrivial
        (⋀[R]^k (upperAdmissibleVertices (intSupersetIndependence σ).toHypergraph R →₀ R))) := by
  have huniv := upperAdmissibleVertices_toHypergraph (intSupersetIndependence σ) (R := R)
  refine ⟨huniv, fun heq ↦ ?_, fun hnt k ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hσ
    have hmem : v ∈ (σ : Set ℤ)ᶜ := heq ▸ Set.mem_univ v
    exact hmem hv
  · let emb : ℕ ↪ upperAdmissibleVertices (intSupersetIndependence σ).toHypergraph R :=
      ⟨fun i ↦ ⟨(i : ℤ), huniv.symm ▸ Set.mem_univ _⟩, fun i j h ↦
        Int.ofNat.inj (congrArg Subtype.val h)⟩
    exact @nontrivial_exteriorPower_of_exists_finset_card _ R _ _ hnt k
      ⟨(Finset.range k).map emb, by simp⟩

end Example39

/-! ### 3. Example 3.10(1)–(2): Permutations on `Fin 3` (`lines 927–1001`) -/

section Example310
universe u
attribute [local instance] Classical.propDecidable

/-- Simplicial complex $\mathcal{K} = \{\{v_0\}, \{v_1\}, \{v_0, v_1\}\}$ on `Fin 3` from Example
3.10(1) (`line 933`). -/
def ex310SimplicialK : PreAbstractSimplicialComplex (Fin 3) :=
  ⟨{σ : Finset (Fin 3) | σ.Nonempty ∧ σ ⊆ ({0, 1} : Finset (Fin 3))},
    fun {_} ⟨hne, hsub⟩ ↦ ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, hτσ.trans hsub⟩⟩⟩

/-- Simplicial complex $\mathcal{K}' = \{\{v_0\}, \{v_1\}, \{v_2\}, \{v_0, v_1\}, \{v_1, v_2\},
\{v_0, v_2\}\}$ on `Fin 3` from Example 3.10(1) (`line 934`). -/
def ex310SimplicialK' : PreAbstractSimplicialComplex (Fin 3) :=
  ⟨{σ : Finset (Fin 3) | σ.Nonempty ∧ σ.card ≤ 2},
    fun {_} ⟨hne, hle⟩ ↦ ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, (Finset.card_le_card hτσ).trans hle⟩⟩⟩

/-- Explicit face enumeration for `ex310SimplicialK`. -/
theorem faces_ex310SimplicialK :
    ex310SimplicialK.faces = ({{0}, {1}, {0, 1}} : Set (Finset (Fin 3))) := by
  ext σ
  simp only [ex310SimplicialK, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert σ; decide

/-- Explicit face enumeration for `ex310SimplicialK'`. -/
theorem faces_ex310SimplicialK' :
    ex310SimplicialK'.faces = ({{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}} : Set (Finset (Fin 3))) := by
  ext σ
  simp only [ex310SimplicialK', Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert σ; decide

/-- Every permutation `s : Equiv.Perm (Fin 3)` induces a simplicial map
`ex310SimplicialK → ex310SimplicialK'` (`line 935`). -/
def ex310SimplicialMapOfPerm (s : Equiv.Perm (Fin 3)) :
    ex310SimplicialK.SimplicialMap ex310SimplicialK' :=
  ⟨s, fun σ ⟨hne, hsub⟩ ↦ ⟨Finset.image_nonempty.mpr hne,
    (Finset.card_image_le).trans ((Finset.card_le_card hsub).trans (by decide))⟩⟩

@[simp] theorem coe_ex310SimplicialMapOfPerm (s : Equiv.Perm (Fin 3)) :
    ⇑(ex310SimplicialMapOfPerm s) = ⇑s := by rfl

/-- Counterexample and sharp evaluation in Example 3.10(1) (`lines 931–960`): every `s ∈ S_3`
induces a simplicial map `ex310SimplicialK → ex310SimplicialK'`, and the isolated vertex `2 : Fin 3`
IS lower-admissible on `ex310SimplicialK` ($V_\mathcal{K} = \mathrm{Set.univ}$), so degree `3` of
$K_*(\mathcal{K}, w; R)$ is nontrivial over any nontrivial commutative ring `R` (not `0` as written
on lines 941–945). -/
theorem ex310_1_lowerAdmissible_eq_univ (R : Type*) [CommRing R] :
    (∀ s : Equiv.Perm (Fin 3),
        ∃ ψ : ex310SimplicialK.SimplicialMap ex310SimplicialK', ⇑ψ = ⇑s) ∧
      lowerAdmissibleVertices (simplicialToHypergraph ex310SimplicialK) R = Set.univ ∧
      (2 : Fin 3) ∈ lowerAdmissibleVertices (simplicialToHypergraph ex310SimplicialK) R ∧
      (Nontrivial R → Nontrivial
        (⋀[R]^3 (lowerAdmissibleVertices (simplicialToHypergraph ex310SimplicialK) R →₀ R))) := by
  have huniv := lowerAdmissibleVertices_simplicialToHypergraph ex310SimplicialK (R := R)
  refine ⟨fun s ↦ ⟨ex310SimplicialMapOfPerm s, rfl⟩, huniv, huniv ▸ Set.mem_univ 2, fun hnt ↦ ?_⟩
  have hcard : Fintype.card (lowerAdmissibleVertices
      (simplicialToHypergraph ex310SimplicialK) R) = 3 :=
    Fintype.card_congr (simplicialLowerAdmissibleEquiv ex310SimplicialK R) |>.trans (by simp)
  exact @nontrivial_exteriorPower_of_le_card _ R _ _ _ hnt 3 (by omega)

/-- Action of the repaired semilinear chain map from Proposition 3.5 on wedge generators in Example
3.10(1) (`lines 951–958`). -/
theorem ex310_1_semilinearChainMap_apply_ιMulti {R S : Type u} [CommRing R] [CommRing S]
    (s : Equiv.Perm (Fin 3)) (f : R →+* S) {w : Fin 3 → R} {w' : Fin 3 → S}
    (hw : ∀ v : Fin 3, f (w v) = w' (s v)) {k : ℕ} (r : R)
    (v : Fin k → lowerAdmissibleVertices (simplicialToHypergraph ex310SimplicialK) R) :
    ((simplicialLowerKoszulSemilinearChainMap (ex310SimplicialMapOfPerm s)
        ((coe_ex310SimplicialMapOfPerm s).symm ▸ s.bijective) f
        (w := w) (w' := w') (fun u ↦ by simpa using hw u)).f k).hom
        (r • exteriorPower.ιMulti R k (fun i ↦ Finsupp.single (v i) (1 : R))) =
      f r • exteriorPower.ιMulti S k (fun i ↦ Finsupp.single
        (simplicialLowerAdmissibleCongr ex310SimplicialK ex310SimplicialK' R S s (v i))
          (1 : S)) := by
  have heq : Equiv.ofBijective (ex310SimplicialMapOfPerm s)
      ((coe_ex310SimplicialMapOfPerm s).symm ▸ s.bijective) = s :=
    Equiv.ext fun x ↦ congrFun (coe_ex310SimplicialMapOfPerm s) x
  rw [simplicialLowerKoszulSemilinearChainMap_f]
  change extSemilinearMap
      (simplicialLowerAdmissibleCongr ex310SimplicialK ex310SimplicialK' R S
        (Equiv.ofBijective (ex310SimplicialMapOfPerm s) _)) f k _ = _
  rw [heq, map_smulₛₗ, extSemilinearMap_ιMulti_single]

/-- Independence hypergraph $\mathcal{L} = \{\{v_0, v_1, v_2\}, \{v_0, v_1\}\}$ on `Fin 3` from
Example 3.10(2) (`line 963`). -/
def ex310IndependenceL : IndependenceHypergraph (Fin 3) :=
  ⟨{σ : Finset (Fin 3) | ({0, 1} : Finset (Fin 3)) ⊆ σ},
    fun _ hsub ↦ ⟨0, hsub (by decide)⟩, fun _ _ hsub hστ ↦ hsub.trans hστ⟩

/-- Explicit face enumeration for `ex310IndependenceL`. -/
theorem faces_ex310IndependenceL :
    ex310IndependenceL.faces = ({{0, 1, 2}, {0, 1}} : Set (Finset (Fin 3))) := by
  ext σ
  simp only [ex310IndependenceL, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert σ; decide

/-- Verbatim hypergraph $\mathcal{L}' = \{\{v_0, v_1, v_2\}, \{v_0, v_1\}, \{v_0\}, \{v_1\},
\{v_1, v_2\}\}$ on `Fin 3` from Example 3.10(2) (`line 965`). -/
def ex310HypergraphL' : Hypergraph (Fin 3) :=
  ofFinsets ({{0, 1, 2}, {0, 1}, {0}, {1}, {1, 2}} : Set (Finset (Fin 3)))

/-- Counterexample in Example 3.10(2) (`line 965`): the verbatim 5-edge hypergraph
`ex310HypergraphL'` is NOT an independence hypergraph (`{0} ∈ finEdges` while `{0, 2} ∉ finEdges`),
and over any nontrivial commutative ring `R` its upper-admissible vertex set is `{0, 1}` (`2` is
not upper-admissible). -/
theorem ex310_2_not_isIndependenceHypergraph_and_upperAdmissible (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ IsIndependenceHypergraph ex310HypergraphL' ∧
      upperAdmissibleVertices ex310HypergraphL' R = ({0, 1} : Set (Fin 3)) := by
  refine ⟨fun hind ↦ ?_, ?_⟩
  · have h0 : ({0} : Finset (Fin 3)) ∈ finEdges ex310HypergraphL' := by
      rw [ex310HypergraphL', finEdges_ofFinsets]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    have h02 := hind.2 h0 (show ({0} : Finset (Fin 3)) ⊆ {0, 2} by decide)
    rw [ex310HypergraphL', finEdges_ofFinsets] at h02
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h02
    exact absurd h02 (by decide)
  · ext v
    rw [mem_upperAdmissibleVertices_iff]
    simp only [ex310HypergraphL', finEdges_ofFinsets, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert v; decide

/-- Characterization of permutations `s : Equiv.Perm (Fin 3)` inducing hypergraph morphisms
`ex310IndependenceL.toHypergraph → ex310HypergraphL'` (`lines 967–985`): `s` is a morphism iff
`s 2 ≠ 1` (giving the exact 4 permutations listed in `main.tex`). -/
theorem exists_hypergraphHom_ex310L_iff (s : Equiv.Perm (Fin 3)) :
    (∃ φ : HypergraphHom ex310IndependenceL.toHypergraph ex310HypergraphL', ⇑φ = ⇑s) ↔
      s 2 ≠ 1 := by
  have himg : (∀ σ ∈ ex310IndependenceL, σ.image s ∈ finEdges ex310HypergraphL') ↔ s 2 ≠ 1 := by
    simp only [← IndependenceHypergraph.mem_faces, ex310IndependenceL, Set.mem_ofPred_eq,
      ex310HypergraphL', finEdges_ofFinsets, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert s; decide
  rw [← himg]
  refine ⟨fun ⟨φ, hφ⟩ σ hσ ↦ ?_, fun h ↦ ?_⟩
  · have hm := φ.map_finEdges (by rwa [IndependenceHypergraph.finEdges_toHypergraph])
    rwa [hφ] at hm
  · refine ⟨HypergraphHom.ofMapFinEdgesCoe ex310IndependenceL.isFinsetHypergraph_toHypergraph s
      fun σ hσ ↦ ?_, rfl⟩
    rw [IndependenceHypergraph.finEdges_toHypergraph] at hσ
    exact ⟨σ.image s, h σ hσ, Finset.coe_image⟩

/-- Repaired upward-closed independence hypergraph $\bar\delta\mathcal{L}' = \{\{v_0, v_1, v_2\},
\{v_0, v_1\}, \{v_1\}, \{v_1, v_2\}\} = \{\sigma \mid v_1 \in \sigma\}$ in Example 3.10(2). -/
def ex310IndependenceL' : IndependenceHypergraph (Fin 3) :=
  lowerIndependence ex310HypergraphL'

/-- Explicit face enumeration for `ex310IndependenceL'` (`σ ∈ ex310IndependenceL' ↔ 1 ∈ σ`). -/
theorem faces_ex310IndependenceL' :
    ex310IndependenceL'.faces = ({{0, 1, 2}, {0, 1}, {1}, {1, 2}} : Set (Finset (Fin 3))) ∧
      ∀ σ : Finset (Fin 3), σ ∈ ex310IndependenceL' ↔ (1 : Fin 3) ∈ σ := by
  have hmem : ∀ σ : Finset (Fin 3), σ ∈ ex310IndependenceL' ↔ (1 : Fin 3) ∈ σ := fun σ ↦ by
    rw [ex310IndependenceL', mem_lowerIndependence_iff]
    simp only [ex310HypergraphL', finEdges_ofFinsets, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert σ; decide
  refine ⟨?_, hmem⟩
  ext σ; rw [IndependenceHypergraph.mem_faces, hmem]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert σ; decide

/-- Every permutation `s : Equiv.Perm (Fin 3)` with `s 2 ≠ 1` induces a morphism of independence
hypergraphs `ex310IndependenceL → ex310IndependenceL'`. -/
def ex310IndependenceHomOfPerm (s : Equiv.Perm (Fin 3)) (hs : s 2 ≠ 1) :
    ex310IndependenceL.Hom ex310IndependenceL' :=
  IndependenceHypergraph.Hom.ofMapFace s fun σ hσ ↦ by
    rw [faces_ex310IndependenceL'.2, Finset.mem_image]
    have hpre : s.symm 1 ≠ 2 := fun h ↦ hs (by simpa using congrArg s h.symm)
    have h01 : s.symm 1 ∈ ({0, 1} : Finset (Fin 3)) := by
      revert hpre; generalize s.symm 1 = x; fin_cases x <;> decide
    exact ⟨s.symm 1, hσ h01, s.apply_symm_apply 1⟩

@[simp] theorem coe_ex310IndependenceHomOfPerm (s : Equiv.Perm (Fin 3)) (hs : s 2 ≠ 1) :
    ⇑(ex310IndependenceHomOfPerm s hs) = ⇑s := by rfl

/-- Repaired characterization of independence morphisms `ex310IndependenceL → ex310IndependenceL'`
(`lines 967–985`): `s ∈ S_3` induces a morphism iff `s 2 ≠ 1` (exactly `4` permutations in `S_3`),
and `upperAdmissibleVertices ex310IndependenceL'.toHypergraph R = Set.univ`. -/
theorem ex310_2_repaired_independenceHom_iff (R : Type*) [CommRing R] :
    upperAdmissibleVertices ex310IndependenceL'.toHypergraph R = Set.univ ∧
      (∀ s : Equiv.Perm (Fin 3),
        (∃ φ : ex310IndependenceL.Hom ex310IndependenceL', ⇑φ = ⇑s) ↔ s 2 ≠ 1) ∧
      (Finset.univ.filter fun s : Equiv.Perm (Fin 3) ↦ s 2 ≠ 1).card = 4 := by
  refine ⟨upperAdmissibleVertices_toHypergraph ex310IndependenceL', fun s ↦ ?_, by decide⟩
  refine ⟨fun ⟨φ, hφ⟩ h2 ↦ ?_, fun hs ↦ ⟨ex310IndependenceHomOfPerm s hs, rfl⟩⟩
  have hmem : ({0, 1} : Finset (Fin 3)) ∈ ex310IndependenceL := Finset.Subset.rfl
  have himg := φ.map_face hmem
  rw [hφ, faces_ex310IndependenceL'.2, Finset.mem_image] at himg
  rcases himg with ⟨v, hv, hsv⟩
  have hv2 : v = 2 := s.injective (hsv.trans h2.symm)
  subst hv2; exact absurd hv (by decide)

/-- Action of the repaired semilinear chain map from Proposition 3.6 on wedge generators in Example
3.10(2) (`lines 990–999`). -/
theorem ex310_2_semilinearChainMap_apply_ιMulti {R S : Type u} [CommRing R] [CommRing S]
    (s : Equiv.Perm (Fin 3)) (hs : s 2 ≠ 1) (f : R →+* S) {w : Fin 3 → R} {w' : Fin 3 → S}
    (hw : ∀ v : Fin 3, f (w v) = w' (s v)) {k : ℕ} (r : R)
    (v : Fin k → upperAdmissibleVertices ex310IndependenceL.toHypergraph R) :
    ((independenceUpperKoszulSemilinearChainMap (ex310IndependenceHomOfPerm s hs)
        ((coe_ex310IndependenceHomOfPerm s hs).symm ▸ s.bijective) f
        (w := w) (w' := w') (fun u ↦ by simpa using hw u)).f k).hom
        (r • exteriorPower.ιMulti R k (fun i ↦ Finsupp.single (v i) (1 : R))) =
      f r • exteriorPower.ιMulti S k (fun i ↦ Finsupp.single
        (independenceUpperAdmissibleCongr ex310IndependenceL ex310IndependenceL' R S s (v i))
          (1 : S)) := by
  have heq : Equiv.ofBijective (ex310IndependenceHomOfPerm s hs)
      ((coe_ex310IndependenceHomOfPerm s hs).symm ▸ s.bijective) = s :=
    Equiv.ext fun x ↦ congrFun (coe_ex310IndependenceHomOfPerm s hs) x
  rw [independenceUpperKoszulSemilinearChainMap_f]
  change extSemilinearMap
      (independenceUpperAdmissibleCongr ex310IndependenceL ex310IndependenceL' R S
        (Equiv.ofBijective (ex310IndependenceHomOfPerm s hs) _)) f k _ = _
  rw [heq, map_smulₛₗ, extSemilinearMap_ιMulti_single]

end Example310

end
end Papers.arxiv_2310_13449
end
