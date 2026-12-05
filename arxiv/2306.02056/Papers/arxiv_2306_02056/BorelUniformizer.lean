module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Naryshkin, Andrea Vaccaro,
   "Hyperfiniteness and Borel asymptotic dimension of boundary actions of hyperbolic groups",
   arXiv:2306.02056, https://arxiv.org/abs/2306.02056, DOI:
   https://doi.org/10.1007/s00208-024-03075-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Sets.VietorisTopology
public import Papers.arxiv_2306_02056.LexMinRay

/-!
# Borel Measurability and Injectivity of the Lexicographic Boundary Uniformizer

This module formalizes Proposition 3.3 (`\label{prop:Borel}`) from Section 3 of Petr Naryshkin
and Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of boundary actions of
hyperbolic groups* (`arXiv:2306.02056`), under standard Lean axioms inside
`namespace Papers.«arxiv-2306.02056»`:

1. **Vietoris compactness map $\Theta$ (`cgrCompactsMap`)**: Borel measurability of
   $\Theta(\eta) = \mathrm{CGR}(e, \eta) \in K(G^\mathbb{N})$ (`measurable_cgrCompactsMap`), via
   compactness of the incidence set `cgrIncidenceSet`.
2. **Vietoris lexicographic minimum map $\Psi$ (`lexMinTypeOfCompacts`)**: exact cylinder
   preimage formula (`preimage_typeCylinder_lexMinTypeOfCompacts`), openness in the Vietoris
   topology (`isOpen_preimage_typeCylinder_lexMinTypeOfCompacts`), and Borel measurability
   (`measurable_lexMinTypeOfCompacts`).
3. **Proposition 3.3**: factorization $\Phi = \Psi \circ \Theta$
   (`boundaryTypeMap_eq_lexMinTypeOfCompacts_comp`), Borel measurability
   (`measurable_boundaryTypeMap`), and injectivity (`injective_boundaryTypeMap`) of
   `boundaryTypeMap`.

## Main declarations

- `Papers.«arxiv-2306.02056».cgrCompactsMap`,
  `Papers.«arxiv-2306.02056».measurable_cgrCompactsMap`
- `Papers.«arxiv-2306.02056».validCGRCompacts`,
  `Papers.«arxiv-2306.02056».cgrValidCompactsMap`,
  `Papers.«arxiv-2306.02056».lexMinTypeOfCompacts`
- `Papers.«arxiv-2306.02056».boundaryTypeMap_eq_lexMinTypeOfCompacts_comp`,
  `Papers.«arxiv-2306.02056».preimage_typeCylinder_lexMinTypeOfCompacts`,
  `Papers.«arxiv-2306.02056».measurable_boundaryTypeMap`,
  `Papers.«arxiv-2306.02056».injective_boundaryTypeMap`,
  `Papers.«arxiv-2306.02056».measurable_and_injective_boundaryTypeMap`

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Proposition 3.3 (`\label{prop:Borel}`, lines 371–415): `cgrCompactsMap`,
  `measurable_cgrCompactsMap`, `lexMinTypeOfCompacts`,
  `preimage_typeCylinder_lexMinTypeOfCompacts`, `measurable_boundaryTypeMap`,
  `injective_boundaryTypeMap`, `measurable_and_injective_boundaryTypeMap`.

-/

public section

open Filter Function MeasureTheory Set SimpleGraph TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2306_02056

section VietorisAndBorel

/-- The Vietoris map $\Theta : \partial G \to K(G^\mathbb{N})$, $\eta \mapsto \mathrm{CGR}(e, \eta)$
(`main.tex` line 389). -/
def cgrCompactsMap {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) : TopologicalSpace.Compacts (ℕ → G) :=
  ⟨cayleyCGRSet hS hG (1 : G) η, isCompact_cayleyCGRSet_one hS hG η⟩

lemma cgrCompactsMap_def {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) :
    cgrCompactsMap hS hG η =
      ⟨cayleyCGRSet hS hG (1 : G) η, isCompact_cayleyCGRSet_one hS hG η⟩ := by rfl

@[simp]
lemma coe_cgrCompactsMap {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) :
    (cgrCompactsMap hS hG η : Set (ℕ → G)) = cayleyCGRSet hS hG (1 : G) η := by rfl

private lemma clopenCylinderBasis_pi_nat (α : Type*) [TopologicalSpace α] [DiscreteTopology α]
    [Countable α] :
    ∃ B : Set (Set (ℕ → α)),
      TopologicalSpace.IsTopologicalBasis B ∧ B.Countable ∧ ∀ U ∈ B, IsClopen U := by
  let cyl : ∀ n : ℕ, (Fin n → α) → Set (ℕ → α) :=
    fun n w ↦ {γ : ℕ → α | ∀ i : Fin n, γ i = w i}
  let B : Set (Set (ℕ → α)) := ⋃ n : ℕ, Set.range (cyl n)
  have hclopen : ∀ (n : ℕ) (w : Fin n → α), IsClopen (cyl n w) := fun n w ↦ by
    have heq : cyl n w = ⋂ i : Fin n, (fun γ : ℕ → α ↦ γ i) ⁻¹' {w i} := by ext; simp [cyl]
    rw [heq]
    exact ⟨isClosed_iInter fun i ↦ (isClosed_discrete _).preimage (continuous_apply _),
      isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply _)⟩
  have hB_clopen : ∀ U ∈ B, IsClopen U := by
    rintro U hU
    obtain ⟨n, w, rfl⟩ := Set.mem_iUnion.mp hU |>.imp fun n hn ↦ hn
    exact hclopen n w
  have hB_cnt : B.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_range (cyl n)
  refine ⟨B, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ (hB_clopen U hU).isOpen) fun γ W hγW hW ↦ ?_, hB_cnt, hB_clopen⟩
  obtain ⟨I, u, hu_open, hIu⟩ := isOpen_pi_iff.mp hW γ hγW
  let n : ℕ := I.sup id + 1
  refine ⟨cyl n (fun i ↦ γ i), Set.mem_iUnion.mpr ⟨n, (fun i ↦ γ i), rfl⟩, fun _ ↦ rfl, ?_⟩
  intro δ hδ
  refine hIu fun k hkI ↦ ?_
  have hk_lt : k < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hkI)
  have heq : δ k = γ k := hδ ⟨k, hk_lt⟩
  rw [heq]
  exact (hu_open k hkI).2

/-- Borel measurability of the Vietoris map $\Theta : \partial G \to K(G^\mathbb{N})$ (`main.tex`
lines 386–393). -/
theorem measurable_cgrCompactsMap {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    let _ : MeasurableSpace (TopologicalSpace.Compacts (ℕ → G)) :=
      borel (TopologicalSpace.Compacts (ℕ → G))
    Measurable (cgrCompactsMap hS hG) := by
  have _ : Countable G := hS.countable
  obtain ⟨B, hB_basis, hB_cnt, hB_clopen⟩ := clopenCylinderBasis_pi_nat G
  let ℬ : Set (Set (TopologicalSpace.Compacts (ℕ → G))) :=
    (fun u ↦ {K : TopologicalSpace.Compacts (ℕ → G) | ↑K ⊆ ⋃₀ u ∧ ∀ U ∈ u, (↑K ∩ U).Nonempty}) ''
      {u | u.Finite ∧ u ⊆ B}
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ := hB_basis.compacts
  have hℬ_cnt : ℬ.Countable := (Set.countable_ofPred_finite_subset hB_cnt).image _
  have hA_compact : IsCompact (cgrIncidenceSet hS hG) := isCompact_cgrIncidenceSet hS hG
  have hpre_basic : ∀ s ∈ ℬ, MeasurableSet (cgrCompactsMap hS hG ⁻¹' s) := by
    rintro _ ⟨u, ⟨hu_fin, huB⟩, rfl⟩
    have hV_open : IsOpen (⋃₀ u) := isOpen_sUnion fun U hU ↦ (hB_clopen U (huB hU)).isOpen
    have hsub_eq : {η : CayleyBoundary hS hG | (cgrCompactsMap hS hG η : Set (ℕ → G)) ⊆ ⋃₀ u} =
        (Prod.fst '' (cgrIncidenceSet hS hG ∩ (Set.univ ×ˢ (⋃₀ u)ᶜ)))ᶜ := by
      ext η
      simp only [Set.mem_ofPred_eq, coe_cgrCompactsMap, Set.mem_compl_iff, Set.mem_image,
        Set.mem_inter_iff, mem_cgrIncidenceSet_iff, Set.mem_prod, Set.mem_univ, true_and,
        Prod.exists, exists_and_right, exists_eq_right]
      exact ⟨fun h ⟨γ, hγ, hnot⟩ ↦ hnot (h hγ),
        fun h γ hγ ↦ by_contra fun hnot ↦ h ⟨γ, hγ, hnot⟩⟩
    have hsub_open :
        IsOpen {η : CayleyBoundary hS hG | (cgrCompactsMap hS hG η : Set (ℕ → G)) ⊆ ⋃₀ u} := by
      rw [hsub_eq, isOpen_compl_iff]
      exact ((hA_compact.inter_right (isClosed_univ.prod hV_open.isClosed_compl)).image
        continuous_fst).isClosed
    have hhit_closed : ∀ U ∈ u,
        IsClosed {η : CayleyBoundary hS hG |
          ((cgrCompactsMap hS hG η : Set (ℕ → G)) ∩ U).Nonempty} := by
      intro U hUu
      have hU_closed : IsClosed U := (hB_clopen U (huB hUu)).isClosed
      have hhit_eq : {η : CayleyBoundary hS hG |
          ((cgrCompactsMap hS hG η : Set (ℕ → G)) ∩ U).Nonempty} =
          Prod.fst '' (cgrIncidenceSet hS hG ∩ (Set.univ ×ˢ U)) := by
        ext η
        simp only [Set.mem_ofPred_eq, coe_cgrCompactsMap, Set.Nonempty, Set.mem_inter_iff,
          Set.mem_image, mem_cgrIncidenceSet_iff, Set.mem_prod, Set.mem_univ, true_and,
          Prod.exists, exists_and_right, exists_eq_right]
      rw [hhit_eq]
      exact ((hA_compact.inter_right (isClosed_univ.prod hU_closed)).image continuous_fst).isClosed
    have hpre_eq : cgrCompactsMap hS hG ⁻¹'
        {K : TopologicalSpace.Compacts (ℕ → G) | ↑K ⊆ ⋃₀ u ∧ ∀ U ∈ u, (↑K ∩ U).Nonempty} =
        {η | (cgrCompactsMap hS hG η : Set (ℕ → G)) ⊆ ⋃₀ u} ∩
          ⋂ U ∈ u, {η | ((cgrCompactsMap hS hG η : Set (ℕ → G)) ∩ U).Nonempty} := by
      ext η; simp
    rw [hpre_eq]
    exact hsub_open.measurableSet.inter
      (hu_fin.measurableSet_biInter fun U hUu ↦ (hhit_closed U hUu).measurableSet)
  dsimp only
  refine measurable_generateFrom fun W hW ↦ ?_
  obtain ⟨S₀, hS₀B, rfl⟩ := hℬ_basis.open_eq_sUnion hW
  rw [Set.preimage_sUnion]
  exact MeasurableSet.biUnion (hℬ_cnt.mono hS₀B) fun s hs ↦ hpre_basic s (hS₀B hs)

/-- Subspace of `TopologicalSpace.Compacts (ℕ → G)` consisting of nonempty compact subsets of
`1`-based paths in `SimpleGraph.mulCayley S`. -/
def validCGRCompacts {G : Type*} [Group G] [TopologicalSpace G] (S : Set G) :
    Set (TopologicalSpace.Compacts (ℕ → G)) :=
  {F | (F : Set (ℕ → G)).Nonempty ∧ (F : Set (ℕ → G)) ⊆ cayleyPathSpace S (1 : G)}

lemma validCGRCompacts_def {G : Type*} [Group G] [TopologicalSpace G] (S : Set G) :
    validCGRCompacts S =
      {F : TopologicalSpace.Compacts (ℕ → G) |
        (F : Set (ℕ → G)).Nonempty ∧ (F : Set (ℕ → G)) ⊆ cayleyPathSpace S (1 : G)} := by rfl

@[simp]
lemma mem_validCGRCompacts_iff {G : Type*} [Group G] [TopologicalSpace G] {S : Set G}
    {F : TopologicalSpace.Compacts (ℕ → G)} :
    F ∈ validCGRCompacts S ↔
      (F : Set (ℕ → G)).Nonempty ∧ (F : Set (ℕ → G)) ⊆ cayleyPathSpace S (1 : G) := by rfl

lemma cgrCompactsMap_mem_validCGRCompacts {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) :
    cgrCompactsMap hS hG η ∈ validCGRCompacts S :=
  ⟨nonempty_cayleyCGRSet hS hG (1 : G) η, fun _ hmem ↦
    let ⟨hγ, h0, _⟩ := mem_cayleyCGRSet_iff.mp hmem
    mem_cayleyPathSpace_iff.mpr ⟨h0, hγ.adj_succ⟩⟩

/-- Range-restricted Vietoris map $\Theta : \partial G \to \mathrm{validCGRCompacts}\; S$. -/
def cgrValidCompactsMap {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) : validCGRCompacts S :=
  ⟨cgrCompactsMap hS hG η, cgrCompactsMap_mem_validCGRCompacts hS hG η⟩

lemma nonempty_pathSetTypeImage_of_valid {G : Type*} [Group G] [TopologicalSpace G] {S : Set G}
    (hSymm : S⁻¹ = S) (F : validCGRCompacts S) :
    (pathSetTypeImage hSymm (F.1 : Set (ℕ → G))).Nonempty := by
  obtain ⟨γ, hγ⟩ := F.2.1
  have hadj := (mem_cayleyPathSpace_iff.mp (F.2.2 hγ)).2
  exact ⟨rayType hSymm γ hadj, mem_pathSetTypeImage_iff.mpr ⟨γ, hadj, hγ, rfl⟩⟩

/-- The Vietoris lexicographic-minimum type map $\Psi : \mathrm{validCGRCompacts}\; S \to
S^\mathbb{N}$, $F \mapsto \min_{\le_{\mathrm{lex}}} \{\mathrm{typ}(\Gamma) \mid \Gamma \in F\}$
(`main.tex` line 395). -/
noncomputable def lexMinTypeOfCompacts {G : Type*} [Group G] [TopologicalSpace G]
    {S : Set G} [LinearOrder S] (hS : IsFinSymmGen S)
    (F : validCGRCompacts S) : ℕ → S :=
  let _ : Finite S := hS.finite
  lexMinSeq (pathSetTypeImage hS.inv_eq_self (F.1 : Set (ℕ → G)))
    (nonempty_pathSetTypeImage_of_valid hS.inv_eq_self F)

lemma lexMinTypeOfCompacts_mem {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} [LinearOrder S] (hS : IsFinSymmGen S) (F : validCGRCompacts S) :
    lexMinTypeOfCompacts hS F ∈ pathSetTypeImage hS.inv_eq_self (F.1 : Set (ℕ → G)) := by
  let _ : Finite S := hS.finite
  exact lexMinSeq_mem (nonempty_pathSetTypeImage_of_valid hS.inv_eq_self F)
    (prefixClosed_pathSetTypeImage hS.inv_eq_self F.1.isCompact.isClosed F.2.2)

lemma toLex_lexMinTypeOfCompacts_le {G : Type*} [Group G] [TopologicalSpace G]
    {S : Set G} [LinearOrder S] (hS : IsFinSymmGen S) (F : validCGRCompacts S) {τ : ℕ → S}
    (hτ : τ ∈ pathSetTypeImage hS.inv_eq_self (F.1 : Set (ℕ → G))) :
    toLex (lexMinTypeOfCompacts hS F) ≤ toLex τ := by
  let _ : Finite S := hS.finite
  exact toLex_lexMinSeq_le (nonempty_pathSetTypeImage_of_valid hS.inv_eq_self F) hτ

/-- Exact factorization $\Phi = \Psi \circ \Theta$ (`main.tex` line 412). -/
theorem boundaryTypeMap_eq_lexMinTypeOfCompacts_comp {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {S : Set G} [LinearOrder S] (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) :
    boundaryTypeMap hS hG = lexMinTypeOfCompacts hS ∘ cgrValidCompactsMap hS hG := by
  funext η
  symm
  refine (eq_boundaryTypeMap_iff hS hG).mpr ⟨?_, ?_⟩
  · simpa [cayleyTypeImage_def, cgrValidCompactsMap, coe_cgrCompactsMap] using
      lexMinTypeOfCompacts_mem hS (cgrValidCompactsMap hS hG η)
  · intro τ hτ
    rw [cayleyTypeImage_def] at hτ
    exact toLex_lexMinTypeOfCompacts_le hS (cgrValidCompactsMap hS hG η) hτ

/-- Basic cylinder open set $U_w \subseteq S^\mathbb{N}$ of sequences starting with `w : Fin k → S`
(`main.tex` line 399). -/
def typeCylinder {S : Type*} {k : ℕ} (w : Fin k → S) : Set (ℕ → S) :=
  {σ : ℕ → S | ∀ i : Fin k, σ i = w i}

/-- Finite prefix vertex sequence $(e, s_0, s_0 s_1, \dots, s_0 \cdots s_{k-1}) \in G^{k+1}$
determined by `w : Fin k → S` (`main.tex` line 401). -/
def prefixVerticesOfWord {G : Type*} [Group G] {S : Set G} :
    ∀ {k : ℕ}, (Fin k → S) → Fin (k + 1) → G
  | 0, _ => fun _ ↦ 1
  | _ + 1, w =>
    let prev := prefixVerticesOfWord (Fin.init w)
    Fin.snoc prev (prev (Fin.last _) * (w (Fin.last _) : G))

@[simp]
lemma prefixVerticesOfWord_zero {G : Type*} [Group G] {S : Set G} :
    ∀ {k : ℕ} (w : Fin k → S), prefixVerticesOfWord w 0 = 1
  | 0, _ => rfl
  | k + 1, w => by
    unfold prefixVerticesOfWord
    rw [show (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) from rfl, Fin.snoc_castSucc]
    exact prefixVerticesOfWord_zero (Fin.init w)

lemma prefixVerticesOfWord_succ {G : Type*} [Group G] {S : Set G} :
    ∀ {k : ℕ} (w : Fin k → S) (i : Fin k),
      prefixVerticesOfWord w i.succ = prefixVerticesOfWord w i.castSucc * (w i : G)
  | 0, _, i => i.elim0
  | k + 1, w, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [prefixVerticesOfWord]
    · simp only [prefixVerticesOfWord, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact (prefixVerticesOfWord_succ (Fin.init w) j).trans (by simp [Fin.init])

/-- Basic open set $U'_w \subseteq G^\mathbb{N}$ corresponding to `w : Fin k → S` (`main.tex`
line 400). -/
def pathPrefixCylinder {G : Type*} [Group G] {S : Set G} {k : ℕ} (w : Fin k → S) : Set (ℕ → G) :=
  {γ : ℕ → G | ∀ i : Fin (k + 1), γ i.1 = prefixVerticesOfWord w i}

/-- Open set $V_w = \bigcup_{\bar y \in C_w} V_{\bar y} \subseteq G^\mathbb{N}$ of sequences whose
first $k$ edge-types lie in $S^k$ and are $\ge_{\mathrm{lex}} w$ (`main.tex` lines 405–408). -/
def pathLexGeOpen {G : Type*} [Group G] (S : Set G) [LinearOrder S] {k : ℕ} (w : Fin k → S) :
    Set (ℕ → G) :=
  ⋃ (y : Fin (k + 1) → G)
    (_ : ∃ hy : ∀ i : Fin k, (y i.castSucc)⁻¹ * y i.succ ∈ S,
      toLex w ≤ toLex (fun i : Fin k ↦ (⟨(y i.castSucc)⁻¹ * y i.succ, hy i⟩ : S))),
    {γ : ℕ → G | ∀ i : Fin (k + 1), γ i.1 = y i}

lemma isOpen_pathPrefixCylinder {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {S : Set G} {k : ℕ} (w : Fin k → S) : IsOpen (pathPrefixCylinder w) := by
  have heq : pathPrefixCylinder w =
      ⋂ i : Fin (k + 1), (fun γ : ℕ → G ↦ γ i.1) ⁻¹' {prefixVerticesOfWord w i} := by
    ext; simp [pathPrefixCylinder]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply _)

lemma isOpen_pathLexGeOpen {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (S : Set G) [LinearOrder S] {k : ℕ} (w : Fin k → S) : IsOpen (pathLexGeOpen S w) := by
  refine isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦ ?_
  have heq : {γ : ℕ → G | ∀ i : Fin (k + 1), γ i.1 = y i} =
      ⋂ i : Fin (k + 1), (fun γ : ℕ → G ↦ γ i.1) ⁻¹' {y i} := by ext; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply _)

private lemma mem_pathPrefixCylinder_iff_rayType {G : Type*} [Group G] {S : Set G}
    (hSymm : S⁻¹ = S) {k : ℕ} (w : Fin k → S) {γ : ℕ → G} (h0 : γ 0 = 1)
    (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))) :
    γ ∈ pathPrefixCylinder w ↔ rayType hSymm γ hadj ∈ typeCylinder w := by
  constructor
  · intro hγ i
    apply Subtype.ext
    rw [rayType_coe_apply]
    have h1 : γ i.1 = prefixVerticesOfWord w i.castSucc := hγ i.castSucc
    have h2 : γ (i.1 + 1) = prefixVerticesOfWord w i.succ := hγ i.succ
    rw [h1, h2, prefixVerticesOfWord_succ, inv_mul_cancel_left]
  · intro htyp i
    induction i using Fin.induction with
    | zero => simpa using h0
    | succ j ih =>
      have hstep : γ (j.1 + 1) = γ j.1 * (rayType hSymm γ hadj j.1 : G) := by
        rw [rayType_coe_apply, mul_inv_cancel_left]
      have ih' : γ j.1 = prefixVerticesOfWord w j.castSucc := ih
      change γ (j.1 + 1) = prefixVerticesOfWord w j.succ
      rw [hstep, ih', htyp j, prefixVerticesOfWord_succ]

private lemma toLex_restrict_fin_mono {α : Type*} [LinearOrder α] {k : ℕ} {σ τ : ℕ → α}
    (hle : toLex σ ≤ toLex τ) :
    toLex (fun i : Fin k ↦ σ i.1) ≤ toLex (fun i : Fin k ↦ τ i.1) := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨i, hpre, hi_lt⟩ := hgt
  refine not_lt_of_ge hle ⟨i.1, fun j hj ↦ ?_, hi_lt⟩
  exact hpre ⟨j, hj.trans i.isLt⟩ hj

/-- **Exact Vietoris preimage formula for $\Psi$** (`main.tex` lines 399–412): $\Psi^{-1}(U_w)$
consists precisely of those $F \in \mathrm{validCGRCompacts}\; S$ intersecting $U'_w$ and contained
in $V_w$. -/
theorem preimage_typeCylinder_lexMinTypeOfCompacts {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {S : Set G} [LinearOrder S] (hS : IsFinSymmGen S) {k : ℕ}
    (w : Fin k → S) :
    lexMinTypeOfCompacts hS ⁻¹' typeCylinder w =
      {F : validCGRCompacts S |
        ((F.1 : Set (ℕ → G)) ∩ pathPrefixCylinder w).Nonempty ∧
          (F.1 : Set (ℕ → G)) ⊆ pathLexGeOpen S w} := by
  ext F
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro hF_cyl
    obtain ⟨γ₀, hadj₀, hγ₀F, hγ₀_typ⟩ :=
      mem_pathSetTypeImage_iff.mp (lexMinTypeOfCompacts_mem hS F)
    have hγ₀_0 := (mem_cayleyPathSpace_iff.mp (F.2.2 hγ₀F)).1
    have hγ₀_U : γ₀ ∈ pathPrefixCylinder w :=
      (mem_pathPrefixCylinder_iff_rayType hS.inv_eq_self w hγ₀_0 hadj₀).mpr (by rwa [hγ₀_typ])
    refine ⟨⟨γ₀, hγ₀F, hγ₀_U⟩, fun γ hγF ↦ ?_⟩
    have hadj := (mem_cayleyPathSpace_iff.mp (F.2.2 hγF)).2
    have hle := toLex_restrict_fin_mono (k := k)
      (toLex_lexMinTypeOfCompacts_le hS F (mem_pathSetTypeImage_iff.mpr ⟨γ, hadj, hγF, rfl⟩))
    have hw_eq : (fun i : Fin k ↦ lexMinTypeOfCompacts hS F i.1) = w := funext hF_cyl
    rw [hw_eq] at hle
    refine Set.mem_iUnion₂.mpr ⟨fun i : Fin (k + 1) ↦ γ i.1, ⟨fun i ↦ ?_, ?_⟩, fun _ ↦ rfl⟩
    · exact ((mulCayley_adj_iff_mem hS.inv_eq_self).mp (hadj i.1)).2
    · exact hle.trans_eq
        (congrArg toLex (funext fun i ↦ Subtype.ext (rayType_coe_apply _ _ _ _)))
  · rintro ⟨⟨γ₁, hγ₁F, hγ₁U⟩, hFV⟩
    have ⟨hγ₁_0, hadj₁⟩ := mem_cayleyPathSpace_iff.mp (F.2.2 hγ₁F)
    have htyp₁ : rayType hS.inv_eq_self γ₁ hadj₁ ∈ typeCylinder w :=
      (mem_pathPrefixCylinder_iff_rayType hS.inv_eq_self w hγ₁_0 hadj₁).mp hγ₁U
    have hle₁ : toLex (fun i : Fin k ↦ lexMinTypeOfCompacts hS F i.1) ≤ toLex w := by
      have h := toLex_restrict_fin_mono (k := k)
        (toLex_lexMinTypeOfCompacts_le hS F
          (mem_pathSetTypeImage_iff.mpr ⟨γ₁, hadj₁, hγ₁F, rfl⟩))
      have hw1 : (fun i : Fin k ↦ rayType hS.inv_eq_self γ₁ hadj₁ i.1) = w := funext htyp₁
      rwa [hw1] at h
    obtain ⟨γ₀, hadj₀, hγ₀F, hγ₀_typ⟩ :=
      mem_pathSetTypeImage_iff.mp (lexMinTypeOfCompacts_mem hS F)
    obtain ⟨y, ⟨hy, hwy⟩, hγ₀y⟩ := Set.mem_iUnion₂.mp (hFV hγ₀F)
    have hle₂ : toLex w ≤ toLex (fun i : Fin k ↦ lexMinTypeOfCompacts hS F i.1) := by
      refine hwy.trans_eq (congrArg toLex (funext fun i ↦ ?_))
      apply Subtype.ext
      dsimp only
      rw [← hγ₀_typ, rayType_coe_apply, ← hγ₀y i.castSucc, ← hγ₀y i.succ]
      rfl
    have heq := toLex_inj.mp (le_antisymm hle₁ hle₂)
    exact fun i ↦ congr_fun heq i

/-- Every cylinder preimage $\Psi^{-1}(U_w)$ is open in the Vietoris topology (`main.tex`
line 412). -/
theorem isOpen_preimage_typeCylinder_lexMinTypeOfCompacts {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {S : Set G} [LinearOrder S] (hS : IsFinSymmGen S)
    {k : ℕ} (w : Fin k → S) :
    IsOpen (lexMinTypeOfCompacts hS ⁻¹' typeCylinder w) := by
  rw [preimage_typeCylinder_lexMinTypeOfCompacts]
  have h1 : IsOpen {K : TopologicalSpace.Compacts (ℕ → G) |
      ((K : Set (ℕ → G)) ∩ pathPrefixCylinder w).Nonempty} :=
    TopologicalSpace.Compacts.isOpen_inter_nonempty_of_isOpen (isOpen_pathPrefixCylinder w)
  have h2 : IsOpen {K : TopologicalSpace.Compacts (ℕ → G) |
      (K : Set (ℕ → G)) ⊆ pathLexGeOpen S w} :=
    TopologicalSpace.Compacts.isOpen_subsets_of_isOpen (isOpen_pathLexGeOpen S w)
  exact (h1.inter h2).preimage continuous_subtype_val

/-- Borel measurability of $\Psi : \mathrm{validCGRCompacts}\; S \to S^\mathbb{N}$ (`main.tex`
line 398). -/
theorem measurable_lexMinTypeOfCompacts {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {S : Set G} [LinearOrder S] [MeasurableSpace S]
    (hS : IsFinSymmGen S) :
    let _ : MeasurableSpace (TopologicalSpace.Compacts (ℕ → G)) :=
      borel (TopologicalSpace.Compacts (ℕ → G))
    Measurable (lexMinTypeOfCompacts hS) := by
  intro mK
  let _ := mK
  have _ : BorelSpace (TopologicalSpace.Compacts (ℕ → G)) := ⟨rfl⟩
  have _ : Finite S := hS.finite
  rw [measurable_pi_iff]
  intro n
  refine fun A _ ↦ ?_
  have hA_eq : (fun F : validCGRCompacts S ↦ lexMinTypeOfCompacts hS F n) ⁻¹' A =
      ⋃ s ∈ A, ⋃ (w : {w : Fin (n + 1) → S // w (Fin.last n) = s}),
        lexMinTypeOfCompacts hS ⁻¹' typeCylinder w.1 := by
    ext F
    simp only [Set.mem_preimage, Set.mem_iUnion, typeCylinder, Set.mem_ofPred_eq]
    constructor
    · intro hFn
      exact ⟨lexMinTypeOfCompacts hS F n, hFn,
        ⟨fun i ↦ lexMinTypeOfCompacts hS F i.1, rfl⟩, fun _ ↦ rfl⟩
    · rintro ⟨s, hsA, ⟨w, hw_last⟩, hFw⟩
      have hlast : lexMinTypeOfCompacts hS F n = s := by
        simpa [hw_last] using hFw (Fin.last n)
      rwa [hlast]
  rw [hA_eq]
  refine (Set.toFinite A).measurableSet_biUnion fun s _ ↦ ?_
  exact MeasurableSet.iUnion fun w ↦
    (isOpen_preimage_typeCylinder_lexMinTypeOfCompacts hS w.1).measurableSet

/-- **Proposition 3.3 (Borel measurability)** (`\label{prop:Borel}`, `main.tex` lines 371–413):
$\Phi = \mathrm{boundaryTypeMap}\; hS\; hG : \partial G \to S^\mathbb{N}$ is Borel measurable. -/
theorem measurable_boundaryTypeMap {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    [MeasurableSpace S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    Measurable (boundaryTypeMap hS hG) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let _ : MeasurableSpace (TopologicalSpace.Compacts (ℕ → G)) :=
    borel (TopologicalSpace.Compacts (ℕ → G))
  have hΘ_valid : Measurable (cgrValidCompactsMap hS hG) :=
    (measurable_cgrCompactsMap hS hG).subtype_mk
  rw [boundaryTypeMap_eq_lexMinTypeOfCompacts_comp hS hG]
  exact (measurable_lexMinTypeOfCompacts hS).comp hΘ_valid

/-- **Proposition 3.3 (Injectivity)** (`\label{prop:Borel}`, `main.tex` line 414):
$\Phi = \mathrm{boundaryTypeMap}\; hS\; hG : \partial G \to S^\mathbb{N}$ is injective. -/
theorem injective_boundaryTypeMap {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    Function.Injective (boundaryTypeMap hS hG) := by
  intro η₁ η₂ h_eq
  have hray_eq : minTypeRay hS hG η₁ = minTypeRay hS hG η₂ := by
    rw [minTypeRay_def, minTypeRay_def, h_eq]
  have h1 := mem_cayleyCGRSet_iff.mp (minTypeRay_mem_cayleyCGRSet hS hG η₁)
  have h2 := mem_cayleyCGRSet_iff.mp (minTypeRay_mem_cayleyCGRSet hS hG η₂)
  rw [hray_eq] at h1
  exact h1.choose_spec.2.symm.trans h2.choose_spec.2

/-- **Proposition 3.3** (`\label{prop:Borel}`, `main.tex` line 371): the uniformizing map
$\Phi : \partial G \to S^\mathbb{N}$ from Definition 3.2 is a Borel injection. -/
theorem measurable_and_injective_boundaryTypeMap {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    [MeasurableSpace S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    Measurable (boundaryTypeMap hS hG) ∧ Function.Injective (boundaryTypeMap hS hG) :=
  ⟨measurable_boundaryTypeMap hS hG, injective_boundaryTypeMap hS hG⟩

end VietorisAndBorel

end Papers.arxiv_2306_02056
