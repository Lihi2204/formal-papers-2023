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

public import Mathlib.Order.PiLex
public import Papers.arxiv_2306_02056.CayleyBoundary
public import Papers.arxiv_2306_02056.HyperbolicGraphRays

/-!
# Lexicographically Minimal Boundary Rays and Finite-Segment Minimality

This module formalizes Definition 3.2 (`\label{def:Gamma_eta}`), translated lexicographic
minimality (`\label{eq:minimum}`), and finite geodesic-segment minimality in Section 3–4 of Petr
Naryshkin and Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of boundary actions
of hyperbolic groups* (`arXiv:2306.02056`), under standard Lean axioms inside
`namespace Papers.«arxiv-2306.02056»`.

## Main declarations

- `Papers.«arxiv-2306.02056».cayleyPathSpace`,
  `Papers.«arxiv-2306.02056».pathSetTypeImage`,
  `Papers.«arxiv-2306.02056».cayleyTypeImage`
- `Papers.«arxiv-2306.02056».boundaryTypeMap`,
  `Papers.«arxiv-2306.02056».minTypeRay`,
  `Papers.«arxiv-2306.02056».eq_minTypeRay_iff`,
  `Papers.«arxiv-2306.02056».eq_mul_minTypeRay_iff`
- `Papers.«arxiv-2306.02056».walkFinType`,
  `Papers.«arxiv-2306.02056».toLex_slice_boundaryTypeMap_le_walkFinType`,
  `Papers.«arxiv-2306.02056».boundaryTypeMap_slice_eq_of_endpoints_eq`,
  `Papers.«arxiv-2306.02056».mul_minTypeRay_segment_eq_of_endpoints_eq`

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Definition 3.2 (`\label{def:Gamma_eta}`, lines 358–369): `boundaryTypeMap`,
  `minTypeRay`, `isLeast_toLex_boundaryTypeMap`, `eq_boundaryTypeMap_iff`.
- Section 4, Lemma 4.3 (`\label{eq:minimum}` and lines 555–576):
  `boundaryTypeMap_le_lex_of_mem_cayleyCGRSet_smul`, `eq_mul_minTypeRay_iff`,
  `toLex_slice_boundaryTypeMap_le_walkFinType`, `boundaryTypeMap_slice_eq_of_endpoints_eq`,
  `mul_minTypeRay_segment_eq_of_endpoints_eq`.

-/

public section

open Filter Function MeasureTheory Set SimpleGraph TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2306_02056

section BoundaryTypeMap

private noncomputable def lexMinPrefix {α : Type*} [Finite α] [LinearOrder α]
    (T : Set (ℕ → α)) (hT_ne : T.Nonempty) :
    (n : ℕ) → {w : Fin n → α // ∃ τ ∈ T, ∀ i : Fin n, τ i = w i}
  | 0 => ⟨Fin.elim0, let ⟨τ, hτ⟩ := hT_ne; ⟨τ, hτ, fun i ↦ i.elim0⟩⟩
  | n + 1 =>
    let prev := lexMinPrefix T hT_ne n
    let A : Set α := {s : α | ∃ τ ∈ T, (∀ i : Fin n, τ i = prev.1 i) ∧ τ n = s}
    have hA_ne : A.Nonempty := let ⟨τ, hτ, hp⟩ := prev.2; ⟨τ n, τ, hτ, hp, rfl⟩
    have hA_fin : A.Finite := Set.toFinite A
    let sMin : α := hA_fin.toFinset.min' (hA_fin.toFinset_nonempty.mpr hA_ne)
    have hs_mem : sMin ∈ A := hA_fin.mem_toFinset.mp (Finset.min'_mem _ _)
    ⟨Fin.snoc prev.1 sMin, by
      obtain ⟨τ, hτ, hp, htn⟩ := hs_mem
      refine ⟨τ, hτ, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using htn
      · simpa [Fin.snoc_castSucc] using hp j⟩

/-- The lexicographically minimal sequence in a prefix-closed nonempty subset `T ⊆ ℕ → α`
for a finite linearly ordered alphabet `α`. -/
noncomputable def lexMinSeq {α : Type*} [Finite α] [LinearOrder α]
    (T : Set (ℕ → α)) (hT_ne : T.Nonempty) : ℕ → α :=
  fun n ↦ (lexMinPrefix T hT_ne (n + 1)).1 (Fin.last n)

private lemma lexMinPrefix_apply {α : Type*} [Finite α] [LinearOrder α]
    (T : Set (ℕ → α)) (hT_ne : T.Nonempty) :
    ∀ (n : ℕ) (i : Fin n), (lexMinPrefix T hT_ne n).1 i = lexMinSeq T hT_ne i
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rfl
    · simp only [lexMinPrefix, Fin.snoc_castSucc, Fin.val_castSucc]
      exact lexMinPrefix_apply T hT_ne n j

/-- If `T ⊆ ℕ → α` is closed under finite-prefix limits and nonempty, `lexMinSeq T hT_ne ∈ T`. -/
theorem lexMinSeq_mem {α : Type*} [Finite α] [LinearOrder α]
    {T : Set (ℕ → α)} (hT_ne : T.Nonempty)
    (hclosed : ∀ σ : ℕ → α, (∀ n : ℕ, ∃ τ ∈ T, ∀ j < n, τ j = σ j) → σ ∈ T) :
    lexMinSeq T hT_ne ∈ T := by
  refine hclosed (lexMinSeq T hT_ne) fun n ↦ ?_
  obtain ⟨τ, hτ, hp⟩ := (lexMinPrefix T hT_ne n).2
  exact ⟨τ, hτ, fun j hj ↦ (hp ⟨j, hj⟩).trans (lexMinPrefix_apply T hT_ne n ⟨j, hj⟩)⟩

/-- `toLex (lexMinSeq T hT_ne) ≤ toLex τ` for every `τ ∈ T`. -/
theorem toLex_lexMinSeq_le {α : Type*} [Finite α] [LinearOrder α]
    {T : Set (ℕ → α)} (hT_ne : T.Nonempty) {τ : ℕ → α} (hτ : τ ∈ T) :
    toLex (lexMinSeq T hT_ne) ≤ toLex τ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, hpre, hn_lt⟩ := hlt
  change τ n < (lexMinPrefix T hT_ne (n + 1)).1 (Fin.last n) at hn_lt
  simp only [lexMinPrefix, Fin.snoc_last] at hn_lt
  let prev := lexMinPrefix T hT_ne n
  let A : Set α := {s : α | ∃ ρ ∈ T, (∀ i : Fin n, ρ i = prev.1 i) ∧ ρ n = s}
  have hA_fin : A.Finite := Set.toFinite A
  have hτ_mem : τ n ∈ hA_fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨τ, hτ, fun i ↦ ?_, rfl⟩
    exact (hpre i i.isLt).trans (lexMinPrefix_apply T hT_ne n i).symm
  exact not_le_of_gt hn_lt (Finset.min'_le _ _ hτ_mem)

/-- Infinite paths in `SimpleGraph.mulCayley S` starting at `x : G`. -/
def cayleyPathSpace {G : Type*} [Group G] (S : Set G) (x : G) : Set (ℕ → G) :=
  {γ : ℕ → G | γ 0 = x ∧ ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))}

lemma cayleyPathSpace_def {G : Type*} [Group G] (S : Set G) (x : G) :
    cayleyPathSpace S x =
      {γ : ℕ → G | γ 0 = x ∧ ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))} := by rfl

@[simp]
lemma mem_cayleyPathSpace_iff {G : Type*} [Group G] {S : Set G} {x : G} {γ : ℕ → G} :
    γ ∈ cayleyPathSpace S x ↔
      γ 0 = x ∧ ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1)) := by rfl

/-- Closedness of `cayleyPathSpace S x` in `ℕ → G` for discrete `G`. -/
lemma isClosed_cayleyPathSpace {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (S : Set G) (x : G) : IsClosed (cayleyPathSpace S x) := by
  have heq : cayleyPathSpace S x =
      ((fun γ : ℕ → G ↦ γ 0) ⁻¹' {x}) ∩
        ⋂ n : ℕ, (fun γ : ℕ → G ↦ (γ n, γ (n + 1))) ⁻¹'
          {q : G × G | (SimpleGraph.mulCayley S).Adj q.1 q.2} := by
    ext γ; simp [mem_cayleyPathSpace_iff]
  rw [heq]
  exact ((isClosed_discrete _).preimage (continuous_apply 0)).inter
    (isClosed_iInter fun n ↦
      (isClosed_discrete _).preimage ((continuous_apply n).prodMk (continuous_apply (n + 1))))

/-- Set of edge-type sequences in `ℕ → S` arising from a subset `F ⊆ cayleyPathSpace S x`. -/
def pathSetTypeImage {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) (F : Set (ℕ → G)) :
    Set (ℕ → S) :=
  {σ : ℕ → S | ∃ (γ : ℕ → G) (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))),
    γ ∈ F ∧ rayType hSymm γ hadj = σ}

lemma pathSetTypeImage_def {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S)
    (F : Set (ℕ → G)) :
    pathSetTypeImage hSymm F =
      {σ : ℕ → S | ∃ (γ : ℕ → G) (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))),
        γ ∈ F ∧ rayType hSymm γ hadj = σ} := by rfl

@[simp]
lemma mem_pathSetTypeImage_iff {G : Type*} [Group G] {S : Set G} {hSymm : S⁻¹ = S}
    {F : Set (ℕ → G)} {σ : ℕ → S} :
    σ ∈ pathSetTypeImage hSymm F ↔
      ∃ (γ : ℕ → G) (hadj : ∀ n : ℕ, (SimpleGraph.mulCayley S).Adj (γ n) (γ (n + 1))),
        γ ∈ F ∧ rayType hSymm γ hadj = σ := by rfl

/-- Any closed subset `F ⊆ cayleyPathSpace S x` has prefix-closed type image. -/
theorem prefixClosed_pathSetTypeImage {G : Type*} [Group G] [TopologicalSpace G]
    {S : Set G} (hSymm : S⁻¹ = S) {x : G} {F : Set (ℕ → G)}
    (hF_closed : IsClosed F) (hF_sub : F ⊆ cayleyPathSpace S x) :
    ∀ σ : ℕ → S, (∀ n : ℕ, ∃ τ ∈ pathSetTypeImage hSymm F, ∀ j < n, τ j = σ j) →
      σ ∈ pathSetTypeImage hSymm F := by
  intro σ hpre
  choose τ hτ hτ_eq using hpre
  choose γ hadj hγF hγ_type using hτ
  have hγ_agree : ∀ n k : ℕ, k ≤ n → γ n k = rayOfType x σ k := by
    intro n k hkn
    induction k with
    | zero =>
      rw [rayOfType_zero]
      exact (hF_sub (hγF n)).1
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hkn
      have hstep : γ n (k + 1) = γ n k * (rayType hSymm (γ n) (hadj n) k : G) := by
        rw [rayType_coe_apply, mul_inv_cancel_left]
      rw [hstep, ih (Nat.le_of_lt hk_lt), hγ_type n, hτ_eq n k hk_lt, rayOfType_succ]
  have htend : Tendsto γ atTop (𝓝 (rayOfType x σ)) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_nhds.mpr fun U hU hkU ↦ eventually_atTop.mpr ⟨k, fun n hnk ↦ ?_⟩
    dsimp only
    rwa [hγ_agree n k hnk]
  have hmem : rayOfType x σ ∈ F := hF_closed.mem_of_tendsto htend (Eventually.of_forall hγF)
  have hadj_lim := (hF_sub hmem).2
  refine ⟨rayOfType x σ, hadj_lim, hmem, ?_⟩
  ext k
  simp [rayType_coe_apply, rayOfType_succ]

/-- The set of edge types $\{\mathrm{typ}(\Gamma) \mid \Gamma \in \mathrm{CGR}(x, \eta)\} \subseteq
S^\mathbb{N}$ of combinatorial geodesic rays from `x` to `η`. -/
def cayleyTypeImage {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) (η : CayleyBoundary hS hG) : Set (ℕ → S) :=
  pathSetTypeImage hS.inv_eq_self (cayleyCGRSet hS hG x η)

lemma cayleyTypeImage_def {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) (η : CayleyBoundary hS hG) :
    cayleyTypeImage hS hG x η = pathSetTypeImage hS.inv_eq_self (cayleyCGRSet hS hG x η) := by rfl

@[simp]
lemma mem_cayleyTypeImage_iff {G : Type*} [Group G] {S : Set G} {hS : IsFinSymmGen S}
    {hG : TauCeti.IsWordHyperbolicGroup G} {x : G} {η : CayleyBoundary hS hG} {σ : ℕ → S} :
    σ ∈ cayleyTypeImage hS hG x η ↔
      ∃ (γ : ℕ → G) (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ),
        γ ∈ cayleyCGRSet hS hG x η ∧ rayType hS.inv_eq_self γ hγ.adj_succ = σ := by
  rw [cayleyTypeImage_def, mem_pathSetTypeImage_iff]
  constructor
  · rintro ⟨γ, hadj, hmem, rfl⟩
    have ⟨hγ, _, _⟩ := mem_cayleyCGRSet_iff.mp hmem
    exact ⟨γ, hγ, hmem, rfl⟩
  · rintro ⟨γ, hγ, hmem, rfl⟩
    exact ⟨γ, hγ.adj_succ, hmem, rfl⟩

/-- Left multiplication preserves `cayleyTypeImage`: $\mathrm{typ}(\mathrm{CGR}(gx, g\eta)) =
\mathrm{typ}(\mathrm{CGR}(x, \eta))$. -/
theorem cayleyTypeImage_mul_left {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (g x : G) (η : CayleyBoundary hS hG) :
    cayleyTypeImage hS hG (g * x) (g • η) = cayleyTypeImage hS hG x η := by
  ext σ
  simp only [mem_cayleyTypeImage_iff]
  constructor
  · rintro ⟨γ', hγ', hmem', rfl⟩
    rw [← image_mul_left_cayleyCGRSet] at hmem'
    obtain ⟨γ, hmem, rfl⟩ := hmem'
    have ⟨hγ, _, _⟩ := mem_cayleyCGRSet_iff.mp hmem
    refine ⟨γ, hγ, hmem, ?_⟩
    exact (rayType_mul_left hS.inv_eq_self g γ hγ.adj_succ).symm
  · rintro ⟨γ, hγ, hmem, rfl⟩
    refine ⟨fun n ↦ g * γ n, hγ.map_iso (SimpleGraph.mulCayleyLeftIso S g),
      (mem_cayleyCGRSet_mul_left_iff hS hG g x η).mpr hmem, ?_⟩
    exact rayType_mul_left hS.inv_eq_self g γ hγ.adj_succ

lemma nonempty_cayleyTypeImage {G : Type*} [Group G] {S : Set G} (hS : IsFinSymmGen S)
    (hG : TauCeti.IsWordHyperbolicGroup G) (x : G) (η : CayleyBoundary hS hG) :
    (cayleyTypeImage hS hG x η).Nonempty := by
  obtain ⟨γ, hmem⟩ := nonempty_cayleyCGRSet hS hG x η
  have ⟨hγ, _, _⟩ := mem_cayleyCGRSet_iff.mp hmem
  exact ⟨rayType hS.inv_eq_self γ hγ.adj_succ, mem_cayleyTypeImage_iff.mpr ⟨γ, hγ, hmem, rfl⟩⟩

/-- **Definition 3.2** (`\label{def:Gamma_eta}`, `main.tex` line 358): the uniformizing map
$\Phi : \partial G \to S^\mathbb{N}$, $\eta \mapsto \sigma_\eta = \min_{\le_{\mathrm{lex}}}
\{\mathrm{typ}(\Gamma) \mid \Gamma \in \mathrm{CGR}(e, \eta)\}$. -/
noncomputable def boundaryTypeMap {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) : ℕ → S :=
  let _ : Finite S := hS.finite
  lexMinSeq (cayleyTypeImage hS hG (1 : G) η) (nonempty_cayleyTypeImage hS hG (1 : G) η)

lemma boundaryTypeMap_def {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) :
    boundaryTypeMap hS hG η =
      let _ : Finite S := hS.finite
      lexMinSeq (cayleyTypeImage hS hG (1 : G) η) (nonempty_cayleyTypeImage hS hG (1 : G) η) := by
  rfl

/-- `boundaryTypeMap hS hG η` belongs to `cayleyTypeImage hS hG 1 η`. -/
theorem boundaryTypeMap_mem_cayleyTypeImage {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    boundaryTypeMap hS hG η ∈ cayleyTypeImage hS hG (1 : G) η := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let _ : Finite S := hS.finite
  rw [boundaryTypeMap_def]
  refine lexMinSeq_mem (nonempty_cayleyTypeImage hS hG (1 : G) η) fun σ hpre ↦ ?_
  rw [cayleyTypeImage_def] at hpre ⊢
  refine prefixClosed_pathSetTypeImage hS.inv_eq_self (x := (1 : G))
    (isClosed_cayleyCGRSet hS hG (1 : G) η) (fun γ hmem ↦ ?_) σ hpre
  obtain ⟨hγ, h0, _⟩ := mem_cayleyCGRSet_iff.mp hmem
  exact ⟨h0, hγ.adj_succ⟩

/-- Existence of a ray in `cayleyCGRSet hS hG 1 η` realizing `boundaryTypeMap hS hG η`. -/
theorem boundaryTypeMap_mem_image {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    ∃ (γ : ℕ → G) (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ),
      γ ∈ cayleyCGRSet hS hG (1 : G) η ∧
        rayType hS.inv_eq_self γ hγ.adj_succ = boundaryTypeMap hS hG η :=
  mem_cayleyTypeImage_iff.mp (boundaryTypeMap_mem_cayleyTypeImage hS hG η)

/-- Lexicographic minimality of `boundaryTypeMap hS hG η` over `cayleyTypeImage hS hG 1 η`. -/
theorem toLex_boundaryTypeMap_le_of_mem_cayleyTypeImage {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {η : CayleyBoundary hS hG} {τ : ℕ → S} (hτ : τ ∈ cayleyTypeImage hS hG (1 : G) η) :
    toLex (boundaryTypeMap hS hG η) ≤ toLex τ := by
  let _ : Finite S := hS.finite
  exact toLex_lexMinSeq_le (nonempty_cayleyTypeImage hS hG (1 : G) η) hτ

/-- For every `γ ∈ cayleyCGRSet hS hG 1 η`,
`toLex (boundaryTypeMap hS hG η) ≤ toLex (rayType ... γ ...)`. -/
theorem boundaryTypeMap_le_lex {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {η : CayleyBoundary hS hG}
    {γ : ℕ → G} (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ)
    (hmem : γ ∈ cayleyCGRSet hS hG (1 : G) η) :
    toLex (boundaryTypeMap hS hG η) ≤
      toLex (rayType hS.inv_eq_self γ hγ.adj_succ) :=
  toLex_boundaryTypeMap_le_of_mem_cayleyTypeImage hS hG
    (mem_cayleyTypeImage_iff.mpr ⟨γ, hγ, hmem, rfl⟩)

/-- `toLex (boundaryTypeMap hS hG η)` is the least element of
`toLex '' cayleyTypeImage hS hG 1 η`. -/
theorem isLeast_toLex_boundaryTypeMap {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    IsLeast (toLex '' cayleyTypeImage hS hG (1 : G) η)
      (toLex (boundaryTypeMap hS hG η)) := by
  refine ⟨Set.mem_image_of_mem toLex (boundaryTypeMap_mem_cayleyTypeImage hS hG η), ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact toLex_boundaryTypeMap_le_of_mem_cayleyTypeImage hS hG hτ

/-- Uniqueness characterization of `boundaryTypeMap hS hG η` (`\label{def:Gamma_eta}`). -/
theorem eq_boundaryTypeMap_iff {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {η : CayleyBoundary hS hG}
    {σ : ℕ → S} :
    σ = boundaryTypeMap hS hG η ↔
      σ ∈ cayleyTypeImage hS hG (1 : G) η ∧
        ∀ τ ∈ cayleyTypeImage hS hG (1 : G) η, toLex σ ≤ toLex τ := by
  constructor
  · rintro rfl
    exact ⟨boundaryTypeMap_mem_cayleyTypeImage hS hG η,
      fun τ hτ ↦ toLex_boundaryTypeMap_le_of_mem_cayleyTypeImage hS hG hτ⟩
  · rintro ⟨hσ, hmin⟩
    exact toLex_inj.mp (le_antisymm (hmin _ (boundaryTypeMap_mem_cayleyTypeImage hS hG η))
      (toLex_boundaryTypeMap_le_of_mem_cayleyTypeImage hS hG hσ))

/-- The unique canonical combinatorial geodesic ray $\Gamma_\eta \in \mathrm{CGR}(e, \eta)$ with
$\mathrm{typ}(\Gamma_\eta) = \sigma_\eta$ (`main.tex` line 547). -/
noncomputable def minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G)
    (η : CayleyBoundary hS hG) : ℕ → G :=
  rayOfType (1 : G) (boundaryTypeMap hS hG η)

lemma minTypeRay_def {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    minTypeRay hS hG η = rayOfType (1 : G) (boundaryTypeMap hS hG η) := by rfl

@[simp]
lemma minTypeRay_zero {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    minTypeRay hS hG η 0 = 1 := by
  rw [minTypeRay_def, rayOfType_zero]

@[simp]
lemma minTypeRay_succ {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG)
    (n : ℕ) :
    minTypeRay hS hG η (n + 1) = minTypeRay hS hG η n * (boundaryTypeMap hS hG η n : G) := by
  rw [minTypeRay_def, rayOfType_succ]

/-- `minTypeRay hS hG η` belongs to `cayleyCGRSet hS hG 1 η`. -/
theorem minTypeRay_mem_cayleyCGRSet {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    minTypeRay hS hG η ∈ cayleyCGRSet hS hG (1 : G) η := by
  obtain ⟨γ, hγ, hmem, htyp⟩ := boundaryTypeMap_mem_image hS hG η
  have h0 : γ 0 = 1 := (mem_cayleyCGRSet_iff.mp hmem).choose_spec.1
  have heq : minTypeRay hS hG η = γ := by
    rw [minTypeRay_def, ← htyp, ← h0, rayOfType_rayType]
  rwa [heq]

/-- `minTypeRay hS hG η` is a combinatorial geodesic ray in `SimpleGraph.mulCayley S`. -/
theorem isCombGeodesicRay_minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    (SimpleGraph.mulCayley S).IsCombGeodesicRay (minTypeRay hS hG η) :=
  (mem_cayleyCGRSet_iff.mp (minTypeRay_mem_cayleyCGRSet hS hG η)).choose

@[simp]
theorem rayType_minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (η : CayleyBoundary hS hG) :
    rayType hS.inv_eq_self (minTypeRay hS hG η)
      (isCombGeodesicRay_minTypeRay hS hG η).adj_succ = boundaryTypeMap hS hG η := by
  ext n
  simp [rayType_coe_apply]

/-- Uniqueness of `minTypeRay hS hG η` in `cayleyCGRSet hS hG 1 η`. -/
theorem eq_minTypeRay_iff {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {η : CayleyBoundary hS hG}
    {γ : ℕ → G} :
    γ = minTypeRay hS hG η ↔
      ∃ hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ,
        γ ∈ cayleyCGRSet hS hG (1 : G) η ∧
          ∀ (γ' : ℕ → G) (hγ' : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ'),
            γ' ∈ cayleyCGRSet hS hG (1 : G) η →
              toLex (rayType hS.inv_eq_self γ hγ.adj_succ) ≤
                toLex (rayType hS.inv_eq_self γ' hγ'.adj_succ) := by
  constructor
  · rintro rfl
    refine ⟨isCombGeodesicRay_minTypeRay hS hG η, minTypeRay_mem_cayleyCGRSet hS hG η, ?_⟩
    intro γ' hγ' hmem'
    rw [rayType_minTypeRay]
    exact boundaryTypeMap_le_lex hS hG hγ' hmem'
  · rintro ⟨hγ, hmem, hmin⟩
    have htyp : rayType hS.inv_eq_self γ hγ.adj_succ = boundaryTypeMap hS hG η := by
      rw [eq_boundaryTypeMap_iff]
      refine ⟨mem_cayleyTypeImage_iff.mpr ⟨γ, hγ, hmem, rfl⟩, ?_⟩
      rintro τ ht
      obtain ⟨γ', hγ', hmem', rfl⟩ := mem_cayleyTypeImage_iff.mp ht
      exact hmin γ' hγ' hmem'
    have h0 : γ 0 = 1 := (mem_cayleyCGRSet_iff.mp hmem).choose_spec.1
    rw [minTypeRay_def, ← htyp, ← h0, rayOfType_rayType]

/-- Left-translated canonical ray $g \Gamma_\zeta$ belongs to $\mathrm{CGR}(g, g\zeta)$ (`main.tex`
line 549). -/
theorem mul_minTypeRay_mem_cayleyCGRSet {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (g : G)
    (ζ : CayleyBoundary hS hG) :
    (fun n ↦ g * minTypeRay hS hG ζ n) ∈ cayleyCGRSet hS hG g (g • ζ) := by
  have h := (mem_cayleyCGRSet_mul_left_iff hS hG g (1 : G) ζ).mpr
    (minTypeRay_mem_cayleyCGRSet hS hG ζ)
  simpa [mul_one] using h

theorem isCombGeodesicRay_mul_minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (g : G)
    (ζ : CayleyBoundary hS hG) :
    (SimpleGraph.mulCayley S).IsCombGeodesicRay (fun n ↦ g * minTypeRay hS hG ζ n) :=
  (isCombGeodesicRay_minTypeRay hS hG ζ).map_iso (SimpleGraph.mulCayleyLeftIso S g)

@[simp]
theorem rayType_mul_minTypeRay {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (g : G)
    (ζ : CayleyBoundary hS hG) :
    rayType hS.inv_eq_self (fun n ↦ g * minTypeRay hS hG ζ n)
      (isCombGeodesicRay_mul_minTypeRay hS hG g ζ).adj_succ = boundaryTypeMap hS hG ζ := by
  have hadj := (isCombGeodesicRay_minTypeRay hS hG ζ).adj_succ
  exact (rayType_mul_left hS.inv_eq_self g (minTypeRay hS hG ζ) hadj).trans
    (rayType_minTypeRay hS hG ζ)

/-- **Translated lexicographic minimality** (`\label{eq:minimum}`, `main.tex` line 558): for every
`γ ∈ cayleyCGRSet hS hG g (g • ζ)`, `toLex (boundaryTypeMap hS hG ζ) ≤ toLex (typ γ)`. -/
theorem boundaryTypeMap_le_lex_of_mem_cayleyCGRSet_smul {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {g : G}
    {ζ : CayleyBoundary hS hG} {γ : ℕ → G}
    (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ)
    (hmem : γ ∈ cayleyCGRSet hS hG g (g • ζ)) :
    toLex (boundaryTypeMap hS hG ζ) ≤ toLex (rayType hS.inv_eq_self γ hγ.adj_succ) := by
  have htyp : rayType hS.inv_eq_self γ hγ.adj_succ ∈ cayleyTypeImage hS hG (1 : G) ζ := by
    rw [← cayleyTypeImage_mul_left hS hG g (1 : G) ζ, mul_one]
    exact mem_cayleyTypeImage_iff.mpr ⟨γ, hγ, hmem, rfl⟩
  exact toLex_boundaryTypeMap_le_of_mem_cayleyTypeImage hS hG htyp

/-- Uniqueness of $g \Gamma_\zeta$ as the $\le_{\mathrm{lex}}$-minimal ray in
$\mathrm{CGR}(g, g\zeta)$ (`\label{eq:minimum}`, `main.tex` lines 555–561). -/
theorem eq_mul_minTypeRay_iff {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {g : G}
    {ζ : CayleyBoundary hS hG} {γ : ℕ → G} :
    γ = (fun n ↦ g * minTypeRay hS hG ζ n) ↔
      ∃ hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ,
        γ ∈ cayleyCGRSet hS hG g (g • ζ) ∧
          ∀ (γ' : ℕ → G) (hγ' : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ'),
            γ' ∈ cayleyCGRSet hS hG g (g • ζ) →
              toLex (rayType hS.inv_eq_self γ hγ.adj_succ) ≤
                toLex (rayType hS.inv_eq_self γ' hγ'.adj_succ) := by
  constructor
  · rintro rfl
    refine ⟨isCombGeodesicRay_mul_minTypeRay hS hG g ζ,
      mul_minTypeRay_mem_cayleyCGRSet hS hG g ζ, ?_⟩
    intro γ' hγ' hmem'
    rw [rayType_mul_minTypeRay]
    exact boundaryTypeMap_le_lex_of_mem_cayleyCGRSet_smul hS hG hγ' hmem'
  · rintro ⟨hγ, hmem, hmin⟩
    have hinv_mem : (fun n ↦ g⁻¹ * γ n) ∈ cayleyCGRSet hS hG (1 : G) ζ := by
      have h := (mem_cayleyCGRSet_mul_left_iff hS hG g (1 : G) ζ (γ := fun n ↦ g⁻¹ * γ n))
      rw [mul_one] at h
      exact h.mp (by simpa [mul_inv_cancel_left] using hmem)
    have hinv_eq : (fun n ↦ g⁻¹ * γ n) = minTypeRay hS hG ζ := by
      rw [eq_minTypeRay_iff]
      refine ⟨hγ.map_iso (SimpleGraph.mulCayleyLeftIso S g⁻¹), hinv_mem, ?_⟩
      intro γ' hγ' hmem'
      have h1 : toLex (rayType hS.inv_eq_self (fun n ↦ g⁻¹ * γ n)
          (hγ.map_iso (SimpleGraph.mulCayleyLeftIso S g⁻¹)).adj_succ) =
          toLex (rayType hS.inv_eq_self γ hγ.adj_succ) :=
        congrArg toLex (rayType_mul_left hS.inv_eq_self g⁻¹ γ hγ.adj_succ)
      have hg_mem : (fun n ↦ g * γ' n) ∈ cayleyCGRSet hS hG g (g • ζ) := by
        have h := (mem_cayleyCGRSet_mul_left_iff hS hG g (1 : G) ζ).mpr hmem'
        simpa [mul_one] using h
      have h2 : toLex (rayType hS.inv_eq_self (fun n ↦ g * γ' n)
          (hγ'.map_iso (SimpleGraph.mulCayleyLeftIso S g)).adj_succ) =
          toLex (rayType hS.inv_eq_self γ' hγ'.adj_succ) :=
        congrArg toLex (rayType_mul_left hS.inv_eq_self g γ' hγ'.adj_succ)
      rw [h1, ← h2]
      exact hmin (fun n ↦ g * γ' n) (hγ'.map_iso (SimpleGraph.mulCayleyLeftIso S g)) hg_mem
    ext n
    simpa [mul_inv_cancel_left] using congr_arg (g * ·) (congr_fun hinv_eq n)

/-- Edge-type sequence in `Fin N → S` of a walk `p` of length `N` in `SimpleGraph.mulCayley S`. -/
def walkFinType {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) {u v : G}
    (p : (SimpleGraph.mulCayley S).Walk u v) {N : ℕ} (hp : p.length = N) : Fin N → S :=
  fun i ↦
    have hadj : (SimpleGraph.mulCayley S).Adj (p.getVert i.1) (p.getVert (i.1 + 1)) :=
      p.adj_getVert_succ (hp ▸ i.isLt)
    ⟨(p.getVert i.1)⁻¹ * p.getVert (i.1 + 1), ((mulCayley_adj_iff_mem hSymm).mp hadj).2⟩

@[simp]
lemma walkFinType_coe_apply {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ = S) {u v : G}
    (p : (SimpleGraph.mulCayley S).Walk u v) {N : ℕ} (hp : p.length = N) (i : Fin N) :
    ((walkFinType hSymm p hp i : S) : G) = (p.getVert i.1)⁻¹ * p.getVert (i.1 + 1) := by rfl

private lemma substituteRayWalk_mem_cayleyCGRSet {G : Type*} [Group G] {S : Set G}
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {x : G}
    {η : CayleyBoundary hS hG} {γ : ℕ → G} (hγ : (SimpleGraph.mulCayley S).IsCombGeodesicRay γ)
    (hmem : γ ∈ cayleyCGRSet hS hG x η) (T N : ℕ)
    (p : (SimpleGraph.mulCayley S).Walk (γ T) (γ (T + N))) (hp : p.IsGeodesic) :
    substituteRayWalk γ T (T + N) p ∈ cayleyCGRSet hS hG x η := by
  have hγ' := isCombGeodesicRay_substituteRayWalk hγ (Nat.le_add_right T N) hp
  have hasymp := isAsymptoticRay_substituteRayWalk hγ (Nat.le_add_right T N) hp
  obtain ⟨_, B, hB⟩ := (isAsymptoticRay_iff_reachable_and_bdd_dist hγ' hγ).mp hasymp
  obtain ⟨_, hx0, hlim⟩ := mem_cayleyCGRSet_iff.mp hmem
  refine mem_cayleyCGRSet_iff.mpr ⟨hγ', (substituteRayWalk_zero p).trans hx0, ?_⟩
  rw [← hlim, cayleyRayLimit_eq_iff_bdd_dist]
  exact ⟨B, hB⟩

/-- **Finite geodesic-segment lexicographic minimality** (`main.tex` lines 563–569): every finite
subsegment of $g \Gamma_\zeta$ from `T` to `T + N` has $\le_{\mathrm{lex}}$-minimal edge-type among
all geodesic walks between its endpoints. -/
theorem toLex_slice_boundaryTypeMap_le_walkFinType {G : Type*} [Group G] {S : Set G}
    [LinearOrder S] (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) (g : G)
    (ζ : CayleyBoundary hS hG) (T N : ℕ)
    (p : (SimpleGraph.mulCayley S).Walk
      (g * minTypeRay hS hG ζ T) (g * minTypeRay hS hG ζ (T + N)))
    (hp : p.IsGeodesic) (hp_len : p.length = N) :
    toLex (fun i : Fin N ↦ boundaryTypeMap hS hG ζ (T + i.1)) ≤
      toLex (walkFinType hS.inv_eq_self p hp_len) := by
  let γ := fun n ↦ g * minTypeRay hS hG ζ n
  have hγ := isCombGeodesicRay_mul_minTypeRay hS hG g ζ
  have hmem := mul_minTypeRay_mem_cayleyCGRSet hS hG g ζ
  have hγ' := isCombGeodesicRay_substituteRayWalk hγ (Nat.le_add_right T N) hp
  have hmem' := substituteRayWalk_mem_cayleyCGRSet hS hG hγ hmem T N p hp
  have hle := boundaryTypeMap_le_lex_of_mem_cayleyCGRSet_smul hS hG hγ' hmem'
  let γ' := substituteRayWalk γ T (T + N) p
  have htype_outside : ∀ k : ℕ, (k < T ∨ T + N ≤ k) →
      rayType hS.inv_eq_self γ' hγ'.adj_succ k = boundaryTypeMap hS hG ζ k := by
    intro k hk
    apply Subtype.ext
    rw [rayType_coe_apply, ← rayType_mul_minTypeRay hS hG g ζ, rayType_coe_apply]
    rcases hk with hklt | hkge
    · have hk1 : γ' k = γ k := by
        simp [γ', substituteRayWalk_apply, substituteRaySegment_apply, hklt]
      have hk2 : γ' (k + 1) = γ (k + 1) := by
        simp only [γ', substituteRayWalk_apply, substituteRaySegment_apply]
        by_cases hlt : k + 1 < T
        · simp [hlt]
        · have heq : k + 1 = T := by omega
          simp [heq]
      rw [hk1, hk2]
    · have hk1 : γ' k = γ k := substituteRayWalk_eq_of_ge hγ (Nat.le_add_right T N) hp hkge
      have hk2 : γ' (k + 1) = γ (k + 1) :=
        substituteRayWalk_eq_of_ge hγ (Nat.le_add_right T N) hp (Nat.le_succ_of_le hkge)
      rw [hk1, hk2]
  have htype_inside : ∀ i : Fin N,
      rayType hS.inv_eq_self γ' hγ'.adj_succ (T + i.1) = walkFinType hS.inv_eq_self p hp_len i := by
    intro i
    apply Subtype.ext
    rw [rayType_coe_apply, walkFinType_coe_apply]
    have h1 : γ' (T + i.1) = p.getVert i.1 := by
      simp only [γ', substituteRayWalk_apply, substituteRaySegment_apply]
      have hnot : ¬ (T + i.1 < T) := by omega
      have hle' : T + i.1 ≤ T + N := by omega
      simp [hnot, hle']
    have h2 : γ' (T + i.1 + 1) = p.getVert (i.1 + 1) := by
      simp only [γ', substituteRayWalk_apply, substituteRaySegment_apply]
      have hnot : ¬ (T + i.1 + 1 < T) := by omega
      have hle' : T + i.1 + 1 ≤ T + N := by omega
      have hsub : T + i.1 + 1 - T = i.1 + 1 := by omega
      simp [hnot, hle', hsub]
    rw [h1, h2]
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨i, hpre, hi_lt⟩ := hgt
  refine not_lt_of_ge hle ⟨T + i.1, fun j hj ↦ ?_, ?_⟩
  · have hj_lt : j < T + i.1 := hj
    by_cases hjT : j < T
    · exact htype_outside j (Or.inl hjT)
    · let i' : Fin N := ⟨j - T, by omega⟩
      have hi'_lt : i' < i := Fin.lt_def.mpr (by dsimp [i']; omega)
      have hj_eq : j = T + i'.1 := by dsimp [i']; omega
      have hinside := htype_inside i'
      dsimp only [γ', γ] at hinside
      rw [hj_eq]
      exact hinside.trans (hpre i' hi'_lt)
  · have hinside := htype_inside i
    dsimp only [γ', γ] at hinside
    change rayType hS.inv_eq_self
      (substituteRayWalk (fun n ↦ g * minTypeRay hS hG ζ n) T (T + N) p)
      hγ'.adj_succ (T + i.1) < boundaryTypeMap hS hG ζ (T + i.1)
    rw [hinside]
    exact hi_lt

/-- **Endpoint determination of finite segments** (`main.tex` lines 571–574): if two translated
canonical rays $g_1 \Gamma_{\zeta_1}$ and $g_2 \Gamma_{\zeta_2}$ share the same vertex at times
$T_1, T_2$ and at times $T_1 + N, T_2 + N$, then their edge-types agree on $\{0, \dots, N - 1\}$. -/
theorem boundaryTypeMap_slice_eq_of_endpoints_eq {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {g₁ g₂ : G}
    {ζ₁ ζ₂ : CayleyBoundary hS hG} {T₁ T₂ N : ℕ}
    (hstart : g₁ * minTypeRay hS hG ζ₁ T₁ = g₂ * minTypeRay hS hG ζ₂ T₂)
    (hend : g₁ * minTypeRay hS hG ζ₁ (T₁ + N) = g₂ * minTypeRay hS hG ζ₂ (T₂ + N)) :
    ∀ i < N, boundaryTypeMap hS hG ζ₁ (T₁ + i) = boundaryTypeMap hS hG ζ₂ (T₂ + i) := by
  have h12 : toLex (fun i : Fin N ↦ boundaryTypeMap hS hG ζ₁ (T₁ + i.1)) ≤
      toLex (fun i : Fin N ↦ boundaryTypeMap hS hG ζ₂ (T₂ + i.1)) := by
    let hγ₂ := isCombGeodesicRay_mul_minTypeRay hS hG g₂ ζ₂
    let p : (SimpleGraph.mulCayley S).Walk
        (g₁ * minTypeRay hS hG ζ₁ T₁) (g₁ * minTypeRay hS hG ζ₁ (T₁ + N)) :=
      (hγ₂.walk T₂ N).copy hstart.symm hend.symm
    have hp_geo : p.IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₂.walk_length, hstart, hend,
        hγ₂.dist_of_le (Nat.le_add_right T₂ N), Nat.add_sub_cancel_left]
    have hp_len : p.length = N := by simp [p, hγ₂.walk_length]
    have hle := toLex_slice_boundaryTypeMap_le_walkFinType hS hG g₁ ζ₁ T₁ N p hp_geo hp_len
    have hwalk_eq : walkFinType hS.inv_eq_self p hp_len =
        fun i : Fin N ↦ boundaryTypeMap hS hG ζ₂ (T₂ + i.1) := by
      ext i
      rw [walkFinType_coe_apply, ← rayType_mul_minTypeRay hS hG g₂ ζ₂, rayType_coe_apply]
      simp only [p, Walk.getVert_copy]
      rw [hγ₂.walk_getVert T₂ N (Nat.le_of_lt i.isLt), hγ₂.walk_getVert T₂ N i.isLt, Nat.add_assoc]
    rwa [hwalk_eq] at hle
  have h21 : toLex (fun i : Fin N ↦ boundaryTypeMap hS hG ζ₂ (T₂ + i.1)) ≤
      toLex (fun i : Fin N ↦ boundaryTypeMap hS hG ζ₁ (T₁ + i.1)) := by
    let hγ₁ := isCombGeodesicRay_mul_minTypeRay hS hG g₁ ζ₁
    let q : (SimpleGraph.mulCayley S).Walk
        (g₂ * minTypeRay hS hG ζ₂ T₂) (g₂ * minTypeRay hS hG ζ₂ (T₂ + N)) :=
      (hγ₁.walk T₁ N).copy hstart hend
    have hq_geo : q.IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₁.walk_length, ← hstart, ← hend,
        hγ₁.dist_of_le (Nat.le_add_right T₁ N), Nat.add_sub_cancel_left]
    have hq_len : q.length = N := by simp [q, hγ₁.walk_length]
    have hle := toLex_slice_boundaryTypeMap_le_walkFinType hS hG g₂ ζ₂ T₂ N q hq_geo hq_len
    have hwalk_eq : walkFinType hS.inv_eq_self q hq_len =
        fun i : Fin N ↦ boundaryTypeMap hS hG ζ₁ (T₁ + i.1) := by
      ext i
      rw [walkFinType_coe_apply, ← rayType_mul_minTypeRay hS hG g₁ ζ₁, rayType_coe_apply]
      simp only [q, Walk.getVert_copy]
      rw [hγ₁.walk_getVert T₁ N (Nat.le_of_lt i.isLt), hγ₁.walk_getVert T₁ N i.isLt, Nat.add_assoc]
    rwa [hwalk_eq] at hle
  have heq := toLex_inj.mp (le_antisymm h12 h21)
  intro i hi
  exact congr_fun heq ⟨i, hi⟩

/-- Vertex-level segment coincidence when two translated canonical rays share endpoints at `T₁, T₂`
and `T₁ + N, T₂ + N` (`main.tex` lines 571–574). -/
theorem mul_minTypeRay_segment_eq_of_endpoints_eq {G : Type*} [Group G] {S : Set G} [LinearOrder S]
    (hS : IsFinSymmGen S) (hG : TauCeti.IsWordHyperbolicGroup G) {g₁ g₂ : G}
    {ζ₁ ζ₂ : CayleyBoundary hS hG} {T₁ T₂ N : ℕ}
    (hstart : g₁ * minTypeRay hS hG ζ₁ T₁ = g₂ * minTypeRay hS hG ζ₂ T₂)
    (hend : g₁ * minTypeRay hS hG ζ₁ (T₁ + N) = g₂ * minTypeRay hS hG ζ₂ (T₂ + N)) :
    ∀ i ≤ N, g₁ * minTypeRay hS hG ζ₁ (T₁ + i) = g₂ * minTypeRay hS hG ζ₂ (T₂ + i) := by
  have htyp := boundaryTypeMap_slice_eq_of_endpoints_eq hS hG hstart hend
  intro i hi
  induction i with
  | zero => simpa using hstart
  | succ i ih =>
    have hi_lt : i < N := Nat.lt_of_succ_le hi
    rw [Nat.add_succ, Nat.add_succ, minTypeRay_succ, minTypeRay_succ, ← mul_assoc, ← mul_assoc,
      ih (Nat.le_of_lt hi_lt), htyp i hi_lt]

end BoundaryTypeMap

end Papers.arxiv_2306_02056
