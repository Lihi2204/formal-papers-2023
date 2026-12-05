module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09371.Defs
public import Mathlib.Data.Nat.ModEq

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Necessary Conditions and URD Equivalences for $5$-Star Decompositions of $K_v - I$

This module formalizes the Section 1–2 structural equivalences, perfect-matching invariance,
the divisibility and Chinese Remainder Theorem necessary conditions, and the degenerate
`v = 2, s = 0` boundary counterexamples from Jehyun Lee and Melissa Keranen, *Uniformly
resolvable decompositions of $K_v - I$ into $5$-stars* (`arXiv:2312.09371v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2312_09371.isStarFactorDecomposition_congr`: invariance of
  `IsStarFactorDecomposition` under graph isomorphism.
- `Papers.arxiv_2312_09371.hasKvMinusIDecomp_iff_forall_perfectMatching`,
  `Papers.arxiv_2312_09371.hasKvMinusIDecomp_iff_antipodal`: invariance of `K_v - I`
  star-factor decompositions across all perfect matchings `I` of `K_v` for even `v`.
- `Papers.arxiv_2312_09371.hasKvMinusIDecomp_iff_exists_isK2StarURD`,
  `Papers.arxiv_2312_09371.hasKvMinusIDecomp_iff_exists_isOneFactor`: equivalence between
  decomposing `K_v - I` into `n`-star factors, `(K₂, K_{1,n})-URD(v; 1, s)`, and
  `SimpleGraph.IsOneFactor`.
- `Papers.arxiv_2312_09371.ness_urd_factor_count`,
  `Papers.arxiv_2312_09371.ness_urd_mod_thirty`,
  `Papers.arxiv_2312_09371.ness_kvMinusIDecomp_mod_thirty`: necessary condition
  `v ≡ 12 [MOD 30]` when `1 ≤ s` (equivalently `2 < v` for `K_v - I`), together with the factor
  count relation `5 * s = 3 * (v - 2)`.
- `Papers.arxiv_2312_09371.hasKvMinusIDecomp_zero`,
  `Papers.arxiv_2312_09371.not_hasKvMinusIDecomp_of_odd`,
  `Papers.arxiv_2312_09371.isK2StarURD_two_zero`,
  `Papers.arxiv_2312_09371.urd_counterexample_v2_s0`,
  `Papers.arxiv_2312_09371.kvMinusIDecomp_counterexample_v2`: small boundary cases (`v ≤ 2`),
  odd-order impossibility, and genuine-carrier counterexamples at `v = 2, s = 0`.

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Sections 1–2, lines 103–155,
  including Lemma 2.1 (`\label{ness}`, lines 141–155).

## Formalization Notes

At `v = 2, s = 0`, `K_2` admits a `(K_2, K_{1,5})-URD(2; 1, 0)` (one `1`-factor `I = K_2` and
`0` `5`-star factors decomposing `K_2 - I = ⊥`, matching `main.tex:113`), while `2 ≢ 12 (mod 30)`.
Note that `main.tex:147` explicitly writes `"if s ≥ 1"` inside the proof of Lemma 2.1. The sharp
hypotheses `1 ≤ s` (with `0 < v`) for `(K_2, K_{1,5})-URD(v; 1, s)` and `2 < v` for `K_v - I` are
established here alongside compiling counterexamples at `v = 2, s = 0`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### Graph isomorphism and perfect-matching conjugacy bridges -/

private def mapSubgraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (B : G₁.Subgraph) : G₂.Subgraph where
  verts := {w | e.symm w ∈ B.verts}
  Adj u w := B.Adj (e.symm u) (e.symm w)
  adj_sub {_ _} h := (e.symm.map_adj_iff).mp (B.adj_sub h)
  edge_vert {_ _} h := B.edge_vert h
  symm.symm _ _ h := h.symm

private def mapSubgraphIsoCoe {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (B : G₁.Subgraph) : (mapSubgraphIso e B).coe ≃g B.coe where
  toFun x := ⟨e.symm x.val, x.prop⟩
  invFun y := ⟨e y.val, by simp [mapSubgraphIso, y.prop]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
  map_rel_iff' := Iff.rfl

private theorem mem_edgeSet_mapSubgraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (B : G₁.Subgraph) (x : Sym2 V₂) :
    x ∈ (mapSubgraphIso e B).edgeSet ↔ Sym2.map e.symm x ∈ B.edgeSet := by
  induction x using Sym2.ind with | _ u w => rfl

private theorem isStarFactorDecomposition_imp_of_iso {n : ℕ} {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (h : IsStarFactorDecomposition n G₁) : IsStarFactorDecomposition n G₂ := by
  rw [isStarFactorDecomposition_iff] at h ⊢
  obtain ⟨s, κ, F, hUnif, hDecomp⟩ := h
  rw [isSubgraphDecomposition_iff] at hDecomp
  have hUnif' := fun j ↦ isUniformFactor_iff.mp (hUnif j)
  let rep : ∀ j : Fin s, κ j → V₂ := fun j a ↦
    e ((Classical.choice ((hUnif' j).2.2 a)).symm (.inl ())).val
  have hrep_inj : ∀ j : Fin s, Function.Injective (rep j) := fun j a b hab ↦ by
    by_contra hne
    exact Set.disjoint_left.mp ((hUnif' j).1 hne)
      ((Classical.choice ((hUnif' j).2.2 a)).symm (.inl ())).prop
      (e.injective hab ▸ ((Classical.choice ((hUnif' j).2.2 b)).symm (.inl ())).prop)
  let eqv : ∀ j, κ j ≃ Set.range (rep j) := fun j ↦ Equiv.ofInjective (rep j) (hrep_inj j)
  let F₂ : ∀ j, Set.range (rep j) → G₂.Subgraph :=
    fun j b ↦ mapSubgraphIso e (F j ((eqv j).symm b))
  refine ⟨s, fun j ↦ Set.range (rep j), F₂, fun j ↦ isUniformFactor_iff.mpr ⟨?_, ?_, ?_⟩,
      isSubgraphDecomposition_iff.mpr ⟨?_, ?_⟩⟩
  · intro b₁ b₂ hb
    exact Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ Set.disjoint_left.mp
      ((hUnif' j).1 fun h ↦ hb ((eqv j).symm.injective h)) hw₁ hw₂
  · ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hw : e.symm w ∈ ⋃ a, (F j a).verts := (hUnif' j).2.1.symm ▸ Set.mem_univ _
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hw
    exact ⟨eqv j a, by change e.symm w ∈ (F j ((eqv j).symm (eqv j a))).verts; simpa using ha⟩
  · intro b
    obtain ⟨φ⟩ := (hUnif' j).2.2 ((eqv j).symm b)
    exact ⟨(mapSubgraphIsoCoe e (F j ((eqv j).symm b))).trans φ⟩
  · intro q₁ q₂ hq
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [F₂] at hx₁ hx₂
    rw [mem_edgeSet_mapSubgraphIso] at hx₁ hx₂
    have hq' : (⟨q₁.1, (eqv q₁.1).symm q₁.2⟩ : Σ j, κ j) ≠ ⟨q₂.1, (eqv q₂.1).symm q₂.2⟩ := by
      intro heq
      rcases q₁ with ⟨j₁, b₁⟩; rcases q₂ with ⟨j₂, b₂⟩
      rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hheq⟩
      exact hq (congrArg (Sigma.mk j₁) ((eqv j₁).symm.injective (eq_of_heq hheq)))
    exact Set.disjoint_left.mp (@hDecomp.1 _ _ hq') hx₁ hx₂
  · ext x
    simp only [Set.mem_iUnion, F₂, mem_edgeSet_mapSubgraphIso]
    refine ⟨fun ⟨⟨j, b⟩, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hmem : Sym2.map e.symm x ∈ G₁.edgeSet :=
        hDecomp.2 ▸ Set.mem_iUnion.mpr ⟨⟨j, (eqv j).symm b⟩, hx⟩
      induction x using Sym2.ind with | _ u w => exact (e.symm.map_adj_iff).mp hmem
    · have hmem : Sym2.map e.symm x ∈ G₁.edgeSet := by
        induction x using Sym2.ind with | _ u w => exact (e.symm.map_adj_iff).mpr hx
      obtain ⟨⟨j, a⟩, ha⟩ := Set.mem_iUnion.mp (hDecomp.2.symm ▸ hmem)
      exact ⟨⟨j, eqv j a⟩, by simpa using ha⟩

/-- Graph isomorphisms preserve the existence of a resolvable decomposition into `n`-star
factors. -/
theorem isStarFactorDecomposition_congr {n : ℕ} {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsStarFactorDecomposition n G₁ ↔ IsStarFactorDecomposition n G₂ :=
  ⟨isStarFactorDecomposition_imp_of_iso e, isStarFactorDecomposition_imp_of_iso e.symm⟩

private noncomputable def partnerOfPerfectMatching {V : Type*} {G : SimpleGraph V}
    {I : G.Subgraph} (hI : I.IsPerfectMatching) (x : V) : V :=
  Classical.choose (Subgraph.isPerfectMatching_iff.mp hI x)

private theorem adj_iff_partnerOfPerfectMatching {V : Type*} {G : SimpleGraph V}
    {I : G.Subgraph} (hI : I.IsPerfectMatching) (x y : V) :
    I.Adj x y ↔ y = partnerOfPerfectMatching hI x := by
  have hspec := Classical.choose_spec (Subgraph.isPerfectMatching_iff.mp hI x)
  exact ⟨hspec.2 y, fun hy ↦ hy ▸ hspec.1⟩

private theorem involutive_partnerOfPerfectMatching {V : Type*} {G : SimpleGraph V}
    {I : G.Subgraph} (hI : I.IsPerfectMatching) :
    Function.Involutive (partnerOfPerfectMatching hI) := fun x ↦
  ((adj_iff_partnerOfPerfectMatching hI _ x).mp
    ((adj_iff_partnerOfPerfectMatching hI x _).mpr rfl).symm).symm

private theorem partnerOfPerfectMatching_ne {V : Type*} {G : SimpleGraph V}
    {I : G.Subgraph} (hI : I.IsPerfectMatching) (x : V) :
    partnerOfPerfectMatching hI x ≠ x := fun h ↦ by
  have hadj : I.Adj x (partnerOfPerfectMatching hI x) :=
    (adj_iff_partnerOfPerfectMatching hI x _).mpr rfl
  exact G.ne_of_adj (I.adj_sub (h ▸ hadj)) rfl

private theorem two_mul_card_lt_involution {v : ℕ} (μ : Fin v → Fin v)
    (hinv : Function.Involutive μ) (hne : ∀ x, μ x ≠ x) :
    2 * Fintype.card {x : Fin v // x < μ x} = v := by
  classical
  let S : Finset (Fin v) := Finset.univ.filter (fun x ↦ x < μ x)
  let T : Finset (Fin v) := Finset.univ.filter (fun x ↦ μ x < x)
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun _ hxS hxT ↦
    lt_asymm (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hxT).2
  have hunion : S ∪ T = Finset.univ := by
    ext x
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hne x).symm
  have hcardST : S.card = T.card :=
    Finset.card_bij (fun x _ ↦ μ x)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hinv x] using (Finset.mem_filter.mp hx).2⟩)
      (fun x₁ _ x₂ _ h ↦ by simpa [hinv x₁, hinv x₂] using congrArg μ h)
      (fun y hy ↦ ⟨μ y, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hinv y] using (Finset.mem_filter.mp hy).2⟩, hinv y⟩)
  have hsum : S.card + T.card = v := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hScard : Fintype.card {x : Fin v // x < μ x} = S.card :=
    Fintype.card_of_subtype S fun _ ↦ by simp [S]
  omega

private def conjInvolutionMap {v : ℕ} (μ₁ μ₂ : Fin v → Fin v)
    (hinv₁ : Function.Involutive μ₁) (hne₁ : ∀ x, μ₁ x ≠ x)
    (τ : {x : Fin v // x < μ₁ x} → {y : Fin v // y < μ₂ y}) (x : Fin v) : Fin v :=
  if hx : x < μ₁ x then (τ ⟨x, hx⟩).val
  else μ₂ (τ ⟨μ₁ x, by
    rw [hinv₁ x]
    exact lt_of_le_of_ne (le_of_not_gt hx) (hne₁ x)⟩).val

private theorem conjInvolutionMap_conj {v : ℕ} (μ₁ μ₂ : Fin v → Fin v)
    (hinv₁ : Function.Involutive μ₁) (hne₁ : ∀ x, μ₁ x ≠ x)
    (hinv₂ : Function.Involutive μ₂)
    (τ : {x : Fin v // x < μ₁ x} → {y : Fin v // y < μ₂ y}) (x : Fin v) :
    conjInvolutionMap μ₁ μ₂ hinv₁ hne₁ τ (μ₁ x) =
      μ₂ (conjInvolutionMap μ₁ μ₂ hinv₁ hne₁ τ x) := by
  by_cases hx : x < μ₁ x
  · have hnot : ¬ (μ₁ x < μ₁ (μ₁ x)) := by rw [hinv₁ x]; exact not_lt_of_gt hx
    simp only [conjInvolutionMap, dite_eq_left_of_eq_true (eq_true hx),
      dite_eq_right_of_eq_false (eq_false hnot)]
    exact congrArg (fun p : {x // x < μ₁ x} ↦ μ₂ (τ p).val) (Subtype.ext (hinv₁ x))
  · have hx' : μ₁ x < μ₁ (μ₁ x) := by
      rw [hinv₁ x]; exact lt_of_le_of_ne (le_of_not_gt hx) (hne₁ x)
    simp only [conjInvolutionMap, dite_eq_left_of_eq_true (eq_true hx'),
      dite_eq_right_of_eq_false (eq_false hx)]
    exact (hinv₂ _).symm

private theorem conjInvolutionMap_leftInverse {v : ℕ} (μ₁ μ₂ : Fin v → Fin v)
    (hinv₁ : Function.Involutive μ₁) (hne₁ : ∀ x, μ₁ x ≠ x)
    (hinv₂ : Function.Involutive μ₂) (hne₂ : ∀ x, μ₂ x ≠ x)
    (τ : {x : Fin v // x < μ₁ x} ≃ {y : Fin v // y < μ₂ y}) :
    Function.LeftInverse (conjInvolutionMap μ₂ μ₁ hinv₂ hne₂ τ.symm)
      (conjInvolutionMap μ₁ μ₂ hinv₁ hne₁ τ) := by
  intro x
  by_cases hx : x < μ₁ x
  · have hlt : (τ ⟨x, hx⟩).val < μ₂ (τ ⟨x, hx⟩).val := (τ ⟨x, hx⟩).prop
    simp only [conjInvolutionMap, dite_eq_left_of_eq_true (eq_true hx),
      dite_eq_left_of_eq_true (eq_true hlt)]
    exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
  · have hx' : μ₁ x < μ₁ (μ₁ x) := by
      rw [hinv₁ x]; exact lt_of_le_of_ne (le_of_not_gt hx) (hne₁ x)
    have hlt : (τ ⟨μ₁ x, hx'⟩).val < μ₂ (τ ⟨μ₁ x, hx'⟩).val := (τ ⟨μ₁ x, hx'⟩).prop
    calc conjInvolutionMap μ₂ μ₁ hinv₂ hne₂ τ.symm (conjInvolutionMap μ₁ μ₂ hinv₁ hne₁ τ x)
      _ = conjInvolutionMap μ₂ μ₁ hinv₂ hne₂ τ.symm
            (conjInvolutionMap μ₁ μ₂ hinv₁ hne₁ τ (μ₁ (μ₁ x))) := by rw [hinv₁ x]
      _ = μ₁ (conjInvolutionMap μ₂ μ₁ hinv₂ hne₂ τ.symm
            (conjInvolutionMap μ₁ μ₂ hinv₁ hne₁ τ (μ₁ x))) := by
          rw [conjInvolutionMap_conj μ₁ μ₂ hinv₁ hne₁ hinv₂ τ,
            conjInvolutionMap_conj μ₂ μ₁ hinv₂ hne₂ hinv₁ τ.symm]
      _ = μ₁ (μ₁ x) := by
          congr 1
          simp only [conjInvolutionMap, dite_eq_left_of_eq_true (eq_true hx'),
            dite_eq_left_of_eq_true (eq_true hlt)]
          exact congrArg Subtype.val (τ.symm_apply_apply ⟨μ₁ x, hx'⟩)
      _ = x := hinv₁ x

private noncomputable def sdiffIsoOfPerfectMatchings {v : ℕ}
    {I₁ I₂ : (completeGraph (Fin v)).Subgraph}
    (hI₁ : I₁.IsPerfectMatching) (hI₂ : I₂.IsPerfectMatching) :
    (completeGraph (Fin v) \ I₁.spanningCoe) ≃g (completeGraph (Fin v) \ I₂.spanningCoe) := by
  let μ₁ := partnerOfPerfectMatching hI₁
  let μ₂ := partnerOfPerfectMatching hI₂
  have hinv₁ := involutive_partnerOfPerfectMatching hI₁
  have hne₁ := partnerOfPerfectMatching_ne hI₁
  have hinv₂ := involutive_partnerOfPerfectMatching hI₂
  have hne₂ := partnerOfPerfectMatching_ne hI₂
  have hcard : Fintype.card {x : Fin v // x < μ₁ x} =
      Fintype.card {y : Fin v // y < μ₂ y} := by
    have h₁ := two_mul_card_lt_involution μ₁ hinv₁ hne₁
    have h₂ := two_mul_card_lt_involution μ₂ hinv₂ hne₂
    omega
  let τ := Fintype.equivOfCardEq hcard
  let σ : Fin v ≃ Fin v :=
    ⟨conjInvolutionMap μ₁ μ₂ hinv₁ hne₁ τ, conjInvolutionMap μ₂ μ₁ hinv₂ hne₂ τ.symm,
      conjInvolutionMap_leftInverse μ₁ μ₂ hinv₁ hne₁ hinv₂ hne₂ τ,
      conjInvolutionMap_leftInverse μ₂ μ₁ hinv₂ hne₂ hinv₁ hne₁ τ.symm⟩
  refine { σ with map_rel_iff' := ?_ }
  intro x y
  simp only [sdiff_adj, completeGraph_eq_top, top_adj, ne_eq, Subgraph.spanningCoe_adj,
    adj_iff_partnerOfPerfectMatching hI₁, adj_iff_partnerOfPerfectMatching hI₂]
  change (σ x ≠ σ y ∧ σ y ≠ μ₂ (σ x)) ↔ (x ≠ y ∧ y ≠ μ₁ x)
  have hσ : σ (μ₁ x) = μ₂ (σ x) := conjInvolutionMap_conj μ₁ μ₂ hinv₁ hne₁ hinv₂ τ x
  rw [← hσ, σ.injective.ne_iff, σ.injective.ne_iff]

/-- For even `v`, `K_v - I` admits a resolvable `n`-star factor decomposition for some perfect
matching `I` if and only if it admits one for every perfect matching `I` of `K_v`. -/
theorem hasKvMinusIDecomp_iff_forall_perfectMatching (n v : ℕ) (hEven : Even v) :
    HasKvMinusIDecomp n v ↔
      ∀ I : (completeGraph (Fin v)).Subgraph, I.IsPerfectMatching →
        IsStarFactorDecomposition n (completeGraph (Fin v) \ I.spanningCoe) := by
  rw [hasKvMinusIDecomp_iff]
  exact ⟨fun ⟨_, hI₀, hD⟩ _ hI ↦
      (isStarFactorDecomposition_congr (sdiffIsoOfPerfectMatchings hI₀ hI)).mp hD,
    fun hall ↦ ⟨antipodalSubgraph v, isPerfectMatching_antipodalSubgraph hEven,
      hall (antipodalSubgraph v) (isPerfectMatching_antipodalSubgraph hEven)⟩⟩

/-- For even `v`, `K_v - I` admits a resolvable `n`-star factor decomposition if and only if
removing the canonical antipodal `1`-factor `antipodalSubgraph v` admits one. -/
theorem hasKvMinusIDecomp_iff_antipodal (n v : ℕ) (hEven : Even v) :
    HasKvMinusIDecomp n v ↔
      IsStarFactorDecomposition n (completeGraph (Fin v) \ (antipodalSubgraph v).spanningCoe) := by
  rw [hasKvMinusIDecomp_iff_forall_perfectMatching n v hEven]
  exact ⟨fun hall ↦ hall (antipodalSubgraph v) (isPerfectMatching_antipodalSubgraph hEven),
    fun hant _ hI ↦ (isStarFactorDecomposition_congr
      (sdiffIsoOfPerfectMatchings (isPerfectMatching_antipodalSubgraph hEven) hI)).mp hant⟩

/-! ### Equivalence with `SimpleGraph.IsOneFactor` and `(K₂, K_{1,n})-URD(v; 1, s)` -/

/-- Existence of a resolvable `n`-star factor decomposition of `K_v - I` is equivalent to
existence of a `1`-factor involution `μ` of `K_v` whose complement decomposes into `n`-star
factors. -/
theorem hasKvMinusIDecomp_iff_exists_isOneFactor (n v : ℕ) :
    HasKvMinusIDecomp n v ↔
      ∃ (μ : Fin v → Fin v) (hμ : (completeGraph (Fin v)).IsOneFactor μ),
        IsStarFactorDecomposition n (completeGraph (Fin v) \ hμ.toSimpleGraph) := by
  rw [hasKvMinusIDecomp_iff]
  constructor
  · rintro ⟨I, hI, hDecomp⟩
    let μ := partnerOfPerfectMatching hI
    have hμ : (completeGraph (Fin v)).IsOneFactor μ := SimpleGraph.isOneFactor_iff.mpr
      ⟨involutive_partnerOfPerfectMatching hI,
        fun x ↦ I.adj_sub ((adj_iff_partnerOfPerfectMatching hI x _).mpr rfl)⟩
    have hspan : I.spanningCoe = hμ.toSimpleGraph := by
      ext x y
      rw [Subgraph.spanningCoe_adj, hμ.toSimpleGraph_adj, adj_iff_partnerOfPerfectMatching hI]
      exact eq_comm
    exact ⟨μ, hμ, hspan ▸ hDecomp⟩
  · rintro ⟨μ, hμ, hDecomp⟩
    have hspan : hμ.toSubgraph.spanningCoe = hμ.toSimpleGraph := by
      ext x y
      rw [Subgraph.spanningCoe_adj, hμ.toSubgraph_adj, hμ.toSimpleGraph_adj]
    exact ⟨hμ.toSubgraph, hμ.isPerfectMatching_toSubgraph, hspan.symm ▸ hDecomp⟩

private def liftSubgraph {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (B : G₁.Subgraph) : G₂.Subgraph where
  verts := B.verts
  Adj := B.Adj
  adj_sub h := hle (B.adj_sub h)
  edge_vert h := B.edge_vert h
  symm := B.symm

private def pairSubgraph {v : ℕ} (μ : Fin v → Fin v) (hne : ∀ x, μ x ≠ x)
    (a : {x : Fin v // x < μ x}) : (completeGraph (Fin v)).Subgraph where
  verts := {a.val, μ a.val}
  Adj x y := (x = a.val ∧ y = μ a.val) ∨ (x = μ a.val ∧ y = a.val)
  adj_sub h := h.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ (hne a.val).symm)
    (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hne a.val)
  edge_vert h := h.elim (fun ⟨hx, _⟩ ↦ Or.inl hx) (fun ⟨hx, _⟩ ↦ Or.inr hx)
  symm.symm _ _ h := h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)

private noncomputable def pairSubgraphIsoK2 {v : ℕ} (μ : Fin v → Fin v) (hne : ∀ x, μ x ≠ x)
    (a : {x : Fin v // x < μ x}) : (pairSubgraph μ hne a).coe ≃g completeGraph (Fin 2) := by
  classical
  refine ({
    toFun := fun i : Fin 2 ↦ if i = 0 then ⟨a.val, Or.inl rfl⟩ else ⟨μ a.val, Or.inr rfl⟩
    invFun := fun x ↦ if x.val = a.val then 0 else 1
    left_inv := fun i ↦ by fin_cases i <;> simp [hne a.val]
    right_inv := fun ⟨w, hw⟩ ↦ by rcases hw with rfl | rfl <;> simp [hne a.val]
    map_rel_iff' := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨fun h ↦ absurd (h.elim And.right And.left) (hne a.val).symm, fun h ↦ absurd rfl h⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨fun h ↦ absurd (h.elim And.left And.right) (hne a.val), fun h ↦ absurd rfl h⟩ } :
    completeGraph (Fin 2) ≃g (pairSubgraph μ hne a).coe).symm

private theorem pairSubgraph_eq_of_mem {v : ℕ} {μ : Fin v → Fin v}
    (hinv : Function.Involutive μ) {hne : ∀ x, μ x ≠ x}
    {a b : {x : Fin v // x < μ x}} {z : Fin v}
    (hza : z ∈ (pairSubgraph μ hne a).verts) (hzb : z ∈ (pairSubgraph μ hne b).verts) :
    a = b := by
  apply Subtype.ext
  rcases hza with rfl | rfl <;> rcases hzb with h | h
  · exact h
  · have h₁ := a.prop; rw [h, hinv b.val] at h₁; exact False.elim (lt_asymm h₁ b.prop)
  · have h₂ := b.prop; rw [← h, hinv a.val] at h₂; exact False.elim (lt_asymm a.prop h₂)
  · simpa [hinv a.val, hinv b.val] using congrArg μ h

private theorem fin2_ne_self_sub (i : Fin 2) : i ≠ 1 - i := by fin_cases i <;> decide

private theorem fin2_eq_sub_of_ne (i k : Fin 2) (h : i ≠ k) : k = 1 - i := by
  fin_cases i <;> fin_cases k <;> first | rfl | exact absurd rfl h

/-- Decomposing `K_v - I` into `n`-star factors for a perfect matching `I` of `K_v` is equivalent
to the existence of a `(K₂, K_{1,n})-URD(v; 1, s)` for some `s : ℕ`. -/
theorem hasKvMinusIDecomp_iff_exists_isK2StarURD (n v : ℕ) :
    HasKvMinusIDecomp n v ↔ ∃ s, IsK2StarURD v n 1 s := by
  rw [hasKvMinusIDecomp_iff]
  constructor
  · rintro ⟨I, hI, hDecomp⟩
    obtain ⟨s, κ₂, F₂', hUnif₂', hDecomp'⟩ := isStarFactorDecomposition_iff.mp hDecomp
    rw [isSubgraphDecomposition_iff] at hDecomp'
    let μ := partnerOfPerfectMatching hI
    have hinv : Function.Involutive μ := involutive_partnerOfPerfectMatching hI
    have hne : ∀ x, μ x ≠ x := partnerOfPerfectMatching_ne hI
    let F₁ : ∀ _ : Fin 1, {x : Fin v // x < μ x} → (completeGraph (Fin v)).Subgraph :=
      fun _ a ↦ pairSubgraph μ hne a
    let F₂ : ∀ j, κ₂ j → (completeGraph (Fin v)).Subgraph :=
      fun j b ↦ liftSubgraph sdiff_le (F₂' j b)
    have hF₁_edge : ∀ (a : {x : Fin v // x < μ x}) (e : Sym2 (Fin v)),
        e ∈ (pairSubgraph μ hne a).edgeSet → e ∈ I.edgeSet := by
      intro a e he
      induction e using Sym2.ind with
      | _ x y =>
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (adj_iff_partnerOfPerfectMatching hI a.val (μ a.val)).mpr rfl
        · exact ((adj_iff_partnerOfPerfectMatching hI a.val (μ a.val)).mpr rfl).symm
    have hI_edge : ∀ e ∈ I.edgeSet, ∃ a : {x : Fin v // x < μ x},
        e ∈ (pairSubgraph μ hne a).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hy : y = μ x := (adj_iff_partnerOfPerfectMatching hI x y).mp he
        subst hy
        rcases lt_or_gt_of_ne (hne x).symm with hlt | hgt
        · exact ⟨⟨x, hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨μ x, by rw [hinv x]; exact hgt⟩, Or.inr ⟨(hinv x).symm, rfl⟩⟩
    refine ⟨s, isK2StarURD_iff.mpr ?_⟩
    rw [isUniformlyResolvableDecomp_def]
    refine ⟨fun _ ↦ {x : Fin v // x < μ x}, F₁, κ₂, F₂, ?_, ?_,
        isSubgraphDecomposition_iff.mpr ⟨?_, ?_⟩⟩
    · intro _
      refine isUniformFactor_iff.mpr ⟨?_, ?_, fun a ↦ ⟨pairSubgraphIsoK2 μ hne a⟩⟩
      · intro a b hab
        exact Set.disjoint_left.mpr fun _ hza hzb ↦ hab (pairSubgraph_eq_of_mem hinv hza hzb)
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases lt_or_gt_of_ne (hne x).symm with hlt | hgt
        · exact ⟨⟨x, hlt⟩, Or.inl rfl⟩
        · exact ⟨⟨μ x, by rw [hinv x]; exact hgt⟩, Or.inr (hinv x).symm⟩
    · intro j
      rw [isUniformFactor_iff]
      dsimp only [F₂, liftSubgraph]
      exact isUniformFactor_iff.mp (hUnif₂' j)
    · intro x₁ x₂ hx
      rw [Set.disjoint_left]
      intro e he₁ he₂
      rcases x₁ with ⟨i₁, a₁⟩ | q₁ <;> rcases x₂ with ⟨i₂, a₂⟩ | q₂
      · cases Subsingleton.elim i₁ i₂
        have ha : a₁ ≠ a₂ := fun h ↦ hx (by subst h; rfl)
        induction e using Sym2.ind with
        | _ u _ =>
          exact ha (pairSubgraph_eq_of_mem hinv
            ((pairSubgraph μ hne a₁).edge_vert he₁) ((pairSubgraph μ hne a₂).edge_vert he₂))
      · have heSdiff : e ∈ (completeGraph (Fin v) \ I.spanningCoe).edgeSet :=
          hDecomp'.2 ▸ Set.mem_iUnion.mpr ⟨q₂, he₂⟩
        induction e using Sym2.ind with | _ u w => exact heSdiff.2 (hF₁_edge a₁ _ he₁)
      · have heSdiff : e ∈ (completeGraph (Fin v) \ I.spanningCoe).edgeSet :=
          hDecomp'.2 ▸ Set.mem_iUnion.mpr ⟨q₁, he₁⟩
        induction e using Sym2.ind with | _ u w => exact heSdiff.2 (hF₁_edge a₂ _ he₂)
      · exact Set.disjoint_left.mp (@hDecomp'.1 _ _ (fun h ↦ hx (congrArg Sum.inr h))) he₁ he₂
    · ext e
      simp only [Set.mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
      refine ⟨fun h ↦ h.elim (fun ⟨_, hp⟩ ↦ Subgraph.edgeSet_subset _ hp)
          (fun ⟨_, hq⟩ ↦ Subgraph.edgeSet_subset _ hq), fun he ↦ ?_⟩
      by_cases heI : e ∈ I.edgeSet
      · obtain ⟨a, ha⟩ := hI_edge e heI
        exact Or.inl ⟨⟨0, a⟩, ha⟩
      · have heSdiff : e ∈ (completeGraph (Fin v) \ I.spanningCoe).edgeSet := by
          induction e using Sym2.ind with | _ u w => exact ⟨he, heI⟩
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hDecomp'.2.symm ▸ heSdiff)
        exact Or.inr ⟨q, hq⟩
  · rintro ⟨s, hURD⟩
    have hURD' := isK2StarURD_iff.mp hURD
    rw [isUniformlyResolvableDecomp_def] at hURD'
    obtain ⟨κ₁, F₁, κ₂, F₂, hUnif₁, hUnif₂, hDecomp⟩ := hURD'
    rw [isSubgraphDecomposition_iff] at hDecomp
    have hF₁ := isUniformFactor_iff.mp (hUnif₁ 0)
    let I : (completeGraph (Fin v)).Subgraph := {
      verts := Set.univ
      Adj := fun x y ↦ ∃ a : κ₁ 0, (F₁ 0 a).Adj x y
      adj_sub := fun ⟨a, h⟩ ↦ (F₁ 0 a).adj_sub h
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨a, h⟩ ↦ ⟨a, h.symm⟩⟩ }
    have hI : I.IsPerfectMatching := by
      rw [Subgraph.isPerfectMatching_iff]
      intro x
      obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (hF₁.2.1.symm ▸ Set.mem_univ x)
      have hadj_iff : ∀ y, I.Adj x y ↔ (F₁ 0 a).Adj x y := fun y ↦
        ⟨fun ⟨b, hb⟩ ↦ by
          by_cases hba : b = a
          · exact hba ▸ hb
          · exact False.elim (Set.disjoint_left.mp (hF₁.1 hba) ((F₁ 0 b).edge_vert hb) hxa),
          fun h ↦ ⟨a, h⟩⟩
      obtain ⟨φ⟩ := hF₁.2.2 a
      let i : Fin 2 := φ ⟨x, hxa⟩
      let j : Fin 2 := 1 - i
      let ySub : (F₁ 0 a).verts := φ.symm j
      refine ⟨ySub.val, ?_, ?_⟩
      · dsimp only
        rw [hadj_iff]
        have hadjCoe : (F₁ 0 a).coe.Adj (φ.symm i) (φ.symm j) :=
          (φ.symm.map_adj_iff).mpr (show (completeGraph (Fin 2)).Adj i j from fin2_ne_self_sub i)
        rwa [φ.symm_apply_apply ⟨x, hxa⟩] at hadjCoe
      · intro z hz
        rw [hadj_iff] at hz
        have hza : z ∈ (F₁ 0 a).verts := (F₁ 0 a).edge_vert hz.symm
        have hadjK2 : (completeGraph (Fin 2)).Adj i (φ ⟨z, hza⟩) := (φ.map_adj_iff).mpr hz
        have hSub : (⟨z, hza⟩ : (F₁ 0 a).verts) = ySub :=
          φ.injective ((fin2_eq_sub_of_ne i (φ ⟨z, hza⟩) hadjK2).trans (φ.apply_symm_apply j).symm)
        exact congrArg Subtype.val hSub
    let F₂' : ∀ j, κ₂ j → (completeGraph (Fin v) \ I.spanningCoe).Subgraph := fun j b ↦ {
      verts := (F₂ j b).verts
      Adj := (F₂ j b).Adj
      adj_sub := fun {u w} hadj ↦ ⟨(F₂ j b).adj_sub hadj, fun ⟨a, ha⟩ ↦
        Set.disjoint_left.mp (@hDecomp.1 (Sum.inl ⟨0, a⟩) (Sum.inr ⟨j, b⟩) Sum.inl_ne_inr)
          (show s(u, w) ∈ (F₁ 0 a).edgeSet from ha) (show s(u, w) ∈ (F₂ j b).edgeSet from hadj)⟩
      edge_vert := (F₂ j b).edge_vert
      symm := (F₂ j b).symm }
    refine ⟨I, hI, isStarFactorDecomposition_iff.mpr ⟨s, κ₂, F₂', ?_,
      isSubgraphDecomposition_iff.mpr ⟨?_, ?_⟩⟩⟩
    · intro j
      rw [isUniformFactor_iff]
      dsimp only [F₂']
      exact isUniformFactor_iff.mp (hUnif₂ j)
    · intro q₁ q₂ hq
      exact @hDecomp.1 _ _ (Sum.inr_injective.ne hq)
    · ext e
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨q, hq⟩ ↦ Subgraph.edgeSet_subset (F₂' q.1 q.2) hq, fun he ↦ ?_⟩
      have heK : e ∈ (completeGraph (Fin v)).edgeSet := by
        induction e using Sym2.ind with | _ u w => exact he.1
      rcases Set.mem_iUnion.mp (hDecomp.2.symm ▸ heK) with ⟨⟨i, a⟩ | q, hmem⟩
      · fin_cases i
        exfalso
        induction e using Sym2.ind with | _ u w => exact he.2 ⟨a, hmem⟩
      · exact ⟨q, hmem⟩

/-! ### Divisibility, edge counting, and necessary conditions -/

private theorem card_verts_and_edges_of_isUniformFactor {v : ℕ} {W κ : Type*} [Fintype W]
    {H : SimpleGraph W} (hW : Nonempty W)
    {B : κ → (completeGraph (Fin v)).Subgraph}
    (hB : IsUniformFactor (completeGraph (Fin v)) H B) :
    ∃ m : ℕ, v = m * Fintype.card W ∧
      Set.ncard (⋃ a, (B a).edgeSet) = m * Set.ncard H.edgeSet := by
  classical
  obtain ⟨hDisj, hUniv, hIso⟩ := isUniformFactor_iff.mp hB
  let φ : ∀ a, (B a).coe ≃g H := fun a ↦ Classical.choice (hIso a)
  let Φ : κ × W → Fin v := fun p ↦ ((φ p.1).symm p.2).val
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ hEq
      have hv₁ : Φ (a₁, w₁) ∈ (B a₁).verts := ((φ a₁).symm w₁).prop
      have hv₂ : Φ (a₂, w₂) ∈ (B a₂).verts := ((φ a₂).symm w₂).prop
      have ha : a₁ = a₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj hne) hv₁ (hEq.symm ▸ hv₂)
      subst ha
      exact Prod.ext rfl ((φ a₁).symm.injective (Subtype.ext hEq))
    · obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (hUniv.symm ▸ Set.mem_univ x)
      exact ⟨(a, φ a ⟨x, hxa⟩), congrArg Subtype.val ((φ a).symm_apply_apply ⟨x, hxa⟩)⟩
  obtain ⟨w₀⟩ := hW
  let _ : Fintype κ := Fintype.ofInjective (fun a : κ ↦ Φ (a, w₀)) fun a₁ a₂ h ↦
    congrArg Prod.fst (hΦ_bij.1 (a₁ := (a₁, w₀)) (a₂ := (a₂, w₀)) h)
  have hv_card : v = Fintype.card κ * Fintype.card W :=
    (Fintype.card_fin v).symm.trans
      ((Fintype.card_congr (Equiv.ofBijective Φ hΦ_bij)).symm.trans (Fintype.card_prod κ W))
  let E : Set (Sym2 (Fin v)) := ⋃ a, (B a).edgeSet
  let Ψ : κ × H.edgeSet → E := fun p ↦
    ⟨Sym2.map (fun w ↦ Φ (p.1, w)) p.2.val, by
      rcases p with ⟨a, ⟨e, he⟩⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      induction e using Sym2.ind with | _ w₁ w₂ => exact ((φ a).symm.map_adj_iff).mpr he⟩
  have hΨ_bij : Function.Bijective Ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, ⟨e₁, _⟩⟩ ⟨a₂, ⟨e₂, _⟩⟩ hEq
      have hSym : Sym2.map (fun w ↦ Φ (a₁, w)) e₁ = Sym2.map (fun w ↦ Φ (a₂, w)) e₂ :=
        congrArg Subtype.val hEq
      induction e₁ using Sym2.ind with
      | _ u₁ w₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ w₂ =>
          rcases Sym2.eq_iff.mp hSym with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · cases hΦ_bij.1 h₁; cases hΦ_bij.1 h₂; rfl
          · rcases Prod.mk.inj (hΦ_bij.1 h₁) with ⟨rfl, rfl⟩
            rcases Prod.mk.inj (hΦ_bij.1 h₂) with ⟨_, rfl⟩
            exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)
    · rintro ⟨e, he⟩
      obtain ⟨a, hea⟩ := Set.mem_iUnion.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hx : x ∈ (B a).verts := (B a).edge_vert hea
        have hy : y ∈ (B a).verts := (B a).edge_vert hea.symm
        have heH : s(φ a ⟨x, hx⟩, φ a ⟨y, hy⟩) ∈ H.edgeSet := (φ a).map_adj_iff.mpr hea
        refine ⟨(a, ⟨s(φ a ⟨x, hx⟩, φ a ⟨y, hy⟩), heH⟩), Subtype.ext ?_⟩
        change s(Φ (a, φ a ⟨x, hx⟩), Φ (a, φ a ⟨y, hy⟩)) = s(x, y)
        have hx' : Φ (a, φ a ⟨x, hx⟩) = x :=
          congrArg Subtype.val ((φ a).symm_apply_apply ⟨x, hx⟩)
        have hy' : Φ (a, φ a ⟨y, hy⟩) = y :=
          congrArg Subtype.val ((φ a).symm_apply_apply ⟨y, hy⟩)
        rw [hx', hy']
  have hE_card : Set.ncard E = Fintype.card κ * Set.ncard H.edgeSet := by
    rw [← Nat.card_coe_set_eq E, ← Nat.card_coe_set_eq H.edgeSet,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Fintype.card_congr (Equiv.ofBijective Ψ hΨ_bij), Fintype.card_prod]
  exact ⟨Fintype.card κ, hv_card, hE_card⟩

private theorem ncard_edgeSet_completeGraph (v : ℕ) :
    Set.ncard (completeGraph (Fin v)).edgeSet = v.choose 2 := by
  classical
  rw [completeGraph_eq_top, ← coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private theorem ncard_edgeSet_starModel_five :
    Set.ncard (starModel 5).edgeSet = 5 := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let f : Fin 5 → (starModel 5).edgeSet := fun k ↦ ⟨s(.inl (), .inr k), Or.inl ⟨rfl, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨-, h⟩ | ⟨h, -⟩
      · exact Sum.inr.inj h
      · exact absurd h Sum.inl_ne_inr
    · induction e using Sym2.ind with
      | _ x y =>
        rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · cases x with
          | inl u => cases u; cases y with | inl _ => cases hy | inr k => exact ⟨k, rfl⟩
          | inr _ => cases hx
        · cases y with
          | inl u =>
            cases u
            cases x with
            | inl _ => cases hx
            | inr k => exact ⟨k, Subtype.ext Sym2.eq_swap.symm⟩
          | inr _ => cases hy
  simpa using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

private theorem ncard_iUnion_fin {α : Type*} [Finite α] :
    ∀ {s : ℕ} (E : Fin s → Set α), Pairwise (fun i j ↦ Disjoint (E i) (E j)) →
      Set.ncard (⋃ i, E i) = ∑ i, Set.ncard (E i)
  | 0, _, _ => by simp
  | s + 1, E, hDisj => by
    have hunion : (⋃ i : Fin (s + 1), E i) = E 0 ∪ ⋃ j : Fin s, E j.succ := by
      ext; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    have hdisj0 : Disjoint (E 0) (⋃ j : Fin s, E j.succ) :=
      Set.disjoint_iUnion_right.mpr fun j ↦ hDisj (Fin.succ_ne_zero j).symm
    have hdisjSucc : Pairwise (fun i j : Fin s ↦ Disjoint (E i.succ) (E j.succ)) :=
      fun _ _ hij ↦ hDisj ((Fin.succ_injective s).ne hij)
    rw [hunion, Set.ncard_union_eq hdisj0, ncard_iUnion_fin (fun j : Fin s ↦ E j.succ) hdisjSucc,
      Fin.sum_univ_succ]

/-- For every `0 < v`, a `(K₂, K_{1,5})-URD(v; 1, s)` forces `v` to be even and the `5`-star
factor count `s` to satisfy `5 * s = 3 * (v - 2)`. -/
theorem ness_urd_factor_count {v s : ℕ} (hv : 0 < v) (h : IsK2StarURD v 5 1 s) :
    Even v ∧ 5 * s = 3 * (v - 2) := by
  classical
  have h' := isK2StarURD_iff.mp h
  rw [isUniformlyResolvableDecomp_def] at h'
  obtain ⟨κ₁, F₁, κ₂, F₂, hUnif₁, hUnif₂, hDecomp⟩ := h'
  rw [isSubgraphDecomposition_iff] at hDecomp
  obtain ⟨m₁, hm₁_v, hm₁_e⟩ := card_verts_and_edges_of_isUniformFactor ⟨(0 : Fin 2)⟩ (hUnif₁ 0)
  rw [Fintype.card_fin] at hm₁_v
  rw [ncard_edgeSet_completeGraph 2, show (2 : ℕ).choose 2 = 1 by decide, mul_one] at hm₁_e
  have hEven : Even v := ⟨m₁, by omega⟩
  let E₁ : Set (Sym2 (Fin v)) := ⋃ a : κ₁ 0, (F₁ 0 a).edgeSet
  let E₂ : Fin s → Set (Sym2 (Fin v)) := fun j ↦ ⋃ b : κ₂ j, (F₂ j b).edgeSet
  have hDisjE₁E₂ : Disjoint E₁ (⋃ j, E₂ j) := Set.disjoint_left.mpr fun _ he₁ he₂ ↦ by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp he₁
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he₂
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hj
    exact Set.disjoint_left.mp (@hDecomp.1 (Sum.inl ⟨0, a⟩) (Sum.inr ⟨j, b⟩) Sum.inl_ne_inr) ha hb
  have hDisjE₂ : Pairwise (fun j₁ j₂ : Fin s ↦ Disjoint (E₂ j₁) (E₂ j₂)) := fun j₁ j₂ hj ↦
    Set.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      obtain ⟨b₁, hb₁⟩ := Set.mem_iUnion.mp he₁
      obtain ⟨b₂, hb₂⟩ := Set.mem_iUnion.mp he₂
      exact Set.disjoint_left.mp (@hDecomp.1 (Sum.inr ⟨j₁, b₁⟩) (Sum.inr ⟨j₂, b₂⟩) fun heq ↦
        hj (congrArg Sigma.fst (Sum.inr.inj heq))) hb₁ hb₂
  have hUnionEq : E₁ ∪ (⋃ j, E₂ j) = (completeGraph (Fin v)).edgeSet := by
    rw [← hDecomp.2]; ext
    simp only [E₁, E₂, Set.mem_union, Set.mem_iUnion, Sum.exists, Sigma.exists, Fin.exists_fin_one,
      Sum.elim_inl, Sum.elim_inr]
  have hCardTot : v * (v - 1) / 2 = m₁ + ∑ j : Fin s, Set.ncard (E₂ j) := by
    rw [← Nat.choose_two_right, ← ncard_edgeSet_completeGraph, ← hUnionEq,
      Set.ncard_union_eq hDisjE₁E₂, hm₁_e, ncard_iUnion_fin E₂ hDisjE₂]
  have h2tot : 2 * (m₁ + ∑ j : Fin s, Set.ncard (E₂ j)) = v * (v - 1) := by
    rw [← hCardTot, hm₁_v, Nat.mul_right_comm m₁ 2 (m₁ * 2 - 1),
      Nat.mul_div_cancel _ (by decide), ← Nat.mul_assoc, Nat.mul_comm 2 m₁, Nat.mul_assoc,
      Nat.mul_comm 2 (m₁ * 2 - 1), ← Nat.mul_assoc]
  refine ⟨hEven, ?_⟩
  cases s with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h2tot
    rw [hm₁_v] at h2tot
    have hm₁_one : m₁ = 1 := by
      rcases m₁ with _ | _ | k
      · omega
      · rfl
      · exact absurd h2tot (ne_of_lt (lt_of_lt_of_le (b := ((k + 2) * 2) * 3)
          (by omega) (Nat.mul_le_mul_left _ (by omega))))
    omega
  | succ s' =>
    have hcardStar : Fintype.card (Unit ⊕ Fin 5) = 6 := by decide
    obtain ⟨g, hg_v, _⟩ := card_verts_and_edges_of_isUniformFactor ⟨.inl ()⟩ (hUnif₂ 0)
    rw [hcardStar] at hg_v
    have hE₂_each : ∀ j : Fin (s' + 1), Set.ncard (E₂ j) = g * 5 := fun j ↦ by
      obtain ⟨gj, hgj_v, hgj_e⟩ := card_verts_and_edges_of_isUniformFactor ⟨.inl ()⟩ (hUnif₂ j)
      rw [hcardStar] at hgj_v; rw [ncard_edgeSet_starModel_five] at hgj_e
      exact (show gj = g by omega) ▸ hgj_e
    rw [show (∑ j : Fin (s' + 1), Set.ncard (E₂ j)) = (s' + 1) * (g * 5) by simp [hE₂_each]]
      at h2tot
    have hg_pos : 0 < g := by omega
    have hEqEdge : 2 * (3 * g + (s' + 1) * (g * 5)) = (g * 6) * (g * 6 - 1) := by
      rw [show 3 * g = m₁ by omega, h2tot, hg_v]
    have hLhs : 2 * (3 * g + (s' + 1) * (g * 5)) = g * (6 + (s' + 1) * 10) := by
      rw [Nat.mul_add, show 2 * (3 * g) = g * 6 by omega, Nat.mul_left_comm (s' + 1) g 5,
        ← Nat.mul_left_comm g 2, show 2 * ((s' + 1) * 5) = (s' + 1) * 10 by omega, ← Nat.mul_add]
    have hCancel : 6 + (s' + 1) * 10 = 6 * (g * 6 - 1) :=
      Nat.eq_of_mul_eq_mul_left hg_pos (hLhs.symm.trans (hEqEdge.trans (Nat.mul_assoc _ _ _)))
    omega

/-- If a `(K₂, K_{1,5})-URD(v; 1, s)` exists with `0 < v` and `1 ≤ s`, then `v ≡ 12 [MOD 30]`. -/
theorem ness_urd_mod_thirty {v s : ℕ} (hv : 0 < v) (hs : 1 ≤ s) (h : IsK2StarURD v 5 1 s) :
    v ≡ 12 [MOD 30] := by
  have hfc := ness_urd_factor_count hv h
  have h' := isK2StarURD_iff.mp h
  rw [isUniformlyResolvableDecomp_def] at h'
  obtain ⟨_, _, _, F₂, _, hUnif₂, _⟩ := h'
  obtain ⟨g, hg_v, _⟩ := card_verts_and_edges_of_isUniformFactor ⟨.inl ()⟩ (hUnif₂ ⟨0, hs⟩)
  rw [show Fintype.card (Unit ⊕ Fin 5) = 6 by decide] at hg_v
  rw [Nat.ModEq]; omega

/-- If `2 < v` and `K_v - I` admits a resolvable decomposition into `5`-star factors, then
`v ≡ 12 [MOD 30]`. -/
theorem ness_kvMinusIDecomp_mod_thirty {v : ℕ} (hv : 2 < v) (h : HasKvMinusIDecomp 5 v) :
    v ≡ 12 [MOD 30] := by
  obtain ⟨s, hURD⟩ := (hasKvMinusIDecomp_iff_exists_isK2StarURD 5 v).mp h
  have hv0 : 0 < v := by omega
  have hfc := ness_urd_factor_count hv0 hURD
  exact ness_urd_mod_thirty hv0 (by omega) hURD

/-! ### Degenerate small cases (`v ≤ 2`), odd `v`, and `v = 2, s = 0` counterexamples -/

/-- The empty graph `K_0` admits a vacuous perfect matching and `n`-star factor decomposition. -/
theorem hasKvMinusIDecomp_zero (n : ℕ) : HasKvMinusIDecomp n 0 := by
  rw [hasKvMinusIDecomp_iff]
  refine ⟨antipodalSubgraph 0, isPerfectMatching_antipodalSubgraph ⟨0, rfl⟩,
    isStarFactorDecomposition_iff.mpr ⟨0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      isSubgraphDecomposition_iff.mpr ⟨fun q ↦ q.1.elim0, ?_⟩⟩⟩
  ext e
  induction e using Sym2.ind with | _ u _ => exact u.elim0

/-- For odd `v`, `K_v` has no perfect matching, so `HasKvMinusIDecomp n v` never holds. -/
theorem not_hasKvMinusIDecomp_of_odd (n : ℕ) {v : ℕ} (hodd : Odd v) :
    ¬ HasKvMinusIDecomp n v := by
  rw [hasKvMinusIDecomp_iff]
  rintro ⟨I, hI, -⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (by simpa using hI.even_card)

/-- At `v = 2, s = 0`, `K_2` admits a `(K₂, K_{1,n})-URD(2; 1, 0)` consisting of one `K₂`-factor
and zero `n`-star factors. -/
theorem isK2StarURD_two_zero (n : ℕ) : IsK2StarURD 2 n 1 0 := by
  rw [isK2StarURD_iff, isUniformlyResolvableDecomp_def]
  let topIsoK2 : ((⊤ : (completeGraph (Fin 2)).Subgraph).coe ≃g completeGraph (Fin 2)) :=
    { toFun := fun x ↦ x.val
      invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; simp }
  refine ⟨fun _ ↦ Unit, fun _ _ ↦ ⊤, Fin.elim0, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0,
    isSubgraphDecomposition_iff.mpr ⟨?_, ?_⟩⟩
  · intro _
    exact isUniformFactor_iff.mpr
      ⟨fun a b hab ↦ False.elim (hab (Subsingleton.elim a b)), by ext; simp, fun _ ↦ ⟨topIsoK2⟩⟩
  · rintro (⟨i₁, u₁⟩ | q₁) (⟨i₂, u₂⟩ | q₂) hne
    · exact False.elim (hne (congrArg Sum.inl
        (Sigma.ext (Subsingleton.elim i₁ i₂) (heq_of_eq (Subsingleton.elim u₁ u₂)))))
    · exact q₂.1.elim0
    · exact q₁.1.elim0
    · exact q₁.1.elim0
  · ext e
    simp only [Set.mem_iUnion, Sum.exists, Sigma.exists, Fin.exists_fin_one, Sum.elim_inl,
      Sum.elim_inr, Subgraph.edgeSet_top]
    exact ⟨fun h ↦ h.elim (fun ⟨_, he⟩ ↦ he) (fun ⟨j, _⟩ ↦ j.elim0), fun he ↦ Or.inl ⟨(), he⟩⟩

/-- Genuine-carrier counterexample at `v = 2, s = 0`: `K_2` admits a `(K₂, K_{1,5})-URD(2; 1, 0)`
even though `2 ≢ 12 [MOD 30]`. -/
theorem urd_counterexample_v2_s0 : IsK2StarURD 2 5 1 0 ∧ ¬ (2 ≡ 12 [MOD 30]) :=
  ⟨isK2StarURD_two_zero 5, by decide⟩

/-- Genuine-carrier counterexample at `v = 2`: `K_2 - I = ⊥` admits a resolvable `5`-star factor
decomposition (`0` factors) even though `2 ≢ 12 [MOD 30]`. -/
theorem kvMinusIDecomp_counterexample_v2 : HasKvMinusIDecomp 5 2 ∧ ¬ (2 ≡ 12 [MOD 30]) :=
  ⟨(hasKvMinusIDecomp_iff_exists_isK2StarURD 5 2).mpr ⟨0, isK2StarURD_two_zero 5⟩, by decide⟩

end Papers.arxiv_2312_09371
