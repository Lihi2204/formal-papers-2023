module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.StabilityRanks
public import Papers.arxiv_2309_00991.SteinerInvariants
public import Papers.arxiv_2309_00991.MorleyRank
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.PseudofiniteCountingNVar
public import Papers.arxiv_2309_00991.PseudofiniteDimensionBounds

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_00991.AcyclicGraphs
import Papers.arxiv_2309_00991.DistLangBridge
import Papers.arxiv_2309_00991.Measurability
import Papers.arxiv_2309_00991.OneVarDimension

/-!
# Pseudofinite Dimensions and Morley Rank in Arbitrary Arity (`arXiv:2309.00991v1`, §6)

Formalization of Section 6 (Theorem 6.2 in arbitrary arity $k \in \mathbb{N}$, exact-equality
regimes, literal $k \ge 2$ counterexample, and joint high-girth regular witnesses) of
Darío García & Melissa Robles, *"Pseudofiniteness and measurability of the everywhere infinite
forest"*, *J. Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`),
verified under standard Lean axioms.

## Main declarations

* `thm_6_2_sandwich_dist`, `thm_6_2_sandwich_graph`: general-$k$ Theorem 6.2 sandwich
  $\omega \cdot m \le \mathrm{RM}(X) \le (\omega \cdot m) \oplus n < \omega \cdot (m + 1)$,
  uniquely pinning down the leading `t₁`-exponent `m` from $\mathrm{RM}(X)$.
* `exists_generic_tuple_sandwich_dist`, `exists_generic_tuple_sandwich_graph`: generic tuple
  realization attaining $\mathrm{SU}(\bar{b} / \bar{a}) = \mathrm{RM}(\bar{b} / \bar{a}) =
  \mathrm{RM}(X)$ within the sandwich interval.
* `thm_6_2_of_fst_eq_zero_dist`, `thm_6_2_of_fst_eq_zero_graph`: exact equality
  $\mathrm{RM}(X) = n$ whenever `m = 0` (`(leadingPairDeg p).1 = 0`), for all $k \in \mathbb{N}$.
* `thm_6_2_of_distinct_nonConnComponents_dist`, `thm_6_2_of_distinct_nonConnComponents_graph`:
  exact equality $\mathrm{RM}(X) = (\omega \cdot m) \oplus n$ whenever coordinates outside
  $\mathrm{conn}(\bar{a})$ lie in pairwise disconnected components.
* `thm_6_2_of_k_le_one_dist`, `thm_6_2_of_k_le_one_graph`: exact equality for $k \le 1$.
* `counterexample_thm_6_2_literal`: refutation of literal Theorem 6.2 for $k = 2$, exhibiting two
  definable subsets $X_1, X_2 \subseteq M^2$ in a concrete forest ultraproduct with identical
  counting polynomial $t_1 t_2$ (`pairDegToOrdinal (1, 1) = ω + 1`), yet
  $\mathrm{RM}(X_1) = \omega \neq \omega + 1 = \mathrm{RM}(X_2)$.
* `thm_6_2_joint_nonvacuity_witness`: joint instantiation of all §6 regimes on the concrete
  high-girth regular family `(k + 2)`-regular of girth `≥ 3(k + 2)`.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §6 (`L1245–1288`), Theorem 6.2.

## Formalization notes

* **Theorem 6.2 (`L1256–1288`)**: literal equality $\mathrm{RM}(X) = (\omega \cdot m) \oplus n$
  fails for $k \ge 2$ (`counterexample_thm_6_2_literal`), because the inductive proof at `L1278`
  invokes the uncorrected Theorem 3.13 without tracking whether $c_i$ merges into a component of
  $\bar{b}_i$ already outside $\mathrm{conn}(\bar{a})$ (e.g., $D_1(x_0, x_1)$ has polynomial
  $t_1 t_2$ and rank $\omega < \omega + 1$, whereas $D_1(x_1, a)$ has the same polynomial
  $t_1 t_2$ and rank $\omega + 1$). What holds for all $k$ is the sandwich
  $\omega \cdot m \le \mathrm{RM}(X) \le (\omega \cdot m) \oplus n$ (`thm_6_2_sandwich_graph`),
  with exact equality recovered whenever $k \le 1$, $m = 0$, or coordinates outside
  $\mathrm{conn}(\bar{a})$ occupy pairwise disconnected components.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter Ordinal Cardinal
open scoped Cardinal Ordinal

universe uV

/-! ## Section 1: Sandwich, Generic Tuples, and Exact-Equality Regimes -/

private lemma exists_cast_rep_tuple_sec6 {V : ℕ → Type uV} (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ a_rep : Fin m → ∀ k, V k, a = fun r ↦ (a_rep r : (U : Filter ℕ).Product V) :=
  ⟨fun r ↦ Quotient.out (a r), funext fun r ↦ (Quotient.out_eq (a r)).symm⟩

private lemma isTypeSaturated_dist_sec6 {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U)
    distLang.IsTypeSaturated ((U : Filter ℕ).Product V) ℵ₁ := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  have hsat := isTypeSaturated_ultraproduct_distLang_aleph1_of_cofinite V U
    (isForestUltraproduct_iff.mp hF).2.2.1
  exact hF.model_T_infty_dist.1 ▸ hsat

private noncomputable def instParamOnSet_sec6 {L : Language.{0, 0}} {M : Type*}
    {k m : ℕ} (φ : L.Formula (Fin k ⊕ Fin m)) {A : Set M} (a : Fin m → M)
    (ha : Set.range a ⊆ A) : L[[A]].Formula (Fin k) :=
  ((L.lhomWithConstants A).onFormula φ).subst
    (Sum.elim Term.var fun j ↦ (L.con ⟨a j, ha ⟨j, rfl⟩⟩).term)

private lemma realize_instParamOnSet_sec6 {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {k m : ℕ} (φ : L.Formula (Fin k ⊕ Fin m)) {A : Set M} (a : Fin m → M)
    (ha : Set.range a ⊆ A) (x : Fin k → M) :
    (φ.instParam a).Realize x ↔ (instParamOnSet_sec6 φ a ha).toAmbient.Realize x := by
  rw [Formula.realize_toAmbient]
  refine Iff.symm ?_
  rw [instParamOnSet_sec6, Formula.Realize, BoundedFormula.realize_subst,
    Formula.realize_instParam, ← Formula.Realize, LHom.realize_onFormula]
  exact Eq.to_iff <| congrArg φ.Realize (by ext (u | v) <;> simp)

private lemma exists_hasOrdMorleyRankIn_of_bounds {L : Language.{0, 0}} {M : Type*}
    [L.Structure M] {α : Type*} (φ : L[[M]].Formula α) {γ₀ B : Ordinal.{0}}
    (hlo : φ.OrdMorleyRankGeIn M γ₀) (hhi : ¬ φ.OrdMorleyRankGeIn M (B + 1)) :
    ∃ γ : Ordinal.{0}, φ.HasOrdMorleyRankIn M γ ∧ γ₀ ≤ γ ∧ γ ≤ B := by
  let S : Set Ordinal.{0} := {δ : Ordinal.{0} | ¬ φ.OrdMorleyRankGeIn M δ}
  have hS_ne : S.Nonempty := ⟨B + 1, hhi⟩
  let δ₀ : Ordinal.{0} := wellFounded_lt.min S hS_ne
  have hδ₀_not : ¬ φ.OrdMorleyRankGeIn M δ₀ := wellFounded_lt.min_mem S hS_ne
  have hδ₀_min : ∀ β < δ₀, φ.OrdMorleyRankGeIn M β := fun β hβ ↦ by
    by_contra hnot
    exact wellFounded_lt.not_lt_min S hnot hβ
  have hδ₀_le : δ₀ ≤ B + 1 := not_lt.mp (wellFounded_lt.not_lt_min S hhi)
  have hsucc : ∃ γ : Ordinal.{0}, δ₀ = γ + 1 := by
    refine Ordinal.limitRecOn (motive := fun δ ↦
      (∀ β < δ, φ.OrdMorleyRankGeIn M β) → ¬ φ.OrdMorleyRankGeIn M δ → ∃ γ, δ = γ + 1)
      δ₀ (fun _ h0 ↦ absurd (hlo.anti_left zero_le) h0) (fun γ _ _ _ ↦ ⟨γ, rfl⟩)
      (fun l hl _ hmin hnot ↦ by
        exfalso
        apply hnot
        rw [Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_limit_iff hl]
        intro β hβ
        rw [← Formula.ordMorleyRankGeIn_iff]
        exact hmin β hβ) hδ₀_min hδ₀_not
  obtain ⟨γ, hγ⟩ := hsucc
  rw [hγ] at hδ₀_not hδ₀_min hδ₀_le
  have hγ_ge : φ.OrdMorleyRankGeIn M γ := hδ₀_min γ (lt_add_one γ)
  have hrk : φ.HasOrdMorleyRankIn M γ := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
    exact ⟨hγ_ge, hδ₀_not⟩
  have hlo' : γ₀ ≤ γ := not_lt.mp fun hlt ↦ hδ₀_not (hlo.anti_left (Order.add_one_le_of_lt hlt))
  have hhi' : γ ≤ B := not_lt.mp fun hlt ↦
    not_lt_of_ge hδ₀_le (lt_of_le_of_lt (Order.add_one_le_of_lt hlt) (lt_add_one γ))
  exact ⟨γ, hrk, hlo', hhi'⟩

/-- **Arbitrary-arity Morley rank sandwich (`distLang`)**: in any forest ultraproduct
`M = ∏_U H_k` (`IsForestUltraproduct H d U`), every nonempty `k`-variable `distLang`-definable set
`φ(x̄; a)` with counting polynomial `p` (`leadingPairDeg p = (m₀, n₀)`) satisfies
`0 < leadingCoeffLex p` and has exact ordinal Morley rank `γ` in the interval
`ω * m₀ ≤ γ ≤ (ω * m₀) ⊕ n₀ < ω * (m₀ + 1)`. -/
theorem thm_6_2_sandwich_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x)) :
    0 < leadingCoeffLex p ∧
      ∃ γ : Ordinal.{0},
        (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
          distStructure (ultraproductGraph H U)
        (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V) γ) ∧
        ω * ((leadingPairDeg p).1 : Ordinal.{0}) ≤ γ ∧
        γ ≤ pairDegToOrdinal (leadingPairDeg p) ∧
        γ < ω * (((leadingPairDeg p).1 + 1 : ℕ) : Ordinal.{0}) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨hlc, hub, ⟨x₀, hx₀, hlo⟩⟩ := exactTupleRank_sandwich_dist hF k m φ a p hp hne
  have hSat := isTypeSaturated_dist_sec6 hF
  let A : Set M := Set.range a
  have hA : A.Finite := Set.finite_range a
  have hA_card : #A < ℵ₁ := by
    have : Finite ↥A := hA.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥A).trans (by simp)
  let φA : distLang[[A]].Formula (Fin k) := instParamOnSet_sec6 φ a Set.Subset.rfl
  have hcongr : ∀ x : Fin k → M, (φ.instParam a).Realize x ↔ φA.toAmbient.Realize x := fun x ↦
    realize_instParamOnSet_sec6 φ a Set.Subset.rfl x
  have hge_A : (φA.toAmbient).OrdMorleyRankGeIn M (ω * ((leadingPairDeg p).1 : Ordinal.{0})) := by
    have hx₀_rk := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist G rfl
      hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le hA x₀
    exact (ordMorleyRankGeIn_iff_exists_type hSat Cardinal.aleph0_lt_aleph_one.le hA_card φA _).mpr
      ⟨x₀, (Formula.realize_toAmbient φA).mp ((hcongr x₀).mp hx₀),
        (hasTypeOrdMorleyRank_iff.mp hx₀_rk.2).1.anti_left hlo⟩
  have hnot_A : ¬ (φA.toAmbient).OrdMorleyRankGeIn M
      (pairDegToOrdinal (leadingPairDeg p) + 1) := by
    intro hsucc
    rw [ordMorleyRankGeIn_iff_exists_type hSat Cardinal.aleph0_lt_aleph_one.le hA_card φA _]
      at hsucc
    obtain ⟨x, hx_real, hx_tp⟩ := hsucc
    have hx_rk := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist G rfl
      hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le hA x
    have hx_ub := hub x ((hcongr x).mpr ((Formula.realize_toAmbient φA).mpr hx_real))
    exact (hasTypeOrdMorleyRank_iff.mp hx_rk.2).2
      (hx_tp.anti_left (add_le_add hx_ub le_rfl))
  obtain ⟨γ, hrk_A, hγ_lo, hγ_hi⟩ := exists_hasOrdMorleyRankIn_of_bounds φA.toAmbient hge_A hnot_A
  have hrk : (φ.instParam a).HasOrdMorleyRankIn M γ := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk_A ⊢
    exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr).mpr hrk_A.1,
      fun h ↦ hrk_A.2 ((Formula.OrdMorleyRankGeIn.congr hcongr).mp h)⟩
  have hlt_ω : γ < ω * (((leadingPairDeg p).1 + 1 : ℕ) : Ordinal.{0}) := by
    refine hγ_hi.trans_lt ?_
    rw [pairDegToOrdinal_eq_add, Nat.cast_add_one, mul_add_one]
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
  exact ⟨hlc, γ, hrk, hγ_lo, hγ_hi, hlt_ω⟩

private lemma graph_to_dist_lift_sec6 {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : Language.graph.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x)) :
    let M := (U : Filter ℕ).Product V
    let G := ultraproductGraph H U
    let _ : Language.graph.Structure M := G.structure
    let _ : distLang.Structure M := distStructure G
    let φd : distLang.Formula (Fin k ⊕ Fin m) := graphToDistLHom.onFormula φ
    (∀ x : Fin k → M, (φ.instParam a).Realize x ↔ (φd.instParam a).Realize x) ∧
      nonstdCardDist H U φd a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p ∧
      (∃ x : Fin k → M, (φd.instParam a).Realize x) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : Language.graph.Structure M := G.structure
  let _ : distLang.Structure M := distStructure G
  let φd : distLang.Formula (Fin k ⊕ Fin m) := graphToDistLHom.onFormula φ
  have hrel : ∀ x : Fin k → M, (φ.instParam a).Realize x ↔ (φd.instParam a).Realize x := fun x ↦ by
    rw [Formula.realize_instParam, Formula.realize_instParam]
    exact (realize_onFormula_graphToDistLHom G φ _).symm
  have hp_d : nonstdCardDist H U φd a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
    rw [← hp]
    exact (nonstdCardGraph_eq_nonstdCardDist_of_realize_iff hF fun x ↦
      (realize_onFormula_graphToDistLHom G φ _).symm).symm
  exact ⟨hrel, hp_d, let ⟨x, hx⟩ := hne; ⟨x, (hrel x).mp hx⟩⟩

/-- **Arbitrary-arity Morley rank sandwich (`Language.graph`)**: in any forest ultraproduct
`M = ∏_U H_k` (`IsForestUltraproduct H d U`), every nonempty `k`-variable `Language.graph`-definable
set `φ(x̄; a)` with counting polynomial `p` (`leadingPairDeg p = (m₀, n₀)`) satisfies
`0 < leadingCoeffLex p` and has exact ordinal Morley rank `γ` in the interval
`ω * m₀ ≤ γ ≤ (ω * m₀) ⊕ n₀ < ω * (m₀ + 1)`. -/
theorem thm_6_2_sandwich_graph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : Language.graph.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x)) :
    0 < leadingCoeffLex p ∧
      ∃ γ : Ordinal.{0},
        (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
          (ultraproductGraph H U).structure
        (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V) γ) ∧
        ω * ((leadingPairDeg p).1 : Ordinal.{0}) ≤ γ ∧
        γ ≤ pairDegToOrdinal (leadingPairDeg p) ∧
        γ < ω * (((leadingPairDeg p).1 + 1 : ℕ) : Ordinal.{0}) := by
  obtain ⟨hrel, hp_d, hne_d⟩ := graph_to_dist_lift_sec6 hF φ a hp hne
  obtain ⟨hlc, γ, hrk_d, hlo, hhi, hlt⟩ := thm_6_2_sandwich_dist hF _ a hp_d hne_d
  exact ⟨hlc, γ,
    (hasOrdMorleyRankIn_graph_iff_dist (ultraproductGraph H U) rfl rfl hrel γ).mpr hrk_d,
    hlo, hhi, hlt⟩

/-- **Generic tuple witness in arbitrary arity (`distLang`)**: every nonempty `k`-variable
`distLang`-definable set `φ(x̄; a)` over any finite parameter superset `A ⊇ Set.range a` in a
forest ultraproduct `M` has an ordinal Morley rank `γ` in the sandwich interval and a generic
tuple `b : Fin k → M` satisfying `SU(b / A) = RM(b / A) = RM(φ(x̄; a)) = γ`. -/
theorem exists_generic_tuple_sandwich_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {A : Set ((U : Filter ℕ).Product V)} (hA : A.Finite) (hA_sub : Set.range a ⊆ A)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x)) :
    let M := (U : Filter ℕ).Product V
    let _ : distLang.Structure M := distStructure (ultraproductGraph H U)
    let _ : Nonempty M := (hF.infinite).nonempty
    0 < leadingCoeffLex p ∧
      ∃ (γ : Ordinal.{0}) (b : Fin k → M),
        (φ.instParam a).Realize b ∧
        (φ.instParam a).HasOrdMorleyRankIn M γ ∧
        HasSURank M ((distLang[[A]].completeTheory M).typeOf b) γ ∧
        HasTypeOrdMorleyRank M A ((distLang[[A]].completeTheory M).typeOf b) γ ∧
        ω * ((leadingPairDeg p).1 : Ordinal.{0}) ≤ γ ∧
        γ ≤ pairDegToOrdinal (leadingPairDeg p) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨hlc, γ, hrk, hlo, hhi, -⟩ := thm_6_2_sandwich_dist hF φ a hp hne
  have hSat := isTypeSaturated_dist_sec6 hF
  have hA_card : #A < ℵ₁ := by
    have : Finite ↥A := hA.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥A).trans (by simp)
  let φA : distLang[[A]].Formula (Fin k) := instParamOnSet_sec6 φ a hA_sub
  have hcongr : ∀ x : Fin k → M, (φ.instParam a).Realize x ↔ φA.toAmbient.Realize x := fun x ↦
    realize_instParamOnSet_sec6 φ a hA_sub x
  have hrk_A : φA.toAmbient.HasOrdMorleyRankIn M γ := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk ⊢
    exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr).mp hrk.1,
      fun h ↦ hrk.2 ((Formula.OrdMorleyRankGeIn.congr hcongr).mpr h)⟩
  rw [hasOrdMorleyRankIn_iff_exists_max_type hSat Cardinal.aleph0_lt_aleph_one.le hA_card] at hrk_A
  obtain ⟨b, hb_real, hb_rm⟩ := hrk_A.1
  have hboth := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist G rfl
    hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le hA b
  have hγ_eq : exactTupleRank G A b = γ := le_antisymm
    (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hb_rm).2
      ((hasTypeOrdMorleyRank_iff.mp hboth.2).1.anti_left (Order.add_one_le_of_lt hlt)))
    (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hboth.2).2
      ((hasTypeOrdMorleyRank_iff.mp hb_rm).1.anti_left (Order.add_one_le_of_lt hlt)))
  rw [hγ_eq] at hboth
  exact ⟨hlc, γ, b, (hcongr b).mpr ((Formula.realize_toAmbient φA).mpr hb_real), hrk, hboth.1,
    hb_rm, hlo, hhi⟩

/-- **Generic tuple witness in arbitrary arity (`Language.graph`)**: `Language.graph`
counterpart of `exists_generic_tuple_sandwich_dist`. -/
theorem exists_generic_tuple_sandwich_graph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : Language.graph.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {A : Set ((U : Filter ℕ).Product V)} (hA : A.Finite) (hA_sub : Set.range a ⊆ A)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x)) :
    let M := (U : Filter ℕ).Product V
    let _ : Language.graph.Structure M := (ultraproductGraph H U).structure
    let _ : Nonempty M := (hF.infinite).nonempty
    0 < leadingCoeffLex p ∧
      ∃ (γ : Ordinal.{0}) (b : Fin k → M),
        (φ.instParam a).Realize b ∧
        (φ.instParam a).HasOrdMorleyRankIn M γ ∧
        HasSURank M ((Language.graph[[A]].completeTheory M).typeOf b) γ ∧
        HasTypeOrdMorleyRank M A ((Language.graph[[A]].completeTheory M).typeOf b) γ ∧
        ω * ((leadingPairDeg p).1 : Ordinal.{0}) ≤ γ ∧
        γ ≤ pairDegToOrdinal (leadingPairDeg p) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : Language.graph.Structure M := G.structure
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨hlc, γ, hrk, hlo, hhi, -⟩ := thm_6_2_sandwich_graph hF φ a hp hne
  have hSat_d := isTypeSaturated_dist_sec6 hF
  have hSat_g : Language.graph.IsTypeSaturated M ℵ₁ :=
    (isTypeSaturated_graph_iff_distLang G rfl rfl ℵ₁).mpr hSat_d
  have hA_card : #A < ℵ₁ := by
    have : Finite ↥A := hA.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥A).trans (by simp)
  let φA : Language.graph[[A]].Formula (Fin k) := instParamOnSet_sec6 φ a hA_sub
  have hcongr : ∀ x : Fin k → M, (φ.instParam a).Realize x ↔ φA.toAmbient.Realize x := fun x ↦
    realize_instParamOnSet_sec6 φ a hA_sub x
  have hrk_A : φA.toAmbient.HasOrdMorleyRankIn M γ := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk ⊢
    exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr).mp hrk.1,
      fun h ↦ hrk.2 ((Formula.OrdMorleyRankGeIn.congr hcongr).mpr h)⟩
  rw [hasOrdMorleyRankIn_iff_exists_max_type hSat_g
    Cardinal.aleph0_lt_aleph_one.le hA_card] at hrk_A
  obtain ⟨b, hb_real, hb_rm⟩ := hrk_A.1
  have hboth := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hF.model_T_infty hSat_g
    Cardinal.aleph0_lt_aleph_one.le hA b
  have hγ_eq : exactTupleRank G A b = γ := le_antisymm
    (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hb_rm).2
      ((hasTypeOrdMorleyRank_iff.mp hboth.2).1.anti_left (Order.add_one_le_of_lt hlt)))
    (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hboth.2).2
      ((hasTypeOrdMorleyRank_iff.mp hb_rm).1.anti_left (Order.add_one_le_of_lt hlt)))
  rw [hγ_eq] at hboth
  exact ⟨hlc, γ, b, (hcongr b).mpr ((Formula.realize_toAmbient φA).mpr hb_real), hrk, hboth.1,
    hb_rm, hlo, hhi⟩

private lemma hasOrdMorleyRankIn_of_exactTupleRank_ge {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x))
    (hge : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x) ∧
      pairDegToOrdinal (leadingPairDeg p) ≤
        exactTupleRank (ultraproductGraph H U) (Set.range a) x) :
    0 < leadingCoeffLex p ∧
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨hlc, hub, -⟩ := exactTupleRank_sandwich_dist hF k m φ a p hp hne
  obtain ⟨x₀, hx₀, hlo⟩ := hge
  have hSat := isTypeSaturated_dist_sec6 hF
  let A : Set M := Set.range a
  have hA : A.Finite := Set.finite_range a
  have hA_card : #A < ℵ₁ := by
    have : Finite ↥A := hA.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥A).trans (by simp)
  let φA : distLang[[A]].Formula (Fin k) := instParamOnSet_sec6 φ a Set.Subset.rfl
  have hcongr : ∀ x : Fin k → M, (φ.instParam a).Realize x ↔ φA.toAmbient.Realize x := fun x ↦
    realize_instParamOnSet_sec6 φ a Set.Subset.rfl x
  have hrk_lo : (φA.toAmbient).OrdMorleyRankGeIn M (pairDegToOrdinal (leadingPairDeg p)) := by
    have hx₀_rk := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist G rfl
      hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le hA x₀
    exact (ordMorleyRankGeIn_iff_exists_type hSat Cardinal.aleph0_lt_aleph_one.le hA_card φA _).mpr
      ⟨x₀, (Formula.realize_toAmbient φA).mp ((hcongr x₀).mp hx₀),
        (hasTypeOrdMorleyRank_iff.mp hx₀_rk.2).1.anti_left hlo⟩
  have hrk_hi : ¬ (φA.toAmbient).OrdMorleyRankGeIn M
      (pairDegToOrdinal (leadingPairDeg p) + 1) := by
    intro hsucc
    rw [ordMorleyRankGeIn_iff_exists_type hSat Cardinal.aleph0_lt_aleph_one.le hA_card φA _]
      at hsucc
    obtain ⟨x, hx_real, hx_tp⟩ := hsucc
    have hx_rk := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist G rfl
      hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le hA x
    have hx_ub := hub x ((hcongr x).mpr ((Formula.realize_toAmbient φA).mpr hx_real))
    exact (hasTypeOrdMorleyRank_iff.mp hx_rk.2).2
      (hx_tp.anti_left (add_le_add hx_ub le_rfl))
  refine ⟨hlc, ?_⟩
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
  exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr).mpr hrk_lo,
    fun h ↦ hrk_hi ((Formula.OrdMorleyRankGeIn.congr hcongr).mp h)⟩

/-- **Finite-rank exact Morley rank equality (`distLang`)**: for arbitrary `k : ℕ`, whenever the
counting polynomial `p` satisfies `(leadingPairDeg p).1 = 0`, exact equality
`HasOrdMorleyRankIn M (pairDegToOrdinal (leadingPairDeg p))` holds without extra hypotheses. -/
theorem thm_6_2_of_fst_eq_zero_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x))
    (hm0 : (leadingPairDeg p).1 = 0) :
    0 < leadingCoeffLex p ∧
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) :=
  hasOrdMorleyRankIn_of_exactTupleRank_ge hF φ a hp hne
    (exists_exactTupleRank_ge_pairDeg_of_fst_eq_zero hF k m φ a p hp hne hm0)

/-- **Finite-rank exact Morley rank equality (`Language.graph`)**: `Language.graph`
counterpart of `thm_6_2_of_fst_eq_zero_dist`. -/
theorem thm_6_2_of_fst_eq_zero_graph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : Language.graph.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x))
    (hm0 : (leadingPairDeg p).1 = 0) :
    0 < leadingCoeffLex p ∧
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
    (pairDegToOrdinal (leadingPairDeg p))) := by
  obtain ⟨hrel, hp_d, hne_d⟩ := graph_to_dist_lift_sec6 hF φ a hp hne
  obtain ⟨hlc, hrk_d⟩ := thm_6_2_of_fst_eq_zero_dist hF _ a hp_d hne_d hm0
  exact ⟨hlc, (hasOrdMorleyRankIn_graph_iff_dist (ultraproductGraph H U) rfl rfl hrel _).mpr hrk_d⟩

/-- **Distinct non-base component exact Morley rank equality (`distLang`)**: for arbitrary `k : ℕ`,
whenever distinct coordinates of every realization outside `connClosure G (Set.range a)` lie in
pairwise disconnected components, exact equality `RM(X) = (ω * m) ⊕ n` holds. -/
theorem thm_6_2_of_distinct_nonConnComponents_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x))
    (hdist : ∀ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x) →
      ∀ i j : Fin k, i ≠ j →
        x i ∉ connClosure (ultraproductGraph H U) (Set.range a) →
        x j ∉ connClosure (ultraproductGraph H U) (Set.range a) →
        (ultraproductGraph H U).edist (x i) (x j) = ⊤) :
    0 < leadingCoeffLex p ∧
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) :=
  hasOrdMorleyRankIn_of_exactTupleRank_ge hF φ a hp hne
    (exists_exactTupleRank_ge_pairDeg_of_distinct_nonConnComponents hF k m φ a p hp hne hdist)

/-- **Distinct non-base component exact Morley rank equality (`Language.graph`)**:
`Language.graph` counterpart of `thm_6_2_of_distinct_nonConnComponents_dist`. -/
theorem thm_6_2_of_distinct_nonConnComponents_graph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ}
    (φ : Language.graph.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x))
    (hdist : ∀ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x) →
      ∀ i j : Fin k, i ≠ j →
        x i ∉ connClosure (ultraproductGraph H U) (Set.range a) →
        x j ∉ connClosure (ultraproductGraph H U) (Set.range a) →
        (ultraproductGraph H U).edist (x i) (x j) = ⊤) :
    0 < leadingCoeffLex p ∧
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) := by
  let G := ultraproductGraph H U
  obtain ⟨hrel, hp_d, hne_d⟩ := graph_to_dist_lift_sec6 hF φ a hp hne
  have hdist_d : ∀ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) := distStructure G
      (graphToDistLHom.onFormula φ |>.instParam a).Realize x) →
      ∀ i j : Fin k, i ≠ j → x i ∉ connClosure G (Set.range a) →
        x j ∉ connClosure G (Set.range a) → G.edist (x i) (x j) = ⊤ :=
    fun x hx ↦ hdist x ((hrel x).mpr hx)
  obtain ⟨hlc, hrk_d⟩ := thm_6_2_of_distinct_nonConnComponents_dist hF _ a hp_d hne_d hdist_d
  exact ⟨hlc, (hasOrdMorleyRankIn_graph_iff_dist G rfl rfl hrel _).mpr hrk_d⟩

/-- **Exact Morley rank equality for arity `k ≤ 1` (`distLang`)**: every nonempty definable set
of arity `k ≤ 1` in a forest ultraproduct has ordinal Morley rank `(ω * m) ⊕ n`. -/
theorem thm_6_2_of_k_le_one_dist {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ} (hk : k ≤ 1)
    (φ : distLang.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x)) :
    0 < leadingCoeffLex p ∧
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) :=
  thm_6_2_of_distinct_nonConnComponents_dist hF φ a hp hne
    fun _ _ i j hij ↦ absurd (Fin.ext (by omega)) hij

/-- **Exact Morley rank equality for arity `k ≤ 1` (`Language.graph`)**: every nonempty definable
set of arity `k ≤ 1` in a forest ultraproduct has ordinal Morley rank `(ω * m) ⊕ n`. -/
theorem thm_6_2_of_k_le_one_graph {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {k m : ℕ} (hk : k ≤ 1)
    (φ : Language.graph.Formula (Fin k ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin k → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x)) :
    0 < leadingCoeffLex p ∧
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) :=
  thm_6_2_of_distinct_nonConnComponents_graph hF φ a hp hne
    fun _ _ i j hij ↦ absurd (Fin.ext (by omega)) hij

/-! ## Section 2: Binary Counterexample and Joint Intended-Domain Non-Vacuity -/

private lemma nonstdCardGraph_adjPair_eq {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k)) (U : Ultrafilter ℕ) :
    nonstdCardGraph H U
      (Relations.formula₂ adj (Term.var (.inl (0 : Fin 2))) (Term.var (.inl 1)))
      (Fin.elim0 : Fin 0 → (U : Filter ℕ).Product V) =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  let φ : Language.graph.Formula (Fin 2 ⊕ Fin 0) :=
    Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inl 1))
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  let a_rep : Fin 0 → ∀ k, V k := fun r ↦ r.elim0
  have hcast : (Fin.elim0 : Fin 0 → (U : Filter ℕ).Product V) =
      (fun r : Fin 0 ↦ (a_rep r : (U : Filter ℕ).Product V)) := funext fun r ↦ r.elim0
  have hcast_ng := (congrArg (nonstdCardGraph H U φ) hcast).trans
    (nonstdCardGraph_cast H U φ a_rep)
  change nonstdCardGraph H U φ Fin.elim0 = _
  rw [hcast_ng, evalNonstdPoly_mul, evalNonstdPoly_X_zero, evalNonstdPoly_X_one,
    nonstdAlpha_def, nonstdBeta_def, toFilterGerm_def, toFilterGerm_def, toFilterGerm_def,
    ← Filter.Germ.coe_mul, ← toFilterGerm_def, ← toFilterGerm_def, toFilterGerm_eq_iff]
  refine Eventually.of_forall fun k ↦ ?_
  dsimp only [Pi.mul_apply]
  have heq : fiberCard (M := V k) φ (fun r ↦ a_rep r k) = Fintype.card (V k) * d k := by
    let e : {x : Fin 2 → V k | φ.Realize (Sum.elim x (fun r ↦ a_rep r k))} ≃
        Σ u : V k, ↥((H k).neighborSet u) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x 0, ⟨x 1, (H k).mem_neighborSet _ _ |>.mpr <| by
          simp only [φ, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl] at hx
          exact hx⟩⟩
        invFun := fun ⟨u, ⟨v, hv⟩⟩ ↦ ⟨![u, v], by
          simp only [φ, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl]
          exact (H k).mem_neighborSet u v |>.mp hv⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hdeg : ∀ u : V k, Nat.card ↥((H k).neighborSet u) = d k := fun u ↦ by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree, hreg k u]
    rw [fiberCard_def, Nat.card_congr e, Nat.card_sigma]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [heq, Nat.cast_mul]

private lemma nonstdCardGraph_freeAndNbr_eq {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k)) (U : Ultrafilter ℕ)
    (a : Fin 1 → (U : Filter ℕ).Product V) :
    nonstdCardGraph H U
      (Relations.formula₂ adj (Term.var (.inl (1 : Fin 2))) (Term.var (.inr (0 : Fin 1)))) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  obtain ⟨a_rep, ha⟩ := exists_cast_rep_tuple_sec6 U a
  let φ : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
    Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  have hcast_ng := (congrArg (nonstdCardGraph H U φ) ha).trans
    (nonstdCardGraph_cast H U φ a_rep)
  change nonstdCardGraph H U φ a = _
  rw [hcast_ng, evalNonstdPoly_mul, evalNonstdPoly_X_zero, evalNonstdPoly_X_one,
    nonstdAlpha_def, nonstdBeta_def, toFilterGerm_def, toFilterGerm_def, toFilterGerm_def,
    ← Filter.Germ.coe_mul, ← toFilterGerm_def, ← toFilterGerm_def, toFilterGerm_eq_iff]
  refine Eventually.of_forall fun k ↦ ?_
  dsimp only [Pi.mul_apply]
  have heq : fiberCard (M := V k) φ (fun r ↦ a_rep r k) = Fintype.card (V k) * d k := by
    let e : {x : Fin 2 → V k | φ.Realize (Sum.elim x (fun r ↦ a_rep r k))} ≃
        (V k × ↥((H k).neighborSet (a_rep 0 k))) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x 0, ⟨x 1, (H k).mem_neighborSet _ _ |>.mpr <| by
          simp only [φ, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at hx
          exact SimpleGraph.adj_symm (H k) hx⟩⟩
        invFun := fun ⟨u, ⟨v, hv⟩⟩ ↦ ⟨![u, v], by
          simp only [φ, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
          exact SimpleGraph.adj_symm (H k) ((H k).mem_neighborSet _ _ |>.mp hv)⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [fiberCard_def, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree, hreg k]
  rw [heq, Nat.cast_mul]

private lemma nonstdCardGraph_twoNbr_eq {V : ℕ → Type uV} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    (hreg : ∀ k, (H k).IsRegularOfDegree (d k)) (U : Ultrafilter ℕ)
    (a : Fin 1 → (U : Filter ℕ).Product V) :
    nonstdCardGraph H U
      (Relations.formula₂ adj (Term.var (.inl (0 : Fin 2))) (Term.var (.inr (0 : Fin 1))) ⊓
       Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))) a =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (MvPolynomial.X 1 * MvPolynomial.X 1) := by
  obtain ⟨a_rep, ha⟩ := exists_cast_rep_tuple_sec6 U a
  let φ : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
    Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inr 0)) ⊓
    Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  have hcast_ng := (congrArg (nonstdCardGraph H U φ) ha).trans
    (nonstdCardGraph_cast H U φ a_rep)
  change nonstdCardGraph H U φ a = _
  rw [hcast_ng, evalNonstdPoly_mul, evalNonstdPoly_X_one, nonstdBeta_def,
    toFilterGerm_def, toFilterGerm_def, ← Filter.Germ.coe_mul,
    ← toFilterGerm_def, ← toFilterGerm_def, toFilterGerm_eq_iff]
  refine Eventually.of_forall fun k ↦ ?_
  dsimp only [Pi.mul_apply]
  have heq : fiberCard (M := V k) φ (fun r ↦ a_rep r k) = d k * d k := by
    let e : {x : Fin 2 → V k | φ.Realize (Sum.elim x (fun r ↦ a_rep r k))} ≃
        (↥((H k).neighborSet (a_rep 0 k)) × ↥((H k).neighborSet (a_rep 0 k))) :=
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨⟨x 0, (H k).mem_neighborSet _ _ |>.mpr <| by
            simp only [φ, Formula.realize_inf, Formula.realize_rel₂, Term.realize_var,
              Sum.elim_inl, Sum.elim_inr] at hx
            exact SimpleGraph.adj_symm (H k) hx.1⟩,
           ⟨x 1, (H k).mem_neighborSet _ _ |>.mpr <| by
            simp only [φ, Formula.realize_inf, Formula.realize_rel₂, Term.realize_var,
              Sum.elim_inl, Sum.elim_inr] at hx
            exact SimpleGraph.adj_symm (H k) hx.2⟩⟩
        invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨![u, v], by
          simp only [φ, Formula.realize_inf, Formula.realize_rel₂, Term.realize_var,
            Sum.elim_inl, Sum.elim_inr]
          exact ⟨((H k).mem_neighborSet _ _ |>.mp hu).symm,
            ((H k).mem_neighborSet _ _ |>.mp hv).symm⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [fiberCard_def, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree, hreg k]
  rw [heq, Nat.cast_mul]

/-- **Binary counterexample to literal polynomial-to-Morley-rank equality**: in the concrete
forest ultraproduct `M = ∏_U H_k` built from a `(k + 2)`-regular family of girth `≥ 3(k + 2)`,
both `φ₁(x₀, x₁) := R(x₀, x₁)` and `φ₂(x₀, x₁; a) := R(x₁, a)` are nonempty definable subsets of
`M²` with the **exact same** counting polynomial `p = t₁ * t₂` (`leadingPairDeg p = (1, 1)` and
`pairDegToOrdinal (1, 1) = ω + 1`), yet `RM(φ₁) = ω ≠ ω + 1 = RM(φ₂)`. -/
theorem counterexample_thm_6_2_literal :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (_ : ∀ k, DecidableRel (H k).Adj)
      (U : Ultrafilter ℕ),
      IsForestUltraproduct H (fun k ↦ k + 2) U ∧
      let M := (U : Filter ℕ).Product V
      let G := ultraproductGraph H U
      let _ : Language.graph.Structure M := G.structure
      let φ₁ : Language.graph.Formula (Fin 2 ⊕ Fin 0) :=
        Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inl 1))
      let φ₂ : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
        Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
      let p : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 * MvPolynomial.X 1
      ∃ a : M,
        (∃ x : Fin 2 → M, (φ₁.instParam (Fin.elim0 : Fin 0 → M)).Realize x) ∧
        (∃ x : Fin 2 → M, (φ₂.instParam ![a]).Realize x) ∧
        nonstdCardGraph H U φ₁ (Fin.elim0 : Fin 0 → M) =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta (fun k ↦ k + 2) U) p ∧
        nonstdCardGraph H U φ₂ ![a] =
          evalNonstdPoly (nonstdAlpha V U) (nonstdBeta (fun k ↦ k + 2) U) p ∧
        leadingPairDeg p = (1, 1) ∧
        leadingCoeffLex p = 1 ∧
        pairDegToOrdinal (leadingPairDeg p) = (ω + 1 : Ordinal.{0}) ∧
        (φ₁.instParam (Fin.elim0 : Fin 0 → M)).HasOrdMorleyRankIn M (ω : Ordinal.{0}) ∧
        (φ₂.instParam ![a]).HasOrdMorleyRankIn M (ω + 1 : Ordinal.{0}) ∧
        (ω : Ordinal.{0}) ≠ pairDegToOrdinal (leadingPairDeg p) := by
  obtain ⟨V, instFin, instNe, H, instDec, hreg, hg, -, -⟩ :=
    exists_highGirth_polynomialExactClass_witness
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hF : IsForestUltraproduct H (fun k ↦ k + 2) U :=
    isForestUltraproduct_of_monotone_unbounded H (fun _ _ h ↦ Nat.add_le_add_right h 2)
      (fun _ _ h ↦ Nat.add_le_add_right h 2) (fun N ↦ ⟨N, by omega⟩) (fun N ↦ ⟨N, by omega⟩)
      hyperfilter_le_cofinite hreg fun k ↦
        le_trans (by exact_mod_cast (by omega : k + 2 ≤ 3 * (k + 2))) (hg k)
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : Language.graph.Structure M := G.structure
  let _ : Nonempty M := (hF.infinite).nonempty
  let φ₁ : Language.graph.Formula (Fin 2 ⊕ Fin 0) :=
    Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inl 1))
  let φ₂ : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
    Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
  let p : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 * MvPolynomial.X 1
  obtain ⟨a⟩ := ‹Nonempty M›
  obtain ⟨b, hab⟩ := ((model_T_infty_iff G).mp hF.model_T_infty).2 a |>.nonempty
  have hadj : G.Adj a b := (G.mem_neighborSet a b).mp hab
  have hne₁ : ∃ x : Fin 2 → M, (φ₁.instParam (Fin.elim0 : Fin 0 → M)).Realize x :=
    ⟨![a, b], by simp only [φ₁, Formula.realize_instParam, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hadj⟩
  have hne₂ : ∃ x : Fin 2 → M, (φ₂.instParam ![a]).Realize x :=
    ⟨![a, b], by simp only [φ₂, Formula.realize_instParam, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_zero]; exact hadj.symm⟩
  obtain ⟨hp_ne, hp_deg, hp_lc⟩ := leadingPairDeg_mul
    (show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≠ 0 from MvPolynomial.X_ne_zero 0)
    (show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 from MvPolynomial.X_ne_zero 1)
  rw [leadingPairDeg_X_zero.1, leadingPairDeg_X_one.1] at hp_deg
  rw [leadingPairDeg_X_zero.2, leadingPairDeg_X_one.2] at hp_lc
  norm_num at hp_deg hp_lc
  have hp_ord : pairDegToOrdinal (leadingPairDeg p) = (ω + 1 : Ordinal.{0}) := by
    rw [hp_deg, pairDegToOrdinal_eq_add, Nat.cast_one, mul_one]
  have hrk₁ : (φ₁.instParam (Fin.elim0 : Fin 0 → M)).HasOrdMorleyRankIn M (ω : Ordinal.{0}) := by
    have hω := (ordMorleyRank_dist_one_pair_eq_omega G rfl hF.model_T_infty).2.1
    have hcongr : ∀ x : Fin 2 → M,
        ((Language.graph.lhomWithConstants M).onFormula
          (Relations.formula₂ adj (Term.var (0 : Fin 2)) (Term.var 1))).Realize x ↔
        (φ₁.instParam (Fin.elim0 : Fin 0 → M)).Realize x := fun x ↦ by
      simp [φ₁]
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hω ⊢
    exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr).mp hω.1,
      fun h ↦ hω.2 ((Formula.OrdMorleyRankGeIn.congr hcongr).mpr h)⟩
  have hrk₂ : (φ₂.instParam ![a]).HasOrdMorleyRankIn M (ω + 1 : Ordinal.{0}) := by
    have hcard₂ := nonstdCardGraph_freeAndNbr_eq hreg U ![a]
    have hdisj : ∀ x : Fin 2 → M, (φ₂.instParam ![a]).Realize x →
        ∀ i j : Fin 2, i ≠ j → x i ∉ connClosure G (Set.range (![a] : Fin 1 → M)) →
          x j ∉ connClosure G (Set.range (![a] : Fin 1 → M)) → G.edist (x i) (x j) = ⊤ := by
      intro x hx i j hij hi hj
      have hadj_x1 : G.Adj (x 1) a := by
        simp only [φ₂, Formula.realize_instParam, Formula.realize_rel₂, Term.realize_var,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] at hx
        exact hx
      have hx1_conn : x 1 ∈ connClosure G (Set.range (![a] : Fin 1 → M)) := by
        refine mem_connClosure_iff.mpr ⟨a, ⟨0, rfl⟩, ?_⟩
        rw [edist_eq_one_iff_adj.mpr hadj_x1]
        exact ENat.one_lt_top
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact absurd hx1_conn hj
      · exact absurd hx1_conn hi
      · exact absurd rfl hij
    have hres := (thm_6_2_of_distinct_nonConnComponents_graph hF φ₂ ![a] hcard₂ hne₂ hdisj).2
    rwa [hp_ord] at hres
  exact ⟨V, instFin, instNe, H, instDec, U, hF, a, hne₁, hne₂,
    nonstdCardGraph_adjPair_eq hreg U, nonstdCardGraph_freeAndNbr_eq hreg U ![a],
    hp_deg, hp_lc, hp_ord, hrk₁, hrk₂,
    by rw [hp_ord]; exact (Order.lt_add_one_iff.mpr le_rfl).ne⟩

/-- **Joint intended-domain non-vacuity witness for pseudofinite dimension**: on the concrete
`(k + 2)`-regular high-girth family of girth `≥ 3(k + 2)` along `U = hyperfilter ℕ`, jointly
instantiates:
1. `IsForestUltraproduct H (fun k ↦ k + 2) U` and `IsPolynomialExactClass`;
2. the arbitrary-arity sandwich theorem `thm_6_2_sandwich_graph` on $D_1(x_0, x_1)$ (`(1, 1)`,
   `ω ≤ RM ≤ ω + 1`);
3. the finite-rank exact-equality theorem `thm_6_2_of_fst_eq_zero_graph` at `k = 2, m = 0, n = 2`
   on `R(x_0, a) ∧ R(x_1, a)` (polynomial `t_2^2`, exact Morley rank `2`);
4. the disconnected-components exact-equality theorem `thm_6_2_of_distinct_nonConnComponents_graph`
   at `k = 2, m = 1, n = 1` on `R(x_1, a)` (polynomial `t_1 t_2`, exact Morley rank `ω + 1`). -/
theorem thm_6_2_joint_nonvacuity_witness :
    ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
      (H : ∀ k, SimpleGraph (V k)) (_ : ∀ k, DecidableRel (H k).Adj)
      (U : Ultrafilter ℕ),
      IsForestUltraproduct H (fun k ↦ k + 2) U ∧
      (let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
       IsPolynomialExactClass Language.graph V ℤ
         (fun k ↦ ![(Fintype.card (V k) : ℤ), ((k + 2 : ℕ) : ℤ)])) ∧
      let M := (U : Filter ℕ).Product V
      let G := ultraproductGraph H U
      let _ : Language.graph.Structure M := G.structure
      let φ_adj : Language.graph.Formula (Fin 2 ⊕ Fin 0) :=
        Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inl 1))
      let φ_freeNbr : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
        Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
      let φ_twoNbr : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
        Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inr 0)) ⊓
        Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
      ∃ a : M,
        (∃ γ₁ : Ordinal.{0}, (φ_adj.instParam (Fin.elim0 : Fin 0 → M)).HasOrdMorleyRankIn M γ₁ ∧
          (ω : Ordinal.{0}) ≤ γ₁ ∧ γ₁ ≤ (ω + 1 : Ordinal.{0})) ∧
        (φ_twoNbr.instParam ![a]).HasOrdMorleyRankIn M (2 : Ordinal.{0}) ∧
        (φ_freeNbr.instParam ![a]).HasOrdMorleyRankIn M (ω + 1 : Ordinal.{0}) := by
  obtain ⟨V, instFin, instNe, H, instDec, hreg, hg, -, hpec⟩ :=
    exists_highGirth_polynomialExactClass_witness
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hF : IsForestUltraproduct H (fun k ↦ k + 2) U :=
    isForestUltraproduct_of_monotone_unbounded H (fun _ _ h ↦ Nat.add_le_add_right h 2)
      (fun _ _ h ↦ Nat.add_le_add_right h 2) (fun N ↦ ⟨N, by omega⟩) (fun N ↦ ⟨N, by omega⟩)
      hyperfilter_le_cofinite hreg fun k ↦
        le_trans (by exact_mod_cast (by omega : k + 2 ≤ 3 * (k + 2))) (hg k)
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : Language.graph.Structure M := G.structure
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨a⟩ := ‹Nonempty M›
  obtain ⟨b, hab⟩ := ((model_T_infty_iff G).mp hF.model_T_infty).2 a |>.nonempty
  have hadj : G.Adj a b := (G.mem_neighborSet a b).mp hab
  let φ_adj : Language.graph.Formula (Fin 2 ⊕ Fin 0) :=
    Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inl 1))
  let φ_freeNbr : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
    Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
  let φ_twoNbr : Language.graph.Formula (Fin 2 ⊕ Fin 1) :=
    Relations.formula₂ adj (Term.var (.inl 0)) (Term.var (.inr 0)) ⊓
    Relations.formula₂ adj (Term.var (.inl 1)) (Term.var (.inr 0))
  have hp11_deg : leadingPairDeg (MvPolynomial.X 0 * MvPolynomial.X 1) = (1, 1) := by
    have h := (leadingPairDeg_mul
      (show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≠ 0 from MvPolynomial.X_ne_zero 0)
      (show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 from MvPolynomial.X_ne_zero 1)).2.1
    simpa [leadingPairDeg_X_zero.1, leadingPairDeg_X_one.1] using h
  have hp02_deg : leadingPairDeg (MvPolynomial.X 1 * MvPolynomial.X 1) = (0, 2) := by
    have h := (leadingPairDeg_mul
      (show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 from MvPolynomial.X_ne_zero 1)
      (show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 from MvPolynomial.X_ne_zero 1)).2.1
    simpa [leadingPairDeg_X_one.1] using h
  obtain ⟨-, γ₁, hγ₁_rm, hγ₁_lo, hγ₁_hi, -⟩ := thm_6_2_sandwich_graph hF φ_adj
    (Fin.elim0 : Fin 0 → M) (nonstdCardGraph_adjPair_eq hreg U)
    ⟨![a, b], by simp only [φ_adj, Formula.realize_instParam, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hadj⟩
  rw [hp11_deg, Nat.cast_one, mul_one] at hγ₁_lo
  rw [hp11_deg, pairDegToOrdinal_eq_add, Nat.cast_one, mul_one] at hγ₁_hi
  have htwo_rm := (thm_6_2_of_fst_eq_zero_graph hF φ_twoNbr ![a]
    (nonstdCardGraph_twoNbr_eq hreg U ![a])
    ⟨![b, b], by simp only [φ_twoNbr, Formula.realize_instParam, Formula.realize_inf,
      Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one]; exact ⟨hadj.symm, hadj.symm⟩⟩
    (by rw [hp02_deg])).2
  rw [hp02_deg, pairDegToOrdinal_eq_add, Nat.cast_zero, mul_zero, zero_add] at htwo_rm
  dsimp only at htwo_rm
  have hdisj_free : ∀ x : Fin 2 → M, (φ_freeNbr.instParam ![a]).Realize x →
      ∀ i j : Fin 2, i ≠ j → x i ∉ connClosure G (Set.range (![a] : Fin 1 → M)) →
        x j ∉ connClosure G (Set.range (![a] : Fin 1 → M)) → G.edist (x i) (x j) = ⊤ := by
    intro x hx i j hij hi hj
    have hadj_x1 : G.Adj (x 1) a := by
      simp only [φ_freeNbr, Formula.realize_instParam, Formula.realize_rel₂, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] at hx
      exact hx
    have hx1 : x 1 ∈ connClosure G (Set.range (![a] : Fin 1 → M)) := by
      refine mem_connClosure_iff.mpr ⟨a, ⟨0, rfl⟩, ?_⟩
      rw [edist_eq_one_iff_adj.mpr hadj_x1]
      exact ENat.one_lt_top
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact absurd hx1 hj
    · exact absurd hx1 hi
    · exact absurd rfl hij
  have hfree_rm := (thm_6_2_of_distinct_nonConnComponents_graph hF φ_freeNbr ![a]
    (nonstdCardGraph_freeAndNbr_eq hreg U ![a])
    ⟨![a, b], by simp only [φ_freeNbr, Formula.realize_instParam, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_zero]; exact hadj.symm⟩
    hdisj_free).2
  rw [hp11_deg, pairDegToOrdinal_eq_add, Nat.cast_one, mul_one] at hfree_rm
  exact ⟨V, instFin, instNe, H, instDec, U, hF, hpec, a,
    ⟨γ₁, hγ₁_rm, hγ₁_lo, hγ₁_hi⟩, by simpa [φ_twoNbr] using htwo_rm,
    by simpa [φ_freeNbr] using hfree_rm⟩

end Papers.arxiv_2309_00991
