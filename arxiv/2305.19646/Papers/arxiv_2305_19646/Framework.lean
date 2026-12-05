module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, Benjamin Siskind, "Part 1 of
   Martin’s Conjecture for order-preserving and measure-preserving functions", arXiv:2305.19646,
   https://arxiv.org/abs/2305.19646, DOI: https://doi.org/10.1090/jams/1046. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers
public import Papers.arxiv_2305_19646.PointedTrees

import Mathlib.Basic.Denumerable
import Mathlib.Order.Sum.Order
import Mathlib.SetTheory.Ordinal.Family

/-!
# Pointed-Perfect-Tree Framework, Regressive Functions, and Ordinal Invariants

Formalization of Sections 2.2–2.3 of Patrick Lutz and Benjamin Siskind,
*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*
(`arXiv:2305.19646`, JAMS 2024):
- Countable union pointed-perfect-tree corollary (Corollary 2.4, `cor:framework_pointed`).
- Computable uniformization lemma (Lemma 2.5, `lemma:framework_computableuniformization`) with
  Borel and projective descriptive-complexity closures.
- Right-inverse corollary for increasing functions
  (Corollary 2.6, `cor:framework_invertincreasing`).
- Martin's theorem for regressive, measure-preserving functions (Theorem 2.8).
- Ordinal invariants, Church–Kleene $\omega_1^x$ (Example 2.9), order preservation on a cone
  (Proposition 2.10), and the ordinal-invariant criterion for Martin's Conjecture (Lemma 2.11,
  `lemma:framework_ordinal`).

## Main declarations
* `Papers.arxiv_2305_19646.exists_isCofinal_of_iUnion`,
  `Papers.arxiv_2305_19646.exists_pointedPerfectTree_of_iUnion_cofinal`,
  `Papers.arxiv_2305_19646.exists_pointedPerfectTree_of_iUnion_cofinal_borel`,
  `Papers.arxiv_2305_19646.exists_pointedPerfectTree_of_iUnion_cofinal_projective`.
* `Papers.arxiv_2305_19646.computableUniformizationSet`,
  `Papers.arxiv_2305_19646.measurableSet_computableUniformizationSet`,
  `Papers.arxiv_2305_19646.isProjectiveSet_computableUniformizationSet`,
  `Papers.arxiv_2305_19646.computable_uniformization`,
  `Papers.arxiv_2305_19646.computable_uniformization_borel`,
  `Papers.arxiv_2305_19646.computable_uniformization_projective`.
* `Papers.arxiv_2305_19646.exists_pointedPerfectTree_computable_rightInverse`,
  `Papers.arxiv_2305_19646.exists_pointedPerfectTree_computable_rightInverse_borel`,
  `Papers.arxiv_2305_19646.exists_pointedPerfectTree_computable_rightInverse_projective`.
* `Papers.arxiv_2305_19646.part1_regressive_measurePreserving`,
  `Papers.arxiv_2305_19646.part1_regressive_measurePreserving_borel`,
  `Papers.arxiv_2305_19646.part1_regressive_measurePreserving_projective`.
* `Papers.arxiv_2305_19646.IsOrdinalInvariant`,
  `Papers.arxiv_2305_19646.IsConstOnConeOrd`,
  `Papers.arxiv_2305_19646.IsOrderPreservingOnConeOrd`,
  `Papers.arxiv_2305_19646.ComputableWellOrder`,
  `Papers.arxiv_2305_19646.omega1CK`,
  `Papers.arxiv_2305_19646.lt_omega1CK_of_computableWellOrder`,
  `Papers.arxiv_2305_19646.omega1CK_lt_omega1`,
  `Papers.arxiv_2305_19646.omega1CK_mono`,
  `Papers.arxiv_2305_19646.isOrdinalInvariant_omega1CK`,
  `Papers.arxiv_2305_19646.exists_lt_omega1CK`,
  `Papers.arxiv_2305_19646.not_isConstOnConeOrd_omega1CK`,
  `Papers.arxiv_2305_19646.not_isConstOnConeOrd_of_ge_omega1CK`,
  `Papers.arxiv_2305_19646.ordinalMin`,
  `Papers.arxiv_2305_19646.IsOrdinalInvariant.orderPreservingOnCone`,
  `Papers.arxiv_2305_19646.isAboveIdOnCone_of_ordinalInvariant`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`, Sections 2.2–2.3, L490–644):
  - Corollary 2.4 (`cor:framework_pointed`, L490–497).
  - Lemma 2.5 (`lemma:framework_computableuniformization`, L501–513).
  - Corollary 2.6 (`cor:framework_invertincreasing`, L517–528).
  - Theorem 2.8 (Martin's theorem for regressive, measure-preserving functions, L562–572).
  - Definition (L591), Example 2.9 (L595), Proposition 2.10 (L607–620),
    Lemma 2.11 (`lemma:framework_ordinal`, L622–643).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Cardinal Descriptive Descriptive.Tree MeasureTheory Ordinal Set
open PaperLib.Oracle.Single TauCeti.Oracle.Single TopologicalSpace Topology

/-! ### 1. Corollary 2.4 (`cor:framework_pointed`): Countable unions and pointed perfect trees -/

/-- If a countable union `⋃ n, A n` is cofinal in the Turing degrees, then at least one piece `A n`
is cofinal (`main.tex:495–497`). -/
theorem exists_isCofinal_of_iUnion {A : ℕ → Set (ℕ → Bool)} (hcof : IsCofinal (⋃ n, A n)) :
    ∃ n : ℕ, IsCofinal (A n) := by
  by_contra! hnot
  choose X hX using fun n ↦ by
    have hn := hnot n
    rw [isCofinal_def] at hn
    push Not at hn
    exact hn
  obtain ⟨y, hyU, hyjoin⟩ := hcof (uniformJoin X)
  obtain ⟨n, hyn⟩ := mem_iUnion.mp hyU
  exact (hX n) y hyn (turingLe_trans (turingLe_uniformJoin X n) hyjoin)

/-- Corollary 2.4 (`cor:framework_pointed`, `main.tex:490`): if `⋃ n, A n` is cofinal and each
`martinPointedPayoff (A n)` is determined, some `A n` contains `[T]` for a pointed perfect `T`. -/
theorem exists_pointedPerfectTree_of_iUnion_cofinal {A : ℕ → Set (ℕ → Bool)}
    (hcof : IsCofinal (⋃ n, A n)) (hdet : ∀ n, IsDetermined (martinPointedPayoff (A n))) :
    ∃ n : ℕ, ∃ T : tree Bool, IsPointedPerfectTree T ∧ body T ⊆ A n := by
  obtain ⟨n, hn⟩ := exists_isCofinal_of_iUnion hcof
  obtain ⟨T, hT, hsub⟩ := martin_pointed_perfect_tree hn (hdet n)
  exact ⟨n, T, hT, hsub⟩

/-- Borel Corollary 2.4 (unconditional under standard Lean axioms). -/
theorem exists_pointedPerfectTree_of_iUnion_cofinal_borel {A : ℕ → Set (ℕ → Bool)}
    (hA : ∀ n, MeasurableSet (A n)) (hcof : IsCofinal (⋃ n, A n)) :
    ∃ n : ℕ, ∃ T : tree Bool, IsPointedPerfectTree T ∧ body T ⊆ A n :=
  exists_pointedPerfectTree_of_iUnion_cofinal hcof fun n ↦
    borel_determinacy (measurableSet_martinPointedPayoff (hA n))

/-- Projective Corollary 2.4 under `Descriptive.ProjectiveDeterminacy`. -/
theorem exists_pointedPerfectTree_of_iUnion_cofinal_projective (hPD : ProjectiveDeterminacy)
    {A : ℕ → Set (ℕ → Bool)} (hA : ∀ n, IsProjectiveSet (A n)) (hcof : IsCofinal (⋃ n, A n)) :
    ∃ n : ℕ, ∃ T : tree Bool, IsPointedPerfectTree T ∧ body T ⊆ A n :=
  exists_pointedPerfectTree_of_iUnion_cofinal hcof fun n ↦
    hPD.isDetermined_of_isProjectiveSet (isProjectiveSet_martinPointedPayoff (hA n))

/-! ### 2. Lemma 2.5 (`lemma:framework_computableuniformization`): Computable uniformization -/

/-- The `c`-uniformization slice `A_c` (`main.tex:512`): reals `x` on which code `c` computes
a total binary real `y : ℕ → Bool` with `(x, y) ∈ R`. -/
def computableUniformizationSet (R : Set ((ℕ → Bool) × (ℕ → Bool))) (c : Code) :
    Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∃ y : ℕ → Bool,
    (∀ n : ℕ, Bool.toNat (y n) ∈ Code.eval (cantorOracle x) c n) ∧ (x, y) ∈ R}

/-- Definitional unfolding of `computableUniformizationSet`. -/
theorem computableUniformizationSet_def (R : Set ((ℕ → Bool) × (ℕ → Bool))) (c : Code) :
    computableUniformizationSet R c =
      {x : ℕ → Bool | ∃ y : ℕ → Bool,
        (∀ n : ℕ, Bool.toNat (y n) ∈ Code.eval (cantorOracle x) c n) ∧ (x, y) ∈ R} := rfl

private def codeTotalCantorSet (c : Code) : Set (ℕ → Bool) :=
  ⋂ n : ℕ, ⋃ b : Bool, ⋃ k : ℕ, ⋃ d ∈ {d : Code.Halt | d.output = Bool.toNat b},
    {x : ℕ → Bool | Code.evaln (Code.partAnswers (cantorOracle x)) k c n = some d}

private theorem measurableSet_codeTotalCantorSet (c : Code) :
    MeasurableSet (codeTotalCantorSet c) := by
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun b ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact (isClopen_evaln_cantor k c n d).2.measurableSet

private noncomputable def evalCodeFun (c : Code) (x : ℕ → Bool) (n : ℕ) : Bool :=
  @decide (1 ∈ Code.eval (cantorOracle x) c n) (Classical.propDecidable _)

private theorem measurable_evalCodeFun (c : Code) : Measurable (evalCodeFun c) := by
  refine measurable_pi_iff.mpr fun n ↦ fun s _ ↦ ?_
  have h1 : IsOpen {x : ℕ → Bool | evalCodeFun c x n = true} := by
    have hEq : {x : ℕ → Bool | evalCodeFun c x n = true} =
        ⋃ k : ℕ, ⋃ d ∈ {d : Code.Halt | d.output = 1},
          {x : ℕ → Bool | Code.evaln (Code.partAnswers (cantorOracle x)) k c n = some d} := by
      ext x
      simp only [evalCodeFun, mem_ofPred_eq, decide_eq_true_eq, mem_iUnion, exists_prop]
      rw [Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle x))
        (fun z w ↦ Code.partAnswers_eq_some_iff)]
      exact exists_congr fun k ↦ exists_congr fun d ↦ and_comm
    rw [hEq]
    exact isOpen_iUnion fun k ↦ isOpen_iUnion fun d ↦ isOpen_iUnion fun _ ↦
      (isClopen_evaln_cantor k c n d).2
  rcases Set.eq_empty_or_nonempty s with rfl | hne
  · simp
  · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> assumption
      rw [hs]; exact MeasurableSet.univ
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
      have hpre : (fun x ↦ evalCodeFun c x n) ⁻¹' {true} =
          {x : ℕ → Bool | evalCodeFun c x n = true} := rfl
      rw [hs, hpre]
      exact h1.measurableSet
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
      have hpre : (fun x ↦ evalCodeFun c x n) ⁻¹' {false} =
          {x : ℕ → Bool | evalCodeFun c x n = true}ᶜ := by
        ext x; cases evalCodeFun c x n <;> simp
      rw [hs, hpre]
      exact h1.isClosed_compl.measurableSet
    · exfalso
      obtain ⟨b, hb⟩ := hne
      cases b <;> contradiction

private theorem computableUniformizationSet_eq_inter (R : Set ((ℕ → Bool) × (ℕ → Bool)))
    (c : Code) :
    computableUniformizationSet R c =
      codeTotalCantorSet c ∩ (fun x : ℕ → Bool ↦ (x, evalCodeFun c x)) ⁻¹' R := by
  ext x
  rw [computableUniformizationSet_def]
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hy_eq : evalCodeFun c x = y := funext fun n ↦ by
      cases hyn : y n with
      | false =>
        have hm0 : 0 ∈ Code.eval (cantorOracle x) c n := by simpa [hyn] using hy n
        have hnot1 : 1 ∉ Code.eval (cantorOracle x) c n := fun hm1 ↦
          absurd (Part.mem_unique hm0 hm1) (by decide)
        simp [evalCodeFun, hnot1]
      | true =>
        have hm1 : 1 ∈ Code.eval (cantorOracle x) c n := by simpa [hyn] using hy n
        simp [evalCodeFun, hm1]
    refine ⟨?_, hy_eq.symm ▸ hxy⟩
    rw [codeTotalCantorSet, mem_iInter]
    intro n
    obtain ⟨k, d, hk, hout⟩ :=
      (Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle x))
        (fun z w ↦ Code.partAnswers_eq_some_iff)).mp (hy n)
    exact mem_iUnion.mpr ⟨y n, mem_iUnion.mpr ⟨k, mem_iUnion.mpr
      ⟨d, mem_iUnion.mpr ⟨hout, hk⟩⟩⟩⟩
  · rintro ⟨hx_dom, hxR⟩
    refine ⟨evalCodeFun c x, fun n ↦ ?_, hxR⟩
    rw [codeTotalCantorSet, mem_iInter] at hx_dom
    obtain ⟨b, hbn⟩ := mem_iUnion.mp (hx_dom n)
    obtain ⟨k, hkn⟩ := mem_iUnion.mp hbn
    obtain ⟨d, hdn⟩ := mem_iUnion.mp hkn
    obtain ⟨hdb, hk⟩ := mem_iUnion.mp hdn
    have hmem : Bool.toNat b ∈ Code.eval (cantorOracle x) c n :=
      (Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle x))
        (fun z w ↦ Code.partAnswers_eq_some_iff)).mpr ⟨k, d, hk, hdb⟩
    cases b
    · have hnot1 : 1 ∉ Code.eval (cantorOracle x) c n := fun hm1 ↦
        absurd (Part.mem_unique hmem hm1) (by decide)
      simpa [evalCodeFun, hnot1] using hmem
    · have hdec : @decide (1 ∈ Code.eval (cantorOracle x) c n) (Classical.propDecidable _) =
          true := @decide_eq_true _ (Classical.propDecidable _) hmem
      simpa only [evalCodeFun, hdec] using hmem

/-- If `R ⊆ 2^ω × 2^ω` is Borel, then `computableUniformizationSet R c` is Borel. -/
theorem measurableSet_computableUniformizationSet {R : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hR : MeasurableSet R) (c : Code) : MeasurableSet (computableUniformizationSet R c) := by
  rw [computableUniformizationSet_eq_inter]
  exact (measurableSet_codeTotalCantorSet c).inter
    (hR.preimage (measurable_id.prodMk (measurable_evalCodeFun c)))

/-- If `R ⊆ 2^ω × 2^ω` is projective, then `computableUniformizationSet R c` is projective. -/
theorem isProjectiveSet_computableUniformizationSet {R : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hR : IsProjectiveSet R) (c : Code) : IsProjectiveSet (computableUniformizationSet R c) := by
  obtain ⟨n, hn, hRn⟩ := hR
  rw [computableUniformizationSet_eq_inter]
  have hdom : IsProjectiveSigma n (codeTotalCantorSet c) :=
    (measurableSet_iff_isProjectiveDelta_one.mp (measurableSet_codeTotalCantorSet c)).1.mono hn
  have hgraph : MeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) | evalCodeFun c p.1 = p.2} :=
    measurableSet_eq_fun ((measurable_evalCodeFun c).comp measurable_fst) measurable_snd
  have hgraph_n : IsProjectiveSigma n
      {p : (ℕ → Bool) × (ℕ → Bool) | evalCodeFun c p.1 = p.2} :=
    (measurableSet_iff_isProjectiveDelta_one.mp hgraph).1.mono hn
  have hpre_eq : (fun x : ℕ → Bool ↦ (x, evalCodeFun c x)) ⁻¹' R =
      {x : ℕ → Bool | ∃ y : ℕ → Bool,
        (x, y) ∈ {p : (ℕ → Bool) × (ℕ → Bool) | evalCodeFun c p.1 = p.2} ∩ R} := by
    ext x; simp [eq_comm]
  have hpre_n : IsProjectiveSigma n ((fun x : ℕ → Bool ↦ (x, evalCodeFun c x)) ⁻¹' R) := by
    rw [hpre_eq]
    exact (hgraph_n.inter hRn).setOf_exists_of_polish
  exact ⟨n, hn, hdom.inter hpre_n⟩

/-- Lemma 2.5 (`lemma:framework_computableuniformization`, `main.tex:501`, Computable
uniformization lemma): if `R ⊆ ≤_T⁻¹` has cofinal domain and each `computableUniformizationSet R c`
has a determined Martin game, then there exist a pointed perfect tree `T` and a computable choice
function `g` on `[T]` uniformizing `R`. -/
theorem computable_uniformization {R : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hdom : IsCofinal (Prod.fst '' R)) (hle : ∀ p ∈ R, turingLe p.2 p.1)
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff (computableUniformizationSet R c))) :
    ∃ T : tree Bool, ∃ g : (ℕ → Bool) → (ℕ → Bool),
      IsPointedPerfectTree T ∧ IsComputableOn (body T) g ∧
      ∀ x ∈ body T, (x, g x) ∈ R := by
  classical
  have hsub_cof : IsCofinal (⋃ c : Code, computableUniformizationSet R c) := by
    intro a
    obtain ⟨x, ⟨⟨x', y⟩, hmem, rfl⟩, hax⟩ := hdom a
    obtain ⟨c, hc⟩ := turingLe_iff_exists_code.mp (hle (x', y) hmem)
    exact ⟨x', mem_iUnion.mpr ⟨c, y, hc, hmem⟩, hax⟩
  let e : ℕ ≃ Code := (Denumerable.eqv Code).symm
  have hU_eq : (⋃ c : Code, computableUniformizationSet R c) =
      ⋃ n : ℕ, computableUniformizationSet R (e n) := by
    ext x; simp only [mem_iUnion]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨e.symm c, by simpa using hc⟩, fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩⟩
  rw [hU_eq] at hsub_cof
  obtain ⟨n, T, hT, hsub⟩ :=
    exists_pointedPerfectTree_of_iUnion_cofinal hsub_cof fun n ↦ hdet (e n)
  let c := e n
  let g : (ℕ → Bool) → (ℕ → Bool) := fun x ↦
    if hx : x ∈ body T then (hsub hx).choose else zeroReal
  refine ⟨T, g, hT, ⟨c, fun x hx m ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hgx : g x = (hsub hx).choose := dite_eq_left hx
    rw [hgx]
    exact (hsub hx).choose_spec.1 m
  · have hgx : g x = (hsub hx).choose := dite_eq_left hx
    rw [hgx]
    exact (hsub hx).choose_spec.2

/-- Borel Computable Uniformization Lemma (unconditional under standard Lean axioms). -/
theorem computable_uniformization_borel {R : Set ((ℕ → Bool) × (ℕ → Bool))} (hR : MeasurableSet R)
    (hdom : IsCofinal (Prod.fst '' R)) (hle : ∀ p ∈ R, turingLe p.2 p.1) :
    ∃ T : tree Bool, ∃ g : (ℕ → Bool) → (ℕ → Bool),
      IsPointedPerfectTree T ∧ IsComputableOn (body T) g ∧
      ∀ x ∈ body T, (x, g x) ∈ R :=
  computable_uniformization hdom hle fun c ↦ borel_determinacy
    (measurableSet_martinPointedPayoff (measurableSet_computableUniformizationSet hR c))

/-- Projective Computable Uniformization Lemma under `Descriptive.ProjectiveDeterminacy`. -/
theorem computable_uniformization_projective (hPD : ProjectiveDeterminacy)
    {R : Set ((ℕ → Bool) × (ℕ → Bool))} (hR : IsProjectiveSet R)
    (hdom : IsCofinal (Prod.fst '' R)) (hle : ∀ p ∈ R, turingLe p.2 p.1) :
    ∃ T : tree Bool, ∃ g : (ℕ → Bool) → (ℕ → Bool),
      IsPointedPerfectTree T ∧ IsComputableOn (body T) g ∧
      ∀ x ∈ body T, (x, g x) ∈ R :=
  computable_uniformization hdom hle fun c ↦
    hPD.isDetermined_of_isProjectiveSet
      (isProjectiveSet_martinPointedPayoff (isProjectiveSet_computableUniformizationSet hR c))

/-! ### 3. Corollary 2.6 (`cor:framework_invertincreasing`): Computable right inverses -/

private theorem invertIncreasing_dom_cofinal {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinc : ∀ x, turingLe x (f x)) :
    IsCofinal (Prod.fst '' {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f p.2}) :=
  fun a ↦ ⟨f a, ⟨(f a, a), rfl, rfl⟩, hinc a⟩

/-- Corollary 2.6 (`cor:framework_invertincreasing`, `main.tex:517`): if `f(x) ≥_T x` everywhere
and the uniformization payoff games for `{p | p.1 = f p.2}` are determined, then `f` has a
computable right inverse `g` on `[T]` for some pointed perfect tree `T`. -/
theorem exists_pointedPerfectTree_computable_rightInverse {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinc : ∀ x, turingLe x (f x))
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f p.2} c))) :
    ∃ T : tree Bool, ∃ g : (ℕ → Bool) → (ℕ → Bool),
      IsPointedPerfectTree T ∧ IsComputableOn (body T) g ∧
      ∀ x ∈ body T, f (g x) = x := by
  obtain ⟨T, g, hT, hg, hmem⟩ := computable_uniformization (invertIncreasing_dom_cofinal hinc)
    (fun ⟨x, y⟩ hxy ↦ by dsimp only [mem_ofPred_eq] at hxy; rw [hxy]; exact hinc y) hdet
  exact ⟨T, g, hT, hg, fun x hx ↦ (hmem x hx).symm⟩

/-- Borel Corollary 2.6 (unconditional under standard Lean axioms). -/
theorem exists_pointedPerfectTree_computable_rightInverse_borel {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hinc : ∀ x, turingLe x (f x)) :
    ∃ T : tree Bool, ∃ g : (ℕ → Bool) → (ℕ → Bool),
      IsPointedPerfectTree T ∧ IsComputableOn (body T) g ∧
      ∀ x ∈ body T, f (g x) = x :=
  exists_pointedPerfectTree_computable_rightInverse hinc fun c ↦
    borel_determinacy <| measurableSet_martinPointedPayoff <|
      measurableSet_computableUniformizationSet
        (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)) c

/-- Projective Corollary 2.6 under `Descriptive.ProjectiveDeterminacy`. -/
theorem exists_pointedPerfectTree_computable_rightInverse_projective (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hinc : ∀ x, turingLe x (f x)) :
    ∃ T : tree Bool, ∃ g : (ℕ → Bool) → (ℕ → Bool),
      IsPointedPerfectTree T ∧ IsComputableOn (body T) g ∧
      ∀ x ∈ body T, f (g x) = x := by
  rw [isProjectiveFun_def] at hf
  have hR : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f p.2} := by
    have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f p.2} =
        Prod.swap ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2} := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hEq]
    exact hf.preimage continuous_swap
  exact exists_pointedPerfectTree_computable_rightInverse hinc fun c ↦
    hPD.isDetermined_of_isProjectiveSet
      (isProjectiveSet_martinPointedPayoff (isProjectiveSet_computableUniformizationSet hR c))

/-! ### 4. Theorem 2.8: Martin's theorem for regressive, measure-preserving functions -/

/-- Theorem 2.8 (`main.tex:562`, Martin's theorem for regressive, measure-preserving functions):
any Turing-invariant, regressive, measure-preserving `f : 2^ω → 2^ω` (whose uniformization payoffs
on `graph(f)` are determined) is above the identity on a cone (`main.tex:566–572`). -/
theorem part1_regressive_measurePreserving {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsTuringInvariant f) (hreg : IsRegressive f) (hmp : IsMeasurePreserving f)
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.2 = f p.1} c))) :
    IsAboveIdOnCone f := by
  let R : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | p.2 = f p.1}
  have hdom : IsCofinal (Prod.fst '' R) := fun a ↦ ⟨a, ⟨(a, f a), rfl, rfl⟩, turingLe_refl a⟩
  have hle : ∀ p ∈ R, turingLe p.2 p.1 := fun ⟨x, y⟩ hxy ↦ by
    dsimp only [R, mem_ofPred_eq] at hxy
    rw [hxy]
    exact hreg x
  obtain ⟨T, g, hT, ⟨c, hc⟩, hmem⟩ := computable_uniformization hdom hle hdet
  have hf_comp : IsComputableOn (body T) f := ⟨c, fun x hx n ↦ by
    have hgx : g x = f x := hmem x hx
    simpa [hgx] using hc x hx n⟩
  obtain ⟨S, hST, hS, hcase⟩ := exists_pointedPerfectTree_const_or_injOn hT hf_comp
  rcases hcase with hconst | hinj
  · exfalso
    obtain ⟨x₀, hx₀⟩ := hS.1.nonempty_body
    refine hmp.not_isConstOnCone ⟨f x₀, treeToCantor S, fun x hx ↦ ?_⟩
    obtain ⟨y, hyS, hxy⟩ := hS.exists_mem_body_turingEquiv hx
    exact turingEquiv_trans (hinv hxy) (by rw [hconst y hyS x₀ hx₀])
  · exact isAboveIdOnCone_of_pointedPerfectTree_computable_injOn hinv hmp hS
      ⟨c, fun x hx n ↦ hc x (body_mono hST hx) n |> fun h ↦ by
        have hgx : g x = f x := hmem x (body_mono hST hx)
        simpa [hgx] using h⟩ hinj fun x _ ↦ turingLe_refl (f x)

/-- Borel Theorem 2.8 (unconditional under standard Lean axioms). -/
theorem part1_regressive_measurePreserving_borel {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hinv : IsTuringInvariant f) (hreg : IsRegressive f)
    (hmp : IsMeasurePreserving f) : IsAboveIdOnCone f :=
  part1_regressive_measurePreserving hinv hreg hmp fun c ↦
    borel_determinacy <| measurableSet_martinPointedPayoff <|
      measurableSet_computableUniformizationSet
        (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)) c

/-- Projective Theorem 2.8 under `Descriptive.ProjectiveDeterminacy`. -/
theorem part1_regressive_measurePreserving_projective (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f)
    (hreg : IsRegressive f) (hmp : IsMeasurePreserving f) : IsAboveIdOnCone f := by
  rw [isProjectiveFun_def] at hf
  have hR : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | p.2 = f p.1} := by
    have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | p.2 = f p.1} =
        {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2} := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hEq]
    exact hf
  exact part1_regressive_measurePreserving hinv hreg hmp fun c ↦
    hPD.isDetermined_of_isProjectiveSet
      (isProjectiveSet_martinPointedPayoff (isProjectiveSet_computableUniformizationSet hR c))

/-! ### 5. Section 2.3: Ordinal invariants, Church–Kleene $\omega_1^x$, and Lemma 2.11 -/

universe u

/-- An **ordinal invariant** (`main.tex:591`): a Turing-invariant map `α : 2^ω → Ordinal`. -/
def IsOrdinalInvariant (α : (ℕ → Bool) → Ordinal.{u}) : Prop :=
  ∀ ⦃x y : ℕ → Bool⦄, turingEquiv x y → α x = α y

/-- Definitional unfolding of `IsOrdinalInvariant`. -/
theorem isOrdinalInvariant_def (α : (ℕ → Bool) → Ordinal.{u}) :
    IsOrdinalInvariant α = ∀ ⦃x y : ℕ → Bool⦄, turingEquiv x y → α x = α y := rfl

/-- An ordinal-valued map `α : 2^ω → Ordinal` is **constant on a cone** (`main.tex:601`). -/
def IsConstOnConeOrd (α : (ℕ → Bool) → Ordinal.{u}) : Prop :=
  ∃ c : Ordinal.{u}, ∃ a : ℕ → Bool, ∀ x : ℕ → Bool, turingLe a x → α x = c

/-- Definitional unfolding of `IsConstOnConeOrd`. -/
theorem isConstOnConeOrd_def (α : (ℕ → Bool) → Ordinal.{u}) :
    IsConstOnConeOrd α =
      ∃ c : Ordinal.{u}, ∃ a : ℕ → Bool, ∀ x : ℕ → Bool, turingLe a x → α x = c := rfl

/-- An ordinal-valued map `α : 2^ω → Ordinal` is **order-preserving on a cone** (`main.tex:608`). -/
def IsOrderPreservingOnConeOrd (α : (ℕ → Bool) → Ordinal.{u}) : Prop :=
  ∃ a : ℕ → Bool, ∀ x y : ℕ → Bool, turingLe a x → turingLe a y → turingLe x y → α x ≤ α y

/-- Definitional unfolding of `IsOrderPreservingOnConeOrd`. -/
theorem isOrderPreservingOnConeOrd_def (α : (ℕ → Bool) → Ordinal.{u}) :
    IsOrderPreservingOnConeOrd α =
      ∃ a : ℕ → Bool, ∀ x y : ℕ → Bool,
        turingLe a x → turingLe a y → turingLe x y → α x ≤ α y := rfl

/-- A relation `r : ℕ → ℕ → Prop` is an **`x`-computable well-order** if it is a well-order on `ℕ`
whose Boolean indicator is computable from `cantorOracle x`. -/
def ComputableWellOrder (x : ℕ → Bool) (r : ℕ → ℕ → Prop) : Prop :=
  IsWellOrder ℕ r ∧
    ComputableIn {cantorOracle x} (fun p : ℕ × ℕ ↦ @decide (r p.1 p.2) (Classical.propDecidable _))

/-- Definitional unfolding of `ComputableWellOrder`. -/
theorem computableWellOrder_def (x : ℕ → Bool) (r : ℕ → ℕ → Prop) :
    ComputableWellOrder x r =
      (IsWellOrder ℕ r ∧
        ComputableIn {cantorOracle x}
          (fun p : ℕ × ℕ ↦ @decide (r p.1 p.2) (Classical.propDecidable _))) := rfl

/-- **Church–Kleene $\omega_1^x$** (Example 2.9, `main.tex:595`): the least ordinal with no
`x`-computable presentation on `ℕ`, equivalently the supremum of order types of `x`-computable
well-orders on `ℕ`. -/
noncomputable def omega1CK (x : ℕ → Bool) : Ordinal.{0} :=
  sSup {β : Ordinal.{0} | ∃ r : ℕ → ℕ → Prop, ∃ hr : ComputableWellOrder x r,
    β = @Ordinal.type ℕ r hr.1}

/-- Definitional unfolding of `omega1CK`. -/
theorem omega1CK_def (x : ℕ → Bool) :
    omega1CK x =
      sSup {β : Ordinal.{0} | ∃ r : ℕ → ℕ → Prop, ∃ hr : ComputableWellOrder x r,
        β = @Ordinal.type ℕ r hr.1} :=
  rfl

private theorem computableIn_of_turingLe' {x y : ℕ → Bool} (h : turingLe x y)
    {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : ComputableIn {cantorOracle x} f) : ComputableIn {cantorOracle y} f :=
  hf.subst fun _ hg ↦ (Set.mem_singleton_iff.mp hg) ▸ turingLe_iff_oracle.mp h

private theorem ordinalType_lt_omega1_of_nat (r : ℕ → ℕ → Prop) [IsWellOrder ℕ r] :
    Ordinal.type r < (Cardinal.aleph 1).ord := by
  rw [Cardinal.ord_aleph, lt_omega_iff_card_lt, Ordinal.card_type, Cardinal.mk_nat]
  exact Cardinal.aleph0_lt_aleph_one

private theorem bddAbove_computableWellOrder_types (x : ℕ → Bool) :
    BddAbove {β : Ordinal.{0} | ∃ r : ℕ → ℕ → Prop, ∃ hr : ComputableWellOrder x r,
      β = @Ordinal.type ℕ r hr.1} :=
  ⟨(Cardinal.aleph 1).ord, fun _ ⟨r, hr, hEq⟩ ↦
    (hEq ▸ @ordinalType_lt_omega1_of_nat r hr.1).le⟩

/-- Every `x`-computable well-order on `ℕ` has order type strictly below `omega1CK x`. -/
theorem lt_omega1CK_of_computableWellOrder {x : ℕ → Bool} {r : ℕ → ℕ → Prop}
    (hr : ComputableWellOrder x r) : @Ordinal.type ℕ r hr.1 < omega1CK x := by
  classical
  have hwo : IsWellOrder ℕ r := hr.1
  let e : ℕ ≃ ℕ ⊕ Unit :=
    { toFun := fun n ↦ match n with | 0 => Sum.inr () | k + 1 => Sum.inl k
      invFun := fun s ↦ match s with | Sum.inl k => k + 1 | Sum.inr () => 0
      left_inv := fun n ↦ by cases n <;> rfl
      right_inv := fun s ↦ by rcases s with k | ⟨⟩ <;> rfl }
  let r' : ℕ → ℕ → Prop := e ⁻¹'o Sum.Lex r emptyRelation
  have hwoLex : IsWellOrder (ℕ ⊕ Unit) (Sum.Lex r emptyRelation) :=
    @Sum.instIsWellOrderLex ℕ Unit r emptyRelation hwo inferInstance
  have hwo' : IsWellOrder ℕ r' :=
    @RelEmbedding.isWellOrder _ _ _ _
      (RelIso.preimage e (Sum.Lex r emptyRelation)).toRelEmbedding hwoLex
  have hr'_type : @Ordinal.type ℕ r' hwo' = @Ordinal.type ℕ r hwo + 1 := by
    have h1 : @Ordinal.type ℕ r' hwo' =
        @Ordinal.type (ℕ ⊕ Unit) (Sum.Lex r emptyRelation) hwoLex :=
      @Ordinal.type_preimage (ℕ ⊕ Unit) ℕ (Sum.Lex r emptyRelation) hwoLex e
    rw [h1, @Ordinal.type_sum_lex ℕ Unit r emptyRelation hwo inferInstance]
    rfl
  have hr'_comp : ComputableWellOrder x r' := by
    refine ⟨hwo', ?_⟩
    let decR : ℕ × ℕ → Bool := fun p ↦ @decide (r p.1 p.2) (Classical.propDecidable _)
    let f' : ℕ × ℕ → Bool := fun ⟨a, b⟩ ↦
      if a = 0 then false
      else if b = 0 then true
      else decR (a - 1, b - 1)
    have hf'_comp : ComputableIn {cantorOracle x} f' := by
      have hc1 : ComputableIn {cantorOracle x} (fun p : ℕ × ℕ ↦ decide (p.1 = 0)) :=
        (PrimrecPred.decide (Primrec.eq.comp Primrec.fst (Primrec.const 0))).computableIn
      have hc2 : ComputableIn {cantorOracle x} (fun p : ℕ × ℕ ↦ decide (p.2 = 0)) :=
        (PrimrecPred.decide (Primrec.eq.comp Primrec.snd (Primrec.const 0))).computableIn
      have hr1 : ComputableIn {cantorOracle x} (fun p : ℕ × ℕ ↦ decR (p.1 - 1, p.2 - 1)) :=
        hr.2.comp ((Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair
          (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).computableIn
      have hcond1 := (Primrec.cond Primrec.fst (Primrec.const true)
        Primrec.snd).computableIn.comp (hc2.pair hr1)
      have hcond2 := (Primrec.cond Primrec.fst (Primrec.const false)
        Primrec.snd).computableIn.comp (hc1.pair hcond1)
      refine RecursiveIn.of_eq hcond2 fun ⟨a, b⟩ ↦ congrArg Part.some ?_
      cases a <;> cases b <;> rfl
    refine RecursiveIn.of_eq hf'_comp fun ⟨a, b⟩ ↦ congrArg Part.some ?_
    cases a with
    | zero =>
      have hn : ¬ r' 0 b := fun h ↦ by cases b <;> simp [r', e] at h
      simp [f', hn]
    | succ i =>
      cases b with
      | zero =>
        have hy : r' (i + 1) 0 := by simp [r', e]
        simp [f', hy]
      | succ j =>
        have hiff : r' (i + 1) (j + 1) ↔ r i j := by simp [r', e]
        simp [f', decR, hiff]
  have hle : @Ordinal.type ℕ r hwo + 1 ≤ omega1CK x := by
    rw [omega1CK_def]
    refine le_csSup (bddAbove_computableWellOrder_types x) ⟨r', hr'_comp, ?_⟩
    exact hr'_type.symm
  exact (Order.lt_add_one_iff.mpr le_rfl).trans_le hle

/-- Church–Kleene $\omega_1^x$ is always a countable ordinal (`omega1CK x < ω₁`). -/
theorem omega1CK_lt_omega1 (x : ℕ → Bool) : omega1CK x < (Cardinal.aleph 1).ord := by
  classical
  let f : Code → Ordinal.{0} := fun c ↦
    if h : ∃ r : ℕ → ℕ → Prop, IsWellOrder ℕ r ∧
        Code.eval (cantorOracle x) c =
          fun p : ℕ ↦ Part.some (Bool.toNat (@decide (r p.unpair.1 p.unpair.2)
            (Classical.propDecidable _)))
    then @Ordinal.type ℕ h.choose h.choose_spec.1 else 0
  have hf_lt : ∀ c : Code, f c < (Cardinal.aleph 1).ord := fun c ↦ by
    by_cases h : ∃ r : ℕ → ℕ → Prop, IsWellOrder ℕ r ∧
        Code.eval (cantorOracle x) c =
          fun p : ℕ ↦ Part.some (Bool.toNat (@decide (r p.unpair.1 p.unpair.2)
            (Classical.propDecidable _)))
    · simp only [f, dite_eq_left h]
      exact @ordinalType_lt_omega1_of_nat h.choose h.choose_spec.1
    · simp only [f, dite_eq_right h, Cardinal.ord_aleph]
      exact Ordinal.omega_pos 1
  have hsup_lt : (⨆ c : Code, f c) < (Cardinal.aleph 1).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun c ↦ by simpa [Cardinal.ord_aleph] using hf_lt c
  have hle_sup : omega1CK x ≤ ⨆ c : Code, f c := by
    rw [omega1CK_def]
    refine csSup_le' fun β ⟨r, hr, hβ⟩ ↦ ?_
    have hcomp : ComputableIn {cantorOracle x}
        (fun p : ℕ ↦ Bool.toNat (@decide (r p.unpair.1 p.unpair.2)
          (Classical.propDecidable _))) :=
      ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
        (hr.2.comp Primrec.unpair.computableIn)).of_eq fun p ↦ by
          cases @decide (r p.unpair.1 p.unpair.2) (Classical.propDecidable _) <;> rfl
    have hrec : Nat.RecursiveIn {cantorOracle x}
        (fun p : ℕ ↦ Part.some (Bool.toNat (@decide (r p.unpair.1 p.unpair.2)
          (Classical.propDecidable _)))) := by
      simpa [ComputableIn, RecursiveIn, Part.map_id'] using hcomp
    obtain ⟨c, hc⟩ := Code.exists_code_of_recursiveIn hrec
    have hex : ∃ r₀ : ℕ → ℕ → Prop, IsWellOrder ℕ r₀ ∧
        Code.eval (cantorOracle x) c =
          fun p : ℕ ↦ Part.some (Bool.toNat (@decide (r₀ p.unpair.1 p.unpair.2)
            (Classical.propDecidable _))) := ⟨r, hr.1, hc⟩
    have hr_eq : hex.choose = r := by
      ext a b
      have hp := congrFun (hc.symm.trans hex.choose_spec.2) (Nat.pair a b)
      simp only [Nat.unpair_pair, Part.some_inj] at hp
      by_cases h1 : hex.choose a b <;> by_cases h2 : r a b <;> simp_all
    have hfc_eq : f c = @Ordinal.type ℕ r hr.1 := by
      simp only [f, dite_eq_left hex]
      have hsub : ∀ {s₁ s₂ : ℕ → ℕ → Prop} (hs : s₁ = s₂)
          (w₁ : IsWellOrder ℕ s₁) (w₂ : IsWellOrder ℕ s₂),
          @Ordinal.type ℕ s₁ w₁ = @Ordinal.type ℕ s₂ w₂ := by
        rintro s _ rfl w₁ w₂
        rw [Subsingleton.elim w₁ w₂]
      exact hsub hr_eq hex.choose_spec.1 hr.1
    rw [hβ, ← hfc_eq]
    exact Ordinal.le_iSup f c
  exact hle_sup.trans_lt hsup_lt

/-- Monotonicity of Church–Kleene $\omega_1^x$: if `x ≤_T y`, then `omega1CK x ≤ omega1CK y`. -/
theorem omega1CK_mono {x y : ℕ → Bool} (h : turingLe x y) : omega1CK x ≤ omega1CK y := by
  rw [omega1CK_def, omega1CK_def]
  refine csSup_le' fun β ⟨r, hr, hβ⟩ ↦ ?_
  have hry : ComputableWellOrder y r := ⟨hr.1, computableIn_of_turingLe' h hr.2⟩
  exact le_csSup (bddAbove_computableWellOrder_types y) ⟨r, hry, hβ⟩

/-- Example 2.9 (`main.tex:595`): $x \mapsto \omega_1^x$ is an ordinal invariant. -/
theorem isOrdinalInvariant_omega1CK : IsOrdinalInvariant omega1CK := fun _ _ hxy ↦
  le_antisymm (omega1CK_mono (turingEquiv_iff.mp hxy).1)
    (omega1CK_mono (turingEquiv_iff.mp hxy).2)

/-- Every countable ordinal `β < ω₁` is strictly below `omega1CK x` for some real `x : ℕ → Bool`. -/
theorem exists_lt_omega1CK (β : Ordinal.{0}) (hβ : β < (Cardinal.aleph 1).ord) :
    ∃ x : ℕ → Bool, β < omega1CK x := by
  classical
  have hβ_om : β < ω₁ := by rwa [Cardinal.ord_aleph] at hβ
  have hbw_lt : β + ω < ω₁ :=
    Ordinal.isPrincipal_add_omega 1 hβ_om Ordinal.omega0_lt_omega_one
  have hinf : Infinite (β + ω).ToType := by
    rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_toType, Ordinal.aleph0_le_card]
    exact le_add_self
  have hcnt : Countable (β + ω).ToType := Cardinal.countable_toType_of_lt_omega_one hbw_lt
  obtain ⟨den⟩ := nonempty_denumerable (β + ω).ToType
  let e : ℕ ≃ (β + ω).ToType := (Denumerable.eqv (β + ω).ToType).symm
  let r : ℕ → ℕ → Prop := fun a b ↦ e a < e b
  have hwo : IsWellOrder ℕ r :=
    (RelIso.preimage e
      ((· < ·) : (β + ω).ToType → (β + ω).ToType → Prop)).toRelEmbedding.isWellOrder
  let x : ℕ → Bool := fun k ↦ @decide (r k.unpair.1 k.unpair.2) (Classical.propDecidable _)
  have hx_comp : ComputableWellOrder x r := by
    refine ⟨hwo, ?_⟩
    have hcomp := (turingLe_iff_computableIn.mp (turingLe_refl x)).comp
      Primrec₂.natPair.computableIn
    refine RecursiveIn.of_eq hcomp fun ⟨a, b⟩ ↦ congrArg Part.some ?_
    simp [x, Nat.unpair_pair]
  have hr_type : @Ordinal.type ℕ r hx_comp.1 = β + ω := by
    have h1 : @Ordinal.type ℕ r hx_comp.1 =
        @Ordinal.type (β + ω).ToType (· < ·) inferInstance :=
      @Ordinal.type_preimage (β + ω).ToType ℕ (· < ·) inferInstance e
    rw [h1]
    exact Ordinal.type_toType (β + ω)
  have hlt : β < @Ordinal.type ℕ r hx_comp.1 := by
    rw [hr_type]
    exact lt_add_of_pos_right β Ordinal.omega0_pos
  exact ⟨x, hlt.trans (lt_omega1CK_of_computableWellOrder hx_comp)⟩

/-- Example 2.9 (`main.tex:595, 601`): `omega1CK` is not constant on any cone. -/
theorem not_isConstOnConeOrd_omega1CK : ¬ IsConstOnConeOrd omega1CK := by
  rintro ⟨c, a, ha⟩
  rcases lt_or_ge c (Cardinal.aleph 1).ord with hc | hc
  · obtain ⟨y, hy⟩ := exists_lt_omega1CK c hc
    have h1 : omega1CK (turingJoin a y) = c := ha _ (turingLe_turingJoin_left a y)
    have h2 : omega1CK y ≤ omega1CK (turingJoin a y) :=
      omega1CK_mono (turingLe_turingJoin_right a y)
    exact hy.not_ge (h1 ▸ h2)
  · exact (omega1CK_lt_omega1 a).not_ge ((ha a (turingLe_refl a)) ▸ hc)

/-- Any ordinal map bounded below by `omega1CK` and taking values in countable ordinals `< ω₁`
is not constant on any cone. -/
theorem not_isConstOnConeOrd_of_ge_omega1CK {α : (ℕ → Bool) → Ordinal.{0}}
    (hge : ∀ x, omega1CK x ≤ α x) (hlt : ∀ x, α x < (Cardinal.aleph 1).ord) :
    ¬ IsConstOnConeOrd α := by
  rintro ⟨c, a, ha⟩
  have hc : c < (Cardinal.aleph 1).ord := (ha a (turingLe_refl a)) ▸ hlt a
  obtain ⟨y, hy⟩ := exists_lt_omega1CK c hc
  have h1 : α (turingJoin a y) = c := ha _ (turingLe_turingJoin_left a y)
  have h2 : omega1CK y ≤ α (turingJoin a y) :=
    (omega1CK_mono (turingLe_turingJoin_right a y)).trans (hge _)
  exact hy.not_ge (h1 ▸ h2)

/-- The minimum value `α_min(x) = min {α(y) | y ≥_T x}` (`main.tex:615–617`). -/
noncomputable def ordinalMin (α : (ℕ → Bool) → Ordinal.{u}) (x : ℕ → Bool) : Ordinal.{u} :=
  sInf {β : Ordinal.{u} | ∃ y : ℕ → Bool, turingLe x y ∧ α y = β}

/-- Definitional unfolding of `ordinalMin`. -/
theorem ordinalMin_def (α : (ℕ → Bool) → Ordinal.{u}) (x : ℕ → Bool) :
    ordinalMin α x = sInf {β : Ordinal.{u} | ∃ y : ℕ → Bool, turingLe x y ∧ α y = β} := rfl

private theorem ordinalMin_mono (α : (ℕ → Bool) → Ordinal.{u}) {x y : ℕ → Bool}
    (hxy : turingLe x y) : ordinalMin α x ≤ ordinalMin α y := by
  rw [ordinalMin_def, ordinalMin_def]
  exact csInf_le_csInf' ⟨α y, y, turingLe_refl y, rfl⟩
    fun β ⟨z, hyz, hz⟩ ↦ ⟨z, turingLe_trans hxy hyz, hz⟩

/-- Proposition 2.10 (`main.tex:607–620`): every ordinal invariant whose minimal-value locus
`{x | α x = ordinalMin α x}` has a determined Martin game is order-preserving on a cone. -/
theorem IsOrdinalInvariant.orderPreservingOnCone {α : (ℕ → Bool) → Ordinal.{u}}
    (hα : IsOrdinalInvariant α)
    (hdet : IsDetermined (martinPointedPayoff {x : ℕ → Bool | α x = ordinalMin α x})) :
    IsOrderPreservingOnConeOrd α := by
  have hcof : IsCofinal {x : ℕ → Bool | α x = ordinalMin α x} := fun a ↦ by
    have hne : {β : Ordinal.{u} | ∃ y : ℕ → Bool, turingLe a y ∧ α y = β}.Nonempty :=
      ⟨α a, a, turingLe_refl a, rfl⟩
    obtain ⟨y, hay, hy⟩ := csInf_mem hne
    have hy_min : α y = ordinalMin α y := by
      refine le_antisymm ?_ ?_
      · calc
          α y = ordinalMin α a := hy.trans (ordinalMin_def α a).symm
          _ ≤ ordinalMin α y := ordinalMin_mono α hay
      · rw [ordinalMin_def]
        exact csInf_le' ⟨y, turingLe_refl y, rfl⟩
    exact ⟨y, hy_min, hay⟩
  obtain ⟨T, hT, hsub⟩ := martin_pointed_perfect_tree hcof hdet
  refine ⟨treeToCantor T, fun x y hx hy hxy ↦ ?_⟩
  obtain ⟨x', hx'T, hxx'⟩ := hT.exists_mem_body_turingEquiv hx
  obtain ⟨y', hy'T, hyy'⟩ := hT.exists_mem_body_turingEquiv hy
  have hx'y' : turingLe x' y' :=
    turingLe_trans (turingEquiv_iff.mp hxx').2
      (turingLe_trans hxy (turingEquiv_iff.mp hyy').1)
  have h1 : α x = α x' := hα hxx'
  have h2 : α y = α y' := hα hyy'
  have hmx : α x' = ordinalMin α x' := hsub hx'T
  have hmy : α y' = ordinalMin α y' := hsub hy'T
  rw [h1, h2, hmx, hmy]
  exact ordinalMin_mono α hx'y'

/-- Lemma 2.11 (`lemma:framework_ordinal`, `main.tex:622–643`): if `f` is Turing-invariant and
measure-preserving, and `α` is an ordinal invariant not constant on any cone such that cofinally
many `x` have `y ≤_T x, f(x)` with `α(x) = α(y)` (with determined uniformization payoffs), then
`f` is above the identity on a cone. -/
theorem isAboveIdOnCone_of_ordinalInvariant {f : (ℕ → Bool) → (ℕ → Bool)}
    {α : (ℕ → Bool) → Ordinal.{u}} (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f)
    (hα_inv : IsOrdinalInvariant α) (hα_nc : ¬ IsConstOnConeOrd α)
    (hcof : IsCofinal {x : ℕ → Bool | ∃ y : ℕ → Bool,
      turingLe y x ∧ turingLe y (f x) ∧ α x = α y})
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff (computableUniformizationSet
      {p : (ℕ → Bool) × (ℕ → Bool) |
        turingLe p.2 p.1 ∧ turingLe p.2 (f p.1) ∧ α p.1 = α p.2} c))) :
    IsAboveIdOnCone f := by
  let R : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | turingLe p.2 p.1 ∧ turingLe p.2 (f p.1) ∧ α p.1 = α p.2}
  have hdom : IsCofinal (Prod.fst '' R) := fun a ↦ by
    obtain ⟨x, ⟨y, hyx, hyfx, hαxy⟩, hax⟩ := hcof a
    exact ⟨x, ⟨(x, y), ⟨hyx, hyfx, hαxy⟩, rfl⟩, hax⟩
  obtain ⟨T, g, hT, hg_comp, hmem⟩ :=
    computable_uniformization hdom (fun _ hp ↦ hp.1) hdet
  obtain ⟨S, hST, hS, hcase⟩ := exists_pointedPerfectTree_const_or_injOn hT hg_comp
  rcases hcase with hconst | hinj
  · exfalso
    obtain ⟨x₀, hx₀⟩ := hS.1.nonempty_body
    refine hα_nc ⟨α (g x₀), treeToCantor S, fun x hx ↦ ?_⟩
    obtain ⟨y, hyS, hxy⟩ := hS.exists_mem_body_turingEquiv hx
    have hyT : y ∈ body T := body_mono hST hyS
    have hαx : α x = α y := hα_inv hxy
    have hαy : α y = α (g y) := (hmem y hyT).2.2
    rw [hαx, hαy, hconst y hyS x₀ hx₀]
  · exact isAboveIdOnCone_of_pointedPerfectTree_computable_injOn hinv hmp hS
      ⟨hg_comp.choose, fun x hx ↦ hg_comp.choose_spec x (body_mono hST hx)⟩
      hinj (fun x hx ↦ (hmem x (body_mono hST hx)).2.1)

end Papers.arxiv_2305_19646
