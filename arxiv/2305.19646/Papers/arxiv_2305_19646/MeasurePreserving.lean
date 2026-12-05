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

public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers
public import Papers.arxiv_2305_19646.PointedTrees
public import Papers.arxiv_2305_19646.Framework
public import Papers.arxiv_2305_19646.BorelQuasiOrders

import PaperLib.Computability.BushyTree.OraclePrefix
import Mathlib.Basic.Denumerable
import Mathlib.SetTheory.Ordinal.Family
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Part 1 of Martin's Conjecture for Measure-Preserving Functions

Formalization of Section 3 (§3.1–§3.3, `main.tex:646–838`) and Section 4.2 Theorem 4.8
(`main.tex:1120–1126`) of Patrick Lutz and Benjamin Siskind, *Part 1 of Martin's Conjecture for
order-preserving and measure-preserving functions* (`arXiv:2305.19646`, JAMS 2024), under standard
Lean axioms (with explicit `Descriptive.ProjectiveDeterminacy` and `ProjectiveUniformization`
hypotheses where the source uses $\mathrm{AD}$ or $\mathrm{Unif}_{\mathbb{R}}$):

- **§3.1 Moduli and First Proof (`main.tex:651–705`)**: moduli (`IsModulus`), increasing moduli
  (`IsIncreasingModulus`), projectivity of `modulusRel`, existence of increasing moduli from
  uniformization (Lemma 3.3, `lemma:mp_modulusexists`), and Theorem 3.4 (`thm:mp_part1_adr`).
- **§3.2 Modulus Sequences and Second Proof (`main.tex:709–764`)**: modulus sequences
  (`IsModulusSeq`), Lemma 3.6, the ordinal invariant `modulusOrd`, projective complexity of
  `omega1CK`, sequence-supremum comparisons, and `modulusOrd`, yielding Theorem 3.7
  (`thm:mp_part1measurepreserving`) under `Descriptive.ProjectiveDeterminacy` alone.
- **§3.3 Application to Part 2 (`main.tex:780–838`)**: explicit continuous branch map
  `pointedTreeBranch` and Theorem 3.8 (`martinLe_of_turingEquiv_imp` and its projective/Borel
  corollaries under `Descriptive.ProjectiveDeterminacy`).
- **§4.2 Theorem 4.8 (`main.tex:1120–1126`)**: Part 1 of Martin's Conjecture for projective
  order-preserving functions via the Section 4.2 reduction to measure-preserving functions.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 3.1 (L651–705): Lemma 3.3 (`lemma:mp_modulusexists`), Theorem 3.4 (`thm:mp_part1_adr`).
  - Section 3.2 (L709–764): Lemma 3.6, Theorem 3.7 (`thm:mp_part1measurepreserving`).
  - Section 3.3 (L780–838): Theorem 3.8.
  - Section 4.2 (L1120–1126): Theorem 4.8.

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Cardinal Computability Descriptive Descriptive.Tree Encodable MeasureTheory Ordinal PiNat Set
open PaperLib.Computability PaperLib.Oracle.Single TauCeti.Oracle.Single
open TopologicalSpace Topology

/-! ### Projective-set closure helpers -/

section ProjectiveHelpers

private theorem isProjectiveSet_of_measurableSet {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) : IsProjectiveSet A :=
  (measurableSet_iff_isProjectiveDelta_one.mp hA).isProjectiveSet le_rfl

private theorem isProjectiveSet_compl {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsProjectiveSet A) : IsProjectiveSet Aᶜ :=
  let ⟨n, hn, hAn⟩ := hA
  ⟨n + 1, Nat.le_add_left 1 n, hAn.isProjectivePi_compl.isProjectiveSigma_succ hn⟩

private theorem isProjectiveSet_inter {X : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {A B : Set X} (hA : IsProjectiveSet A) (hB : IsProjectiveSet B) : IsProjectiveSet (A ∩ B) :=
  let ⟨m, hm, hAm⟩ := hA
  let ⟨n, _, hBn⟩ := hB
  ⟨max m n, hm.trans (le_max_left m n),
    (hAm.mono (le_max_left m n)).inter (hBn.mono (le_max_right m n))⟩

private theorem isProjectiveSet_union {X : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {A B : Set X} (hA : IsProjectiveSet A) (hB : IsProjectiveSet B) : IsProjectiveSet (A ∪ B) :=
  let ⟨m, hm, hAm⟩ := hA
  let ⟨n, _, hBn⟩ := hB
  ⟨max m n, hm.trans (le_max_left m n),
    (hAm.mono (le_max_left m n)).union (hBn.mono (le_max_right m n))⟩

private theorem isProjectiveSet_exists_polish {X P : Type} [TopologicalSpace X]
    [TopologicalSpace P] [PolishSpace P] {B : Set (X × P)} (hB : IsProjectiveSet B) :
    IsProjectiveSet {x : X | ∃ y : P, (x, y) ∈ B} :=
  let ⟨n, hn, hBn⟩ := hB; ⟨n, hn, hBn.setOf_exists_of_polish⟩

private theorem isProjectiveSet_forall_polish {X P : Type} [TopologicalSpace X]
    [TopologicalSpace P] [PolishSpace P] {B : Set (X × P)} (hB : IsProjectiveSet B) :
    IsProjectiveSet {x : X | ∀ y : P, (x, y) ∈ B} := by
  have hEq : {x : X | ∀ y : P, (x, y) ∈ B} = ({x : X | ∃ y : P, (x, y) ∈ Bᶜ})ᶜ := by ext x; simp
  rw [hEq]; exact isProjectiveSet_compl (isProjectiveSet_exists_polish (isProjectiveSet_compl hB))

private theorem isProjectiveSet_turingLe_prod :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2} :=
  isProjectiveSet_of_measurableSet measurableSet_turingLe_prod

private theorem isProjectiveSigma_of_measurableSet {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} (hn : 1 ≤ n) {A : Set X} (hA : MeasurableSet A) :
    IsProjectiveSigma n A :=
  (measurableSet_iff_isProjectiveDelta_one.mp hA).1.mono hn

private theorem isProjectiveSet_turingLe_fun {X : Type} [TopologicalSpace X] [PolishSpace X]
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f)
    {g₁ g₂ : X → ℕ → Bool} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IsProjectiveSet {x : X | turingLe (g₁ x) (f (g₂ x))} := by
  rw [isProjectiveFun_def] at hf
  have hEq : {x : X | turingLe (g₁ x) (f (g₂ x))} =
      {x : X | ∃ w : ℕ → Bool, (x, w) ∈
        ((fun q : X × (ℕ → Bool) ↦ (g₂ q.1, q.2)) ⁻¹' {p | f p.1 = p.2}) ∩
        ((fun q : X × (ℕ → Bool) ↦ (g₁ q.1, q.2)) ⁻¹' {p | turingLe p.1 p.2})} := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun h ↦ ⟨f (g₂ x), rfl, h⟩, fun ⟨_, hw, hle⟩ ↦ hw ▸ hle⟩
  rw [hEq]
  exact isProjectiveSet_exists_polish <| isProjectiveSet_inter
    (hf.preimage ((hg₂.comp continuous_fst).prodMk continuous_snd))
    (isProjectiveSet_turingLe_prod.preimage ((hg₁.comp continuous_fst).prodMk continuous_snd))

end ProjectiveHelpers

/-! ### 1. Section 3.1: Moduli and First Proof (`main.tex:651–705`) -/

/-- A **modulus** for `f : 2^ω → 2^ω` (`main.tex:663`): `g` satisfies `y ≥_T g(x) → f(y) ≥_T x`
for all `x, y ∈ 2^ω`. -/
def IsModulus (f g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ x y : ℕ → Bool, turingLe (g x) y → turingLe x (f y)

/-- Definitional unfolding of `IsModulus`. -/
theorem isModulus_def (f g : (ℕ → Bool) → (ℕ → Bool)) :
    IsModulus f g = ∀ x y : ℕ → Bool, turingLe (g x) y → turingLe x (f y) := rfl

/-- An **increasing modulus** for `f : 2^ω → 2^ω` (`main.tex:671`): a modulus `g` satisfying
`g(x) ≥_T x` for all `x ∈ 2^ω`. -/
def IsIncreasingModulus (f g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  IsModulus f g ∧ ∀ x : ℕ → Bool, turingLe x (g x)

/-- Definitional unfolding of `IsIncreasingModulus`. -/
theorem isIncreasingModulus_def (f g : (ℕ → Bool) → (ℕ → Bool)) :
    IsIncreasingModulus f g = (IsModulus f g ∧ ∀ x : ℕ → Bool, turingLe x (g x)) := rfl

/-- The binary increasing-modulus relation `R(x, y)` (`main.tex:684`): `x ≤_T y` and
`∀ z ≥_T y, x ≤_T f(z)`. -/
def modulusRel (f : (ℕ → Bool) → (ℕ → Bool)) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p : (ℕ → Bool) × (ℕ → Bool) |
    turingLe p.1 p.2 ∧ ∀ z : ℕ → Bool, turingLe p.2 z → turingLe p.1 (f z)}

/-- Definitional unfolding of `modulusRel`. -/
theorem modulusRel_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    modulusRel f =
      {p : (ℕ → Bool) × (ℕ → Bool) |
        turingLe p.1 p.2 ∧ ∀ z : ℕ → Bool, turingLe p.2 z → turingLe p.1 (f z)} := rfl

/-- If `f : 2^ω → 2^ω` is projective, then its increasing-modulus relation `modulusRel f` is
projective. -/
theorem isProjectiveSet_modulusRel {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) :
    IsProjectiveSet (modulusRel f) := by
  let B : Set (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) :=
    {q | turingLe q.1.2 q.2}ᶜ ∪ {q | turingLe q.1.1 (f q.2)}
  have hB : IsProjectiveSet B := isProjectiveSet_union
    (isProjectiveSet_compl <| isProjectiveSet_turingLe_prod.preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (isProjectiveSet_turingLe_fun hf (continuous_fst.comp continuous_fst) continuous_snd)
  have hEq : modulusRel f = {p | turingLe p.1 p.2} ∩ {p | ∀ z : ℕ → Bool, (p, z) ∈ B} := by
    ext ⟨x, y⟩
    simp only [modulusRel_def, B, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_iff_not_or
  rw [hEq]
  exact isProjectiveSet_inter isProjectiveSet_turingLe_prod (isProjectiveSet_forall_polish hB)

/-- **Lemma 3.3** (`lemma:mp_modulusexists`, `main.tex:677–688`, pointclass form): under
`Descriptive.PointclassUniformization Γ`, every measure-preserving function `f` whose relation
`modulusRel f` lies in `Γ` admits an increasing modulus whose graph lies in `Γ`. -/
theorem exists_increasingModulus_of_pointclassUniformization
    {Γ : Set ((ℕ → Bool) × (ℕ → Bool)) → Prop}
    (hUnif : PointclassUniformization Γ) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hmp : IsMeasurePreserving f) (hΓ : Γ (modulusRel f)) :
    ∃ g : (ℕ → Bool) → (ℕ → Bool),
      Γ {p : (ℕ → Bool) × (ℕ → Bool) | g p.1 = p.2} ∧ IsIncreasingModulus f g := by
  have htot : ∀ x : ℕ → Bool, ∃ y : ℕ → Bool, (x, y) ∈ modulusRel f := fun x ↦ by
    obtain ⟨b, hb⟩ := hmp x
    exact ⟨turingJoin x b, turingLe_turingJoin_left x b, fun z hz ↦
      hb z (turingLe_trans (turingLe_turingJoin_right x b) hz)⟩
  obtain ⟨g, hgΓ, hgR⟩ := hUnif.exists_fun_of_forall_exists hΓ htot
  exact ⟨g, hgΓ, fun x y hy ↦ (hgR x).2 y hy, fun x ↦ (hgR x).1⟩

/-- **Lemma 3.3** (projective form): under `Descriptive.ProjectiveUniformization`, every projective
measure-preserving function admits a projective increasing modulus. -/
theorem exists_projective_increasingModulus (hUnif : ProjectiveUniformization)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hmp : IsMeasurePreserving f) :
    ∃ g : (ℕ → Bool) → (ℕ → Bool), IsProjectiveFun g ∧ IsIncreasingModulus f g :=
  exists_increasingModulus_of_pointclassUniformization
    hUnif.pointclassUniformization_cantor hmp (isProjectiveSet_modulusRel hf)

/-- **Theorem 3.4** (`thm:mp_part1_adr`, `main.tex:692–704`, local-determinacy form): if `f` is
Turing-invariant and measure-preserving with an increasing modulus `g` whose right-inverse games
are determined, then `f` is above the identity on a cone. -/
theorem part1_measurePreserving_of_increasingModulus {f g : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f) (hg : IsIncreasingModulus f g)
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} c))) :
    IsAboveIdOnCone f := by
  obtain ⟨T, h, hT, hh_comp, hright⟩ :=
    exists_pointedPerfectTree_computable_rightInverse hg.2 hdet
  exact isAboveIdOnCone_of_pointedPerfectTree_computable_injOn hinv hmp hT hh_comp
    (fun x hx y hy hxy ↦ by rw [← hright x hx, hxy, hright y hy])
    (fun x hx ↦ hg.1 (h x) x (by rw [hright x hx]))

/-- **Theorem 3.4** (`thm:mp_part1_adr`, projective form): under `ProjectiveDeterminacy` and
`ProjectiveUniformization`, every projective Turing-invariant measure-preserving function is above
the identity on a cone. -/
theorem part1_measurePreserving_projective_of_unif (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f) :
    IsAboveIdOnCone f := by
  obtain ⟨g, hg_proj, hg_mod⟩ := exists_projective_increasingModulus hUnif hf hmp
  rw [isProjectiveFun_def] at hg_proj
  have hR : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} := by
    have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} =
        Prod.swap ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | g p.1 = p.2} := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hEq]; exact hg_proj.preimage continuous_swap
  exact part1_measurePreserving_of_increasingModulus hinv hmp hg_mod fun c ↦
    hPD.isDetermined_of_isProjectiveSet
      (isProjectiveSet_martinPointedPayoff (isProjectiveSet_computableUniformizationSet hR c))

/-- **Theorem 3.4** (Borel specialization under `ProjectiveDeterminacy` and
`ProjectiveUniformization`). -/
theorem part1_measurePreserving_borel_of_unif (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f) :
    IsAboveIdOnCone f :=
  part1_measurePreserving_projective_of_unif hPD hUnif (Measurable.isProjectiveFun hf) hinv hmp

/-! ### 2. Descriptive Complexity of Church–Kleene $\omega_1^x$ and Encoded Sequences -/

/-- Decode a real `u : ℕ → Bool` as a countable sequence `ℕ → ℕ → Bool` via Cantor pairing,
inverse to `uniformJoin`. -/
def decodeSeq (u : ℕ → Bool) (n k : ℕ) : Bool := u (Nat.pair n k)

/-- Definitional unfolding of `decodeSeq`. -/
theorem decodeSeq_def (u : ℕ → Bool) (n k : ℕ) : decodeSeq u n k = u (Nat.pair n k) := rfl

/-- Decoding a `uniformJoin` recovers the original sequence of reals. -/
theorem decodeSeq_uniformJoin (seq : ℕ → ℕ → Bool) : decodeSeq (uniformJoin seq) = seq := by
  funext n k; simp [decodeSeq, uniformJoin]

/-- For each index `n`, extracting the `n`-th sequence component `decodeSeq · n` is continuous. -/
theorem continuous_decodeSeq (n : ℕ) : Continuous (fun u : ℕ → Bool ↦ decodeSeq u n) :=
  continuous_pi fun k ↦ continuous_apply (Nat.pair n k)

section Omega1CKComplexity

private def relOfCantor (w : ℕ → Bool) (a b : ℕ) : Prop := w (Nat.pair a b) = true

private theorem ordinalType_congr {s₁ s₂ : ℕ → ℕ → Prop} (hs : s₁ = s₂)
    (w₁ : IsWellOrder ℕ s₁) (w₂ : IsWellOrder ℕ s₂) :
    @Ordinal.type ℕ s₁ w₁ = @Ordinal.type ℕ s₂ w₂ := by
  subst hs; rw [Subsingleton.elim w₁ w₂]

private theorem continuous_cantorEval :
    Continuous (fun q : (ℕ → Bool) × ℕ ↦ q.1 q.2) := by
  refine continuous_discrete_rng.mpr fun b ↦ ?_
  have hEq : (fun q : (ℕ → Bool) × ℕ ↦ q.1 q.2) ⁻¹' {b} =
      ⋃ k : ℕ, (Prod.snd ⁻¹' {k}) ∩ ((fun q : (ℕ → Bool) × ℕ ↦ q.1 k) ⁻¹' {b}) := by
    ext ⟨w, m⟩; simp
  rw [hEq]
  exact isOpen_iUnion fun k ↦
    ((isOpen_discrete ({k} : Set ℕ)).preimage continuous_snd).inter
      ((isOpen_discrete ({b} : Set Bool)).preimage ((continuous_apply k).comp continuous_fst))

private theorem continuous_natPair : Continuous (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) :=
  continuous_of_discreteTopology

private theorem continuous_cantorEval_pair {X : Type*} [TopologicalSpace X]
    {w : X → ℕ → Bool} {f g : X → ℕ} (hw : Continuous w) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ w x (Nat.pair (f x) (g x))) :=
  continuous_cantorEval.comp (hw.prodMk (continuous_natPair.comp (hf.prodMk hg)))

private theorem isWellOrder_relOfCantor_iff (w : ℕ → Bool) :
    IsWellOrder ℕ (relOfCantor w) ↔
      (∀ a b : ℕ, relOfCantor w a b ∨ a = b ∨ relOfCantor w b a) ∧
      (∀ f : ℕ → ℕ, ∃ n : ℕ, ¬ relOfCantor w (f (n + 1)) (f n)) := by
  constructor
  · intro h
    refine ⟨fun a b ↦ trichotomous_of (relOfCantor w) a b, fun f ↦ ?_⟩
    by_contra! hdesc
    exact (wellFounded_iff_isEmpty_descending_chain.mp h.wf).false ⟨f, hdesc⟩
  · rintro ⟨htrich, hwf⟩
    exact {
      trichotomous := fun a b h1 h2 ↦ ((htrich a b).resolve_left h1).resolve_right h2
      wf := wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦
        let ⟨n, hn⟩ := hwf f; hn (hf n)⟩ }

private theorem isProjectivePi_one_wellOrder :
    IsProjectivePi 1 {w : ℕ → Bool | IsWellOrder ℕ (relOfCantor w)} := by
  let S₁ : Set (ℕ → Bool) :=
    ⋂ a : ℕ, ⋂ b : ℕ, {w | relOfCantor w a b ∨ a = b ∨ relOfCantor w b a}
  have hS₁ : IsClosed S₁ := isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · have hEq : {w : ℕ → Bool | relOfCantor w a b ∨ a = b ∨ relOfCantor w b a} =
          ((fun w : ℕ → Bool ↦ w (Nat.pair a b)) ⁻¹' {true}) ∪
          ((fun w : ℕ → Bool ↦ w (Nat.pair b a)) ⁻¹' {true}) := by
        ext w; simp [relOfCantor, hab]
      rw [hEq]
      exact ((isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply _)).union
        ((isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply _))
  let U : Set ((ℕ → Bool) × (ℕ → ℕ)) :=
    ⋃ n : ℕ, {q | q.1 (Nat.pair (q.2 (n + 1)) (q.2 n)) = false}
  have hU : IsOpen U := isOpen_iUnion fun n ↦
    (isOpen_discrete ({false} : Set Bool)).preimage <| continuous_cantorEval_pair continuous_fst
      ((continuous_apply (n + 1)).comp continuous_snd) ((continuous_apply n).comp continuous_snd)
  have hEq : {w : ℕ → Bool | IsWellOrder ℕ (relOfCantor w)} =
      S₁ ∩ {w : ℕ → Bool | ∀ f : ℕ → ℕ, (w, f) ∈ U} := by
    ext w
    simp only [mem_ofPred_eq, isWellOrder_relOfCantor_iff, S₁, U, mem_inter_iff, mem_iInter,
      mem_iUnion, relOfCantor, Bool.not_eq_true]
  rw [hEq]
  exact hS₁.isProjectivePi_one.inter hU.isProjectivePi_one.setOf_forall

private def woLeRel : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p | ∃ e : ℕ → ℕ, ∀ a b : ℕ, relOfCantor p.2 (e a) (e b) ↔ relOfCantor p.1 a b}

private theorem isProjectiveSigma_one_woLeRel : IsProjectiveSigma 1 woLeRel := by
  let F : Set (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) :=
    ⋂ a : ℕ, ⋂ b : ℕ, {q | q.1.2 (Nat.pair (q.2 a) (q.2 b)) = q.1.1 (Nat.pair a b)}
  have hF : IsClosed F := isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_eq
      (continuous_cantorEval_pair (continuous_snd.comp continuous_fst)
        ((continuous_apply a).comp continuous_snd) ((continuous_apply b).comp continuous_snd))
      ((continuous_apply (Nat.pair a b)).comp (continuous_fst.comp continuous_fst))
  refine isProjectiveSigma_one_iff_setOf_exists.mpr ⟨F, hF, ?_⟩
  ext ⟨w₁, w₂⟩
  simp only [woLeRel, F, mem_ofPred_eq, mem_iInter, relOfCantor]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ Bool.eq_iff_iff.mpr h, fun h ↦ by rw [h]⟩

private theorem type_relOfCantor_le_iff {w₁ w₂ : ℕ → Bool}
    (hw₁ : IsWellOrder ℕ (relOfCantor w₁)) (hw₂ : IsWellOrder ℕ (relOfCantor w₂)) :
    @Ordinal.type ℕ (relOfCantor w₁) hw₁ ≤ @Ordinal.type ℕ (relOfCantor w₂) hw₂ ↔
      (w₁, w₂) ∈ woLeRel := by
  rw [@Ordinal.type_le_iff' ℕ ℕ (relOfCantor w₁) (relOfCantor w₂) hw₁ hw₂]
  refine ⟨fun ⟨e⟩ ↦ ⟨e, fun _ _ ↦ e.map_rel_iff⟩, fun ⟨e, he⟩ ↦ ⟨⟨⟨e, fun a b hab ↦ ?_⟩, he _ _⟩⟩⟩
  rcases @trichotomous_of ℕ (relOfCantor w₁) hw₁.toTrichotomous a b with h | rfl | h
  · exact absurd ((he a b).mpr h) (hab ▸ @irrefl_of ℕ (relOfCantor w₂) _ (e a))
  · rfl
  · exact absurd ((he b a).mpr h) (hab ▸ @irrefl_of ℕ (relOfCantor w₂) _ (e b))

private theorem computableWellOrder_relOfCantor {x w : ℕ → Bool} (hle : turingLe w x)
    (hw : IsWellOrder ℕ (relOfCantor w)) : ComputableWellOrder x (relOfCantor w) :=
  ⟨hw, RecursiveIn.of_eq ((turingLe_iff_computableIn.mp hle).comp Primrec₂.natPair.computableIn)
    fun ⟨a, b⟩ ↦ congrArg Part.some (by cases h : w (Nat.pair a b) <;> simp [relOfCantor, h])⟩

private theorem exists_code_of_computableWellOrder {x : ℕ → Bool} {r : ℕ → ℕ → Prop}
    (hr : ComputableWellOrder x r) :
    ∃ w : ℕ → Bool, turingLe w x ∧ ∃ hw : IsWellOrder ℕ (relOfCantor w),
      @Ordinal.type ℕ (relOfCantor w) hw = @Ordinal.type ℕ r hr.1 := by
  let w : ℕ → Bool := fun k ↦ @decide (r k.unpair.1 k.unpair.2) (Classical.propDecidable _)
  have hrel : relOfCantor w = r := by
    funext a b; exact propext (by simp [relOfCantor, w, Nat.unpair_pair])
  have hw : IsWellOrder ℕ (relOfCantor w) := hrel.symm ▸ hr.1
  exact ⟨w, turingLe_iff_computableIn.mpr (hr.2.comp Primrec.unpair.computableIn),
    hw, ordinalType_congr hrel hw hr.1⟩

private theorem computableWellOrder_nat_lt (x : ℕ → Bool) :
    ComputableWellOrder x (· < · : ℕ → ℕ → Prop) :=
  ⟨inferInstance, RecursiveIn.of_eq (PrimrecPred.decide Primrec.nat_lt).computableIn fun ⟨a, b⟩ ↦
    congrArg Part.some (by by_cases h : a < b <;> simp [h])⟩

private theorem omega0_lt_omega1CK (x : ℕ → Bool) : Ordinal.omega0 < omega1CK x := by
  simpa [Ordinal.type_nat_lt] using
    lt_omega1CK_of_computableWellOrder (computableWellOrder_nat_lt x)

private theorem lt_omega1CK_iff_exists_wo {x : ℕ → Bool} {β : Ordinal.{0}} :
    β < omega1CK x ↔
      ∃ w : ℕ → Bool, turingLe w x ∧ ∃ hw : IsWellOrder ℕ (relOfCantor w),
        β ≤ @Ordinal.type ℕ (relOfCantor w) hw := by
  constructor
  · intro hβ
    rw [omega1CK_def] at hβ
    have hbdd : BddAbove {γ : Ordinal.{0} | ∃ r : ℕ → ℕ → Prop, ∃ hr : ComputableWellOrder x r,
        γ = @Ordinal.type ℕ r hr.1} :=
      ⟨omega1CK x, fun _ ⟨_, hr, hEq⟩ ↦ hEq ▸ (lt_omega1CK_of_computableWellOrder hr).le⟩
    have hne : {γ : Ordinal.{0} | ∃ r : ℕ → ℕ → Prop, ∃ hr : ComputableWellOrder x r,
        γ = @Ordinal.type ℕ r hr.1}.Nonempty :=
      ⟨Ordinal.omega0, (· < ·), computableWellOrder_nat_lt x, Ordinal.type_nat_lt.symm⟩
    obtain ⟨γ, ⟨_, hr, rfl⟩, hβγ⟩ := (lt_csSup_iff hbdd hne).mp hβ
    obtain ⟨w, hle, hw, htype⟩ := exists_code_of_computableWellOrder hr
    exact ⟨w, hle, hw, htype ▸ hβγ.le⟩
  · rintro ⟨w, hle, hw, hβ⟩
    exact hβ.trans_lt (lt_omega1CK_of_computableWellOrder (computableWellOrder_relOfCantor hle hw))

private theorem sup_omega1CK_le_iff_wo (u v : ℕ → Bool) :
    (⨆ n : ℕ, omega1CK (decodeSeq u n)) ≤ (⨆ m : ℕ, omega1CK (decodeSeq v m)) ↔
      ∀ n : ℕ, ∀ w₁ : ℕ → Bool, turingLe w₁ (decodeSeq u n) → IsWellOrder ℕ (relOfCantor w₁) →
        ∃ m : ℕ, ∃ w₂ : ℕ → Bool,
          turingLe w₂ (decodeSeq v m) ∧ IsWellOrder ℕ (relOfCantor w₂) ∧ (w₁, w₂) ∈ woLeRel := by
  constructor
  · intro hle n w₁ hw₁_le hw₁
    have hlt : @Ordinal.type ℕ (relOfCantor w₁) hw₁ < ⨆ m : ℕ, omega1CK (decodeSeq v m) :=
      ((lt_omega1CK_of_computableWellOrder (computableWellOrder_relOfCantor hw₁_le hw₁)).trans_le
        (Ordinal.le_iSup (fun k ↦ omega1CK (decodeSeq u k)) n)).trans_le hle
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt
    obtain ⟨w₂, hw₂_le, hw₂, htype⟩ := lt_omega1CK_iff_exists_wo.mp hm
    exact ⟨m, w₂, hw₂_le, hw₂, (type_relOfCantor_le_iff hw₁ hw₂).mp htype⟩
  · intro h
    refine Ordinal.iSup_le fun n ↦ ?_
    rw [omega1CK_def]
    refine csSup_le' fun β ⟨_, hr, hβ⟩ ↦ ?_
    obtain ⟨w₁, hw₁_le, hw₁, htype⟩ := exists_code_of_computableWellOrder hr
    obtain ⟨m, w₂, hw₂_le, hw₂, hwo⟩ := h n w₁ hw₁_le hw₁
    exact ((hβ.trans htype.symm) ▸ (type_relOfCantor_le_iff hw₁ hw₂).mpr hwo).trans <|
      (lt_omega1CK_of_computableWellOrder (computableWellOrder_relOfCantor hw₂_le hw₂)).le.trans
        (Ordinal.le_iSup (fun k ↦ omega1CK (decodeSeq v k)) m)

/-- The supremum comparison `⨆ n, omega1CK (decodeSeq u n) ≤ ⨆ m, omega1CK (decodeSeq v m)` on
encoded sequences in Cantor space is projective. -/
theorem isProjectiveSet_sup_omega1CK_le :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) |
      (⨆ n : ℕ, omega1CK (decodeSeq p.1 n)) ≤ ⨆ m : ℕ, omega1CK (decodeSeq p.2 m)} := by
  let WO : Set (ℕ → Bool) := {w | IsWellOrder ℕ (relOfCantor w)}
  let E : Set (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) :=
    {q | ∃ w₂ : ℕ → Bool, (q, w₂) ∈ ⋃ m : ℕ,
      (((fun r : (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) × (ℕ → Bool) ↦
          (r.2, decodeSeq r.1.1.2 m)) ⁻¹' {p | turingLe p.1 p.2}) ∩ (Prod.snd ⁻¹' WO)) ∩
      ((fun r ↦ (r.1.2, r.2)) ⁻¹' woLeRel)}
  have hE : IsProjectiveSigma 2 E := IsProjectiveSigma.setOf_exists_of_polish <|
    IsProjectiveSigma.iUnion_nat fun m ↦
      (((isProjectiveSigma_of_measurableSet (by decide : 1 ≤ 2)
          measurableSet_turingLe_prod).preimage
        (continuous_snd.prodMk ((continuous_decodeSeq m).comp
          (continuous_snd.comp (continuous_fst.comp continuous_fst))))).inter
        ((isProjectivePi_one_wellOrder.isProjectiveSigma_succ le_rfl).preimage
          continuous_snd)).inter
      ((isProjectiveSigma_one_woLeRel.mono (by decide : 1 ≤ 2)).preimage
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  let Piece (n : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | ∀ w₁ : ℕ → Bool, (p, w₁) ∈
      (((fun q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) ↦ (q.2, decodeSeq q.1.1 n)) ⁻¹'
        {r | turingLe r.1 r.2}ᶜ) ∪ (Prod.snd ⁻¹' WOᶜ)) ∪ E}
  have hPi3 : IsProjectivePi 3 (⋂ n : ℕ, Piece n) :=
    IsProjectivePi.iInter_nat fun n ↦ IsProjectivePi.setOf_forall_of_polish <|
      ((((isProjectiveSigma_of_measurableSet (by decide : 1 ≤ 2)
          measurableSet_turingLe_prod.compl).preimage
        (continuous_snd.prodMk ((continuous_decodeSeq n).comp
          (continuous_fst.comp continuous_fst)))).union
        ((isProjectivePi_one_wellOrder.isProjectiveSigma_compl.mono
          (by decide : 1 ≤ 2)).preimage continuous_snd)).union hE).isProjectivePi_succ (by decide)
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) |
      (⨆ n : ℕ, omega1CK (decodeSeq p.1 n)) ≤ ⨆ m : ℕ, omega1CK (decodeSeq p.2 m)} =
      ⋂ n : ℕ, Piece n := by
    ext ⟨u, v⟩
    simp only [mem_ofPred_eq, sup_omega1CK_le_iff_wo, Piece, WO, E, mem_iInter, mem_union,
      mem_preimage, mem_compl_iff, mem_iUnion, mem_inter_iff]
    refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_; tauto
  rw [hEq]
  exact hPi3.isProjectiveSet (by decide : 1 ≤ 3)

/-- The order relation `omega1CK x ≤ omega1CK y` on Cantor space is projective. -/
theorem isProjectiveSet_omega1CK_le :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | omega1CK p.1 ≤ omega1CK p.2} := by
  let constSeq : (ℕ → Bool) → (ℕ → Bool) := fun x p ↦ x p.unpair.2
  have hcont : Continuous constSeq := continuous_pi fun p ↦ continuous_apply p.unpair.2
  have hdec : ∀ x n, decodeSeq (constSeq x) n = x := fun _ _ ↦ by
    funext k; simp [decodeSeq, constSeq, Nat.unpair_pair]
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | omega1CK p.1 ≤ omega1CK p.2} =
      (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (constSeq p.1, constSeq p.2)) ⁻¹'
      {p | (⨆ n : ℕ, omega1CK (decodeSeq p.1 n)) ≤ ⨆ m : ℕ, omega1CK (decodeSeq p.2 m)} := by
    ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_preimage, hdec, ciSup_const]
  rw [hEq]
  exact isProjectiveSet_sup_omega1CK_le.preimage
    ((hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd))

private theorem isProjectiveSigma_two_lt_omega1CK (β : Ordinal.{0})
    (hβ : β < (Cardinal.aleph 1).ord) :
    IsProjectiveSigma 2 {x : ℕ → Bool | β < omega1CK x} := by
  classical
  rcases lt_or_ge β Ordinal.omega0 with hlt | hge
  · have hEq : {x : ℕ → Bool | β < omega1CK x} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ hlt.trans (omega0_lt_omega1CK x)
    rw [hEq]
    exact IsProjectiveSigma.univ 2
  · have hβ_om : β < ω₁ := by rwa [Cardinal.ord_aleph] at hβ
    have hinf : Infinite β.ToType := by
      rw [← Cardinal.aleph0_le_mk_iff, Cardinal.mk_toType, Ordinal.aleph0_le_card]; exact hge
    obtain ⟨den⟩ := @nonempty_denumerable β.ToType
      (Cardinal.countable_toType_of_lt_omega_one hβ_om) hinf
    let e : ℕ ≃ β.ToType := (@Denumerable.eqv β.ToType den).symm
    let w₀ : ℕ → Bool := fun k ↦ @decide (e k.unpair.1 < e k.unpair.2) (Classical.propDecidable _)
    have hrel : relOfCantor w₀ = fun a b ↦ e a < e b := by
      funext a b; exact propext (by simp [relOfCantor, w₀, Nat.unpair_pair])
    have hw_pre : IsWellOrder ℕ (fun a b ↦ e a < e b) :=
      (RelIso.preimage e ((· < ·) : β.ToType → β.ToType → Prop)).toRelEmbedding.isWellOrder
    have hw₀ : IsWellOrder ℕ (relOfCantor w₀) := hrel.symm ▸ hw_pre
    have htype : @Ordinal.type ℕ (relOfCantor w₀) hw₀ = β := by
      have h1 : @Ordinal.type ℕ (fun a b ↦ e a < e b) hw_pre =
          @Ordinal.type β.ToType (· < ·) inferInstance :=
        @Ordinal.type_preimage β.ToType ℕ (· < ·) inferInstance e
      exact (ordinalType_congr hrel hw₀ hw_pre).trans (h1.trans (Ordinal.type_toType β))
    have hEq : {x : ℕ → Bool | β < omega1CK x} =
        {x : ℕ → Bool | ∃ w₁ : ℕ → Bool, (x, w₁) ∈
          ((Prod.swap ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2}) ∩
            (Prod.snd ⁻¹' {w | IsWellOrder ℕ (relOfCantor w)})) ∩
          ((fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (w₀, p.2)) ⁻¹' woLeRel)} := by
      ext x
      simp only [mem_ofPred_eq, lt_omega1CK_iff_exists_wo, mem_inter_iff, mem_preimage,
        Prod.swap_prod_mk]
      exact ⟨fun ⟨w₁, hle, hw₁, hβw₁⟩ ↦
          ⟨w₁, ⟨hle, hw₁⟩, (type_relOfCantor_le_iff hw₀ hw₁).mp (htype.symm ▸ hβw₁)⟩,
        fun ⟨w₁, ⟨hle, hw₁⟩, hwo⟩ ↦
          ⟨w₁, hle, hw₁, htype ▸ (type_relOfCantor_le_iff hw₀ hw₁).mpr hwo⟩⟩
    rw [hEq]
    exact IsProjectiveSigma.setOf_exists_of_polish <|
      (((isProjectiveSigma_of_measurableSet (by decide : 1 ≤ 2)
          measurableSet_turingLe_prod).preimage continuous_swap).inter
        ((isProjectivePi_one_wellOrder.isProjectiveSigma_succ le_rfl).preimage
          continuous_snd)).inter
      ((isProjectiveSigma_one_woLeRel.mono (by decide : 1 ≤ 2)).preimage
        (continuous_const.prodMk continuous_snd))

/-- Every level set `{x : 2^ω | omega1CK x = α}` of Church–Kleene $\omega_1^x$ is projective. -/
theorem isProjectiveSet_omega1CK_eq (α : Ordinal.{0}) :
    IsProjectiveSet {x : ℕ → Bool | omega1CK x = α} := by
  rcases lt_or_ge α (Cardinal.aleph 1).ord with hα | hα
  · have hα_om : α < ω₁ := by rwa [Cardinal.ord_aleph] at hα
    have hge_eq : {x : ℕ → Bool | α ≤ omega1CK x} =
        ⋂ t : α.ToType, {x : ℕ → Bool | (t.toOrd : Ordinal.{0}) < omega1CK x} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hx t ↦ t.toOrd.2.trans_le hx, fun h ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have := h (Ordinal.ToType.mk ⟨omega1CK x, hlt⟩); simp [Ordinal.ToType.toOrd] at this
    have hge : IsProjectiveSet {x : ℕ → Bool | α ≤ omega1CK x} := by
      rw [hge_eq]
      exact ⟨2, by decide, @IsProjectiveSigma.iInter _ _ α.ToType
        (Cardinal.countable_toType_of_lt_omega_one hα_om) 2 _ fun t ↦
          isProjectiveSigma_two_lt_omega1CK (t.toOrd : Ordinal.{0}) (t.toOrd.2.trans hα)⟩
    have hle : IsProjectiveSet {x : ℕ → Bool | omega1CK x ≤ α} := by
      rw [show {x : ℕ → Bool | omega1CK x ≤ α} = {x | α < omega1CK x}ᶜ by ext x; simp]
      exact isProjectiveSet_compl ⟨2, by decide, isProjectiveSigma_two_lt_omega1CK α hα⟩
    rw [show {x : ℕ → Bool | omega1CK x = α} =
        {x | α ≤ omega1CK x} ∩ {x | omega1CK x ≤ α} by ext x; simp [le_antisymm_iff, and_comm]]
    exact isProjectiveSet_inter hge hle
  · have hEq : {x : ℕ → Bool | omega1CK x = α} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (omega1CK_lt_omega1 x).not_ge (hx.symm ▸ hα)
    rw [hEq]
    exact isProjectiveSet_empty

end Omega1CKComplexity

/-! ### 3. Section 3.2: Modulus Sequences and Second Proof (`main.tex:709–764`) -/

/-- A **modulus sequence** for `x` with respect to `f` (`main.tex:715`): an increasing chain
`x = seq 0 ≤_T seq 1 ≤_T ...` such that `y ≥_T seq (n + 1) → f(y) ≥_T seq n` for all `n, y`. -/
def IsModulusSeq (f : (ℕ → Bool) → (ℕ → Bool)) (x : ℕ → Bool) (seq : ℕ → ℕ → Bool) : Prop :=
  seq 0 = x ∧ (∀ n : ℕ, turingLe (seq n) (seq (n + 1))) ∧
    (∀ n : ℕ, ∀ y : ℕ → Bool, turingLe (seq (n + 1)) y → turingLe (seq n) (f y))

/-- Definitional unfolding of `IsModulusSeq`. -/
theorem isModulusSeq_def (f : (ℕ → Bool) → (ℕ → Bool)) (x : ℕ → Bool) (seq : ℕ → ℕ → Bool) :
    IsModulusSeq f x seq =
      (seq 0 = x ∧ (∀ n : ℕ, turingLe (seq n) (seq (n + 1))) ∧
        (∀ n : ℕ, ∀ y : ℕ → Bool, turingLe (seq (n + 1)) y → turingLe (seq n) (f y))) := rfl

/-- **Lemma 3.6** (`main.tex:725–731`): every measure-preserving function admits a modulus sequence
starting at any real `x : ℕ → Bool`. -/
theorem exists_modulusSeq {f : (ℕ → Bool) → (ℕ → Bool)} (hmp : IsMeasurePreserving f)
    (x : ℕ → Bool) : ∃ seq : ℕ → ℕ → Bool, IsModulusSeq f x seq := by
  let seq : ℕ → ℕ → Bool := Nat.rec x fun _ u ↦ turingJoin u (hmp u).choose
  refine ⟨seq, rfl, fun n ↦ turingLe_turingJoin_left _ _, fun n y hy ↦ ?_⟩
  exact (hmp (seq n)).choose_spec y (turingLe_trans (turingLe_turingJoin_right _ _) hy)

/-- The Lutz–Siskind ordinal invariant `α(x) = min {⨆ n, ω₁^{x_n} | ⟨x_n⟩ modulus seq for x}`
(`main.tex:745`). -/
noncomputable def modulusOrd (f : (ℕ → Bool) → (ℕ → Bool)) (x : ℕ → Bool) : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | ∃ seq : ℕ → ℕ → Bool, IsModulusSeq f x seq ∧ α = ⨆ n, omega1CK (seq n)}

/-- Definitional unfolding of `modulusOrd`. -/
theorem modulusOrd_def (f : (ℕ → Bool) → (ℕ → Bool)) (x : ℕ → Bool) :
    modulusOrd f x =
      sInf {α : Ordinal.{0} |
        ∃ seq : ℕ → ℕ → Bool, IsModulusSeq f x seq ∧ α = ⨆ n, omega1CK (seq n)} := rfl

private theorem exists_modulusSeq_sup_eq {f : (ℕ → Bool) → (ℕ → Bool)}
    (hmp : IsMeasurePreserving f) (x : ℕ → Bool) :
    ∃ seq : ℕ → ℕ → Bool, IsModulusSeq f x seq ∧ modulusOrd f x = ⨆ n, omega1CK (seq n) := by
  have hne : {α : Ordinal.{0} |
      ∃ seq : ℕ → ℕ → Bool, IsModulusSeq f x seq ∧ α = ⨆ n, omega1CK (seq n)}.Nonempty :=
    let ⟨seq, hseq⟩ := exists_modulusSeq hmp x; ⟨_, seq, hseq, rfl⟩
  exact csInf_mem hne

private theorem modulusOrd_le_of_isModulusSeq {f : (ℕ → Bool) → (ℕ → Bool)} {x : ℕ → Bool}
    {seq : ℕ → ℕ → Bool} (hseq : IsModulusSeq f x seq) :
    modulusOrd f x ≤ ⨆ n, omega1CK (seq n) :=
  csInf_le' ⟨seq, hseq, rfl⟩

/-- `modulusOrd f` is an ordinal invariant (`main.tex:743`). -/
theorem isOrdinalInvariant_modulusOrd {f : (ℕ → Bool) → (ℕ → Bool)}
    (hmp : IsMeasurePreserving f) : IsOrdinalInvariant (modulusOrd f) := by
  have hle : ∀ ⦃x y : ℕ → Bool⦄, turingEquiv x y → modulusOrd f x ≤ modulusOrd f y := by
    intro x y hxy
    obtain ⟨seq, hseq, hEq⟩ := exists_modulusSeq_sup_eq hmp y
    let seq' : ℕ → ℕ → Bool := fun n ↦ match n with | 0 => x | k + 1 => seq (k + 1)
    have hseq' : IsModulusSeq f x seq' :=
      ⟨rfl, fun n ↦ by cases n with
        | zero => exact turingLe_trans (turingEquiv_iff.mp hxy).1 (hseq.1 ▸ hseq.2.1 0)
        | succ k => exact hseq.2.1 (k + 1),
       fun n z hz ↦ by cases n with
        | zero => exact turingLe_trans (turingEquiv_iff.mp hxy).1 (hseq.1 ▸ hseq.2.2 0 z hz)
        | succ k => exact hseq.2.2 (k + 1) z hz⟩
    have hsup : (⨆ n, omega1CK (seq' n)) = ⨆ n, omega1CK (seq n) := by
      congr 1; funext n; cases n with
      | zero => exact (isOrdinalInvariant_omega1CK hxy).trans (congrArg omega1CK hseq.1.symm)
      | succ _ => rfl
    exact (modulusOrd_le_of_isModulusSeq hseq').trans_eq (hsup.trans hEq.symm)
  exact fun _ _ hxy ↦ le_antisymm (hle hxy) (hle (turingEquiv_symm hxy))

/-- `omega1CK x ≤ modulusOrd f x` for every real `x` (`main.tex:747`). -/
theorem omega1CK_le_modulusOrd {f : (ℕ → Bool) → (ℕ → Bool)} (hmp : IsMeasurePreserving f)
    (x : ℕ → Bool) : omega1CK x ≤ modulusOrd f x := by
  obtain ⟨seq, hseq, hEq⟩ := exists_modulusSeq_sup_eq hmp x
  rw [hEq, ← hseq.1]; exact Ordinal.le_iSup (fun n ↦ omega1CK (seq n)) 0

/-- `modulusOrd f x` is always a countable ordinal `< ω₁` (`main.tex:747`). -/
theorem modulusOrd_lt_omega1 {f : (ℕ → Bool) → (ℕ → Bool)} (hmp : IsMeasurePreserving f)
    (x : ℕ → Bool) : modulusOrd f x < (Cardinal.aleph 1).ord := by
  obtain ⟨seq, _, hEq⟩ := exists_modulusSeq_sup_eq hmp x
  rw [hEq, Cardinal.ord_aleph]
  exact Ordinal.iSup_lt_omega_one fun n ↦ by
    simpa [Cardinal.ord_aleph] using omega1CK_lt_omega1 (seq n)

/-- `modulusOrd f` is not constant on any cone (`main.tex:747`). -/
theorem not_isConstOnConeOrd_modulusOrd {f : (ℕ → Bool) → (ℕ → Bool)}
    (hmp : IsMeasurePreserving f) : ¬ IsConstOnConeOrd (modulusOrd f) :=
  not_isConstOnConeOrd_of_ge_omega1CK (omega1CK_le_modulusOrd hmp) (modulusOrd_lt_omega1 hmp)

/-- The ordinal-invariant witness set `{x | ∃ y ≤_T x, f(x) ∧ α(x) = α(y)}` for `modulusOrd f`
is cofinal in the Turing degrees (`main.tex:753–762`). -/
theorem isCofinal_modulusOrd_locus {f : (ℕ → Bool) → (ℕ → Bool)} (hmp : IsMeasurePreserving f) :
    IsCofinal {x : ℕ → Bool | ∃ y : ℕ → Bool,
      turingLe y x ∧ turingLe y (f x) ∧ modulusOrd f x = modulusOrd f y} := by
  intro x
  obtain ⟨seq, hseq, hEq⟩ := exists_modulusSeq_sup_eq hmp x
  have hx1 : turingLe x (seq 1) := hseq.1 ▸ hseq.2.1 0
  have hfx1 : turingLe x (f (seq 1)) := hseq.1 ▸ hseq.2.2 0 (seq 1) (turingLe_refl _)
  have hle₁ : modulusOrd f (seq 1) ≤ modulusOrd f x := by
    have hshift : IsModulusSeq f (seq 1) (fun n ↦ seq (n + 1)) :=
      ⟨rfl, fun n ↦ hseq.2.1 (n + 1), fun n z hz ↦ hseq.2.2 (n + 1) z hz⟩
    exact (modulusOrd_le_of_isModulusSeq hshift).trans <|
      (Ordinal.iSup_le fun n ↦ Ordinal.le_iSup (fun k ↦ omega1CK (seq k)) (n + 1)).trans_eq hEq.symm
  have hle₂ : modulusOrd f x ≤ modulusOrd f (seq 1) := by
    obtain ⟨τ, hτ, hτEq⟩ := exists_modulusSeq_sup_eq hmp (seq 1)
    let σ : ℕ → ℕ → Bool := fun n ↦ match n with | 0 => x | k + 1 => τ k
    have hσ : IsModulusSeq f x σ := by
      refine ⟨rfl, fun n ↦ ?_, fun n z hz ↦ ?_⟩
      · cases n with
        | zero => change turingLe x (τ 0); rw [hτ.1]; exact hx1
        | succ k => exact hτ.2.1 k
      · cases n with
        | zero =>
          change turingLe x (f z); rw [← hseq.1]; exact hseq.2.2 0 z (hτ.1 ▸ hz)
        | succ k => exact hτ.2.2 k z hz
    refine (modulusOrd_le_of_isModulusSeq hσ).trans (hτEq ▸ Ordinal.iSup_le fun n ↦ ?_)
    cases n with
    | zero => exact (omega1CK_mono hx1).trans (hτ.1 ▸ Ordinal.le_iSup (fun k ↦ omega1CK (τ k)) 0)
    | succ k => exact Ordinal.le_iSup (fun j ↦ omega1CK (τ j)) k
  exact ⟨seq 1, ⟨x, hx1, hfx1, le_antisymm hle₁ hle₂⟩, hx1⟩

private theorem isProjectiveSet_isModulusSeq {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | IsModulusSeq f p.1 (decodeSeq p.2)} := by
  rw [isProjectiveFun_def] at hf
  obtain ⟨k, hk, hfk⟩ := hf
  have h1 : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | decodeSeq p.2 0 = p.1} :=
    (isClosed_eq ((continuous_decodeSeq 0).comp continuous_snd)
      continuous_fst).isProjectiveSigma_one.isProjectiveSet le_rfl
  have h2 : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) |
      ∀ n : ℕ, turingLe (decodeSeq p.2 n) (decodeSeq p.2 (n + 1))} := by
    rw [show {p : (ℕ → Bool) × (ℕ → Bool) |
        ∀ n : ℕ, turingLe (decodeSeq p.2 n) (decodeSeq p.2 (n + 1))} =
        ⋂ n : ℕ, (fun p : (ℕ → Bool) × (ℕ → Bool) ↦
          (decodeSeq p.2 n, decodeSeq p.2 (n + 1))) ⁻¹' {r | turingLe r.1 r.2} by ext p; simp]
    exact isProjectiveSet_of_measurableSet <| MeasurableSet.iInter fun n ↦
      measurableSet_turingLe_prod.preimage
        (((continuous_decodeSeq n).comp continuous_snd).prodMk
          ((continuous_decodeSeq (n + 1)).comp continuous_snd)).measurable
  let Step (n : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | ∀ z : ℕ → Bool, (p, z) ∈
      ((fun q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) ↦ (decodeSeq q.1.2 (n + 1), q.2)) ⁻¹'
        {r | turingLe r.1 r.2}ᶜ) ∪
      {q | ∃ w : ℕ → Bool, (q, w) ∈
        ((fun r : (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) × (ℕ → Bool) ↦ (r.1.2, r.2)) ⁻¹'
          {r | f r.1 = r.2}) ∩
        ((fun r ↦ (decodeSeq r.1.1.2 n, r.2)) ⁻¹' {r | turingLe r.1 r.2})}}
  have hStep : IsProjectivePi (k + 1) (⋂ n : ℕ, Step n) :=
    IsProjectivePi.iInter_nat fun n ↦ IsProjectivePi.setOf_forall_of_polish <|
      (((isProjectiveSigma_of_measurableSet hk measurableSet_turingLe_prod.compl).preimage
        (((continuous_decodeSeq (n + 1)).comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)).union
      (IsProjectiveSigma.setOf_exists_of_polish <|
        (hfk.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).inter
        ((isProjectiveSigma_of_measurableSet hk measurableSet_turingLe_prod).preimage
          (((continuous_decodeSeq n).comp
            (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
            continuous_snd)))).isProjectivePi_succ hk
  have h3 : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | ∀ n : ℕ, ∀ z : ℕ → Bool,
      turingLe (decodeSeq p.2 (n + 1)) z → turingLe (decodeSeq p.2 n) (f z)} := by
    have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | ∀ n : ℕ, ∀ z : ℕ → Bool,
        turingLe (decodeSeq p.2 (n + 1)) z → turingLe (decodeSeq p.2 n) (f z)} =
        ⋂ n : ℕ, Step n := by
      ext ⟨x, u⟩
      simp only [Step, mem_ofPred_eq, mem_iInter, mem_union, mem_preimage, mem_compl_iff,
        mem_inter_iff]
      refine forall_congr' fun n ↦ forall_congr' fun z ↦ ⟨fun h ↦ ?_, fun h hz ↦ ?_⟩
      · by_cases hz : turingLe (decodeSeq u (n + 1)) z
        · exact Or.inr ⟨f z, rfl, h hz⟩
        · exact Or.inl hz
      · rcases h with hn | ⟨_, hw, hle⟩
        · exact absurd hz hn
        · exact hw ▸ hle
    rw [hEq]; exact hStep.isProjectiveSet (Nat.le_add_left 1 k)
  rw [show {p : (ℕ → Bool) × (ℕ → Bool) | IsModulusSeq f p.1 (decodeSeq p.2)} =
      ({p | decodeSeq p.2 0 = p.1} ∩
        {p | ∀ n : ℕ, turingLe (decodeSeq p.2 n) (decodeSeq p.2 (n + 1))}) ∩
      {p | ∀ n : ℕ, ∀ z : ℕ → Bool,
        turingLe (decodeSeq p.2 (n + 1)) z → turingLe (decodeSeq p.2 n) (f z)} by
    ext ⟨x, u⟩; simp [IsModulusSeq, and_assoc]]
  exact isProjectiveSet_inter (isProjectiveSet_inter h1 h2) h3

/-- For projective measure-preserving `f`, `{(x, y) | modulusOrd f x ≤ modulusOrd f y}` is
projective. -/
theorem isProjectiveSet_modulusOrd_le {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f)
    (hmp : IsMeasurePreserving f) :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | modulusOrd f p.1 ≤ modulusOrd f p.2} := by
  let M : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | IsModulusSeq f p.1 (decodeSeq p.2)}
  have hM : IsProjectiveSet M := isProjectiveSet_isModulusSeq hf
  let S : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | (⨆ n : ℕ, omega1CK (decodeSeq p.1 n)) ≤ ⨆ m : ℕ, omega1CK (decodeSeq p.2 m)}
  let Inner : Set ((((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) × (ℕ → Bool)) :=
    ((fun r : (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) × (ℕ → Bool) ↦ (r.1.1.2, r.2)) ⁻¹' Mᶜ) ∪
    ((fun r ↦ (r.1.2, r.2)) ⁻¹' S)
  have hInner : IsProjectiveSet Inner := isProjectiveSet_union
    ((isProjectiveSet_compl hM).preimage
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
    (isProjectiveSet_sup_omega1CK_le.preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | modulusOrd f p.1 ≤ modulusOrd f p.2} =
      {p | ∃ u : ℕ → Bool, (p, u) ∈
        ((fun q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) ↦ (q.1.1, q.2)) ⁻¹' M) ∩
        {q | ∀ v : ℕ → Bool, (q, v) ∈ Inner}} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, M, Inner, S, mem_union, mem_compl_iff]
    constructor
    · intro hle
      obtain ⟨seq, hseq, hEqx⟩ := exists_modulusSeq_sup_eq hmp x
      refine ⟨uniformJoin seq, by simpa [decodeSeq_uniformJoin] using hseq, fun v ↦ ?_⟩
      by_cases hv : IsModulusSeq f y (decodeSeq v)
      · right; rw [decodeSeq_uniformJoin, ← hEqx]
        exact hle.trans (modulusOrd_le_of_isModulusSeq hv)
      · exact Or.inl hv
    · rintro ⟨u, hu, hall⟩
      obtain ⟨τ, hτ, hEqy⟩ := exists_modulusSeq_sup_eq hmp y
      rcases hall (uniformJoin τ) with hnot | hle
      · exact absurd (by simpa [decodeSeq_uniformJoin] using hτ) hnot
      · rw [decodeSeq_uniformJoin, ← hEqy] at hle
        exact (modulusOrd_le_of_isModulusSeq hu).trans hle
  rw [hEq]
  exact isProjectiveSet_exists_polish <| isProjectiveSet_inter
    (hM.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (isProjectiveSet_forall_polish hInner)

/-- For projective measure-preserving `f`, the equivalence relation
`{(x, y) | modulusOrd f x = modulusOrd f y}` is projective. -/
theorem isProjectiveSet_modulusOrd_eq {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f)
    (hmp : IsMeasurePreserving f) :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | modulusOrd f p.1 = modulusOrd f p.2} := by
  have hle := isProjectiveSet_modulusOrd_le hf hmp
  rw [show {p : (ℕ → Bool) × (ℕ → Bool) | modulusOrd f p.1 = modulusOrd f p.2} =
      {p | modulusOrd f p.1 ≤ modulusOrd f p.2} ∩
      (Prod.swap ⁻¹' {p | modulusOrd f p.1 ≤ modulusOrd f p.2}) by
    ext ⟨x, y⟩; simp [le_antisymm_iff]]
  exact isProjectiveSet_inter hle (hle.preimage continuous_swap)

private theorem isProjectiveSet_modulusOrd_uniformizeRel {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hmp : IsMeasurePreserving f) :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) |
      turingLe p.2 p.1 ∧ turingLe p.2 (f p.1) ∧ modulusOrd f p.1 = modulusOrd f p.2} := by
  rw [show {p : (ℕ → Bool) × (ℕ → Bool) |
      turingLe p.2 p.1 ∧ turingLe p.2 (f p.1) ∧ modulusOrd f p.1 = modulusOrd f p.2} =
      ({p | turingLe p.2 p.1} ∩ {p | turingLe p.2 (f p.1)}) ∩
      {p | modulusOrd f p.1 = modulusOrd f p.2} by ext p; simp [and_assoc]]
  exact isProjectiveSet_inter
    (isProjectiveSet_inter (isProjectiveSet_turingLe_prod.preimage continuous_swap)
      (isProjectiveSet_turingLe_fun hf continuous_snd continuous_fst))
    (isProjectiveSet_modulusOrd_eq hf hmp)

/-- **Theorem 3.7** (`thm:mp_part1measurepreserving`, `main.tex:737–763`, local-determinacy form):
every Turing-invariant, measure-preserving function whose `modulusOrd` uniformization games are
determined is above the identity on a cone. -/
theorem part1_measurePreserving_via_ordinalInvariant {f : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f)
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff (computableUniformizationSet
      {p : (ℕ → Bool) × (ℕ → Bool) |
        turingLe p.2 p.1 ∧ turingLe p.2 (f p.1) ∧ modulusOrd f p.1 = modulusOrd f p.2} c))) :
    IsAboveIdOnCone f :=
  isAboveIdOnCone_of_ordinalInvariant hinv hmp (isOrdinalInvariant_modulusOrd hmp)
    (not_isConstOnConeOrd_modulusOrd hmp) (isCofinal_modulusOrd_locus hmp) hdet

/-- **Theorem 3.7** (`thm:mp_part1measurepreserving`, projective form): under
`Descriptive.ProjectiveDeterminacy` alone (without `ProjectiveUniformization`), every projective
Turing-invariant measure-preserving function is above the identity on a cone. -/
theorem part1_measurePreserving_projective (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f)
    (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f) :
    IsAboveIdOnCone f :=
  part1_measurePreserving_via_ordinalInvariant hinv hmp fun c ↦
    hPD.isDetermined_of_isProjectiveSet <| isProjectiveSet_martinPointedPayoff <|
      isProjectiveSet_computableUniformizationSet
        (isProjectiveSet_modulusOrd_uniformizeRel hf hmp) c

/-- **Theorem 3.7** (Borel specialization under `Descriptive.ProjectiveDeterminacy`). -/
theorem part1_measurePreserving_borel (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f)
    (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f) :
    IsAboveIdOnCone f :=
  part1_measurePreserving_projective hPD (Measurable.isProjectiveFun hf) hinv hmp

/-! ### 4. Section 3.3: Application to Part 2 of Martin's Conjecture (`main.tex:780–838`) -/

section BranchMap

private theorem cantorOracle_eq_coe' (x : ℕ → Bool) :
    cantorOracle x = ((fun n ↦ Bool.toNat (x n)) : ℕ →. ℕ) := funext (cantorOracle_apply x)

private theorem computableIn_of_eq' {O : Set (ℕ →. ℕ)} {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : ComputableIn O f) (h : ∀ a, f a = g a) : ComputableIn O g :=
  RecursiveIn.of_eq hf fun a ↦ congrArg Part.some (h a)

private theorem computableIn_of_turingLe'' {x y : ℕ → Bool} (h : turingLe x y) {α β : Type*}
    [Primcodable α] [Primcodable β] {f : α → β} (hf : ComputableIn {cantorOracle x} f) :
    ComputableIn {cantorOracle y} f :=
  hf.subst fun _ hg ↦ (Set.mem_singleton_iff.mp hg) ▸ turingLe_iff_oracle.mp h

private theorem computableIn_natFind' {a : ℕ → Bool} {α : Type*} [Primcodable α]
    {P : α → ℕ → Prop} [∀ x, DecidablePred (P x)]
    (hP : ComputablePredIn {cantorOracle a} (fun q : α × ℕ ↦ P q.1 q.2))
    (hex : ∀ x, ∃ m, P x m) : ComputableIn {cantorOracle a} (fun x ↦ Nat.find (hex x)) := by
  rw [cantorOracle_eq_coe'] at hP ⊢
  refine computableIn_iff_rePredIn_graph.mpr ((hP.and (computablePredIn_forall_lt
    (P := fun x k ↦ ¬ P x k) hP.not)).rePredIn.of_eq fun ⟨x, m⟩ ↦ ⟨fun ⟨h1, h2⟩ ↦
      le_antisymm (Nat.find_min' _ h1) (not_lt.mp fun h ↦ h2 _ h (Nat.find_spec _)),
    fun hm ↦ by
      dsimp only at hm ⊢; rw [← hm]; exact ⟨Nat.find_spec _, fun _ ↦ Nat.find_min _⟩⟩)

/-- Every node `u` of a perfect tree `T` admits a code-indexed splitting extension in `T`. -/
theorem exists_splittingNode_code {T : tree Bool} (hT : IsPerfectTree T) (u : List Bool) :
    ∃ p : ℕ, u ∉ T ∨ (u <+: List.ofNatBool p ∧ List.ofNatBool p ++ [false] ∈ T ∧
      List.ofNatBool p ++ [true] ∈ T) := by
  classical
  exact if hu : u ∈ T then
    let ⟨v, huv, _, a, b, hab, ha, hb⟩ := hT.exists_isSplittingNode hu
    ⟨encode v, Or.inr (by rw [List.ofNatBool_encode]; cases a <;> cases b <;> simp_all)⟩
  else ⟨0, Or.inl hu⟩

/-- Least code-indexed splitting extension of `u` in a perfect binary tree `T`. -/
noncomputable def leastSplittingNode (T : tree Bool) (hT : IsPerfectTree T) (u : List Bool) :
    List Bool :=
  List.ofNatBool (@Nat.find _ (Classical.decPred _) (exists_splittingNode_code hT u))

/-- Definitional unfolding of `leastSplittingNode`. -/
theorem leastSplittingNode_def (T : tree Bool) (hT : IsPerfectTree T) (u : List Bool) :
    leastSplittingNode T hT u =
      List.ofNatBool (@Nat.find _ (Classical.decPred _) (exists_splittingNode_code hT u)) := rfl

private theorem leastSplittingNode_spec {T : tree Bool} (hT : IsPerfectTree T) {u : List Bool}
    (hu : u ∈ T) : u <+: leastSplittingNode T hT u ∧
      leastSplittingNode T hT u ++ [false] ∈ T ∧ leastSplittingNode T hT u ++ [true] ∈ T :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_splittingNode_code hT u)).resolve_left
    (not_not.mpr hu)

/-- Finite navigation prefix along a perfect tree `T` guided by the bits of `x : ℕ → Bool`. -/
noncomputable def pointedTreeNav (T : tree Bool) (hT : IsPerfectTree T) (x : ℕ → Bool)
    (n : ℕ) : List Bool :=
  Nat.rec [] (fun k u ↦ leastSplittingNode T hT u ++ [x k]) n

/-- Definitional unfolding of `pointedTreeNav`. -/
theorem pointedTreeNav_def (T : tree Bool) (hT : IsPerfectTree T) (x : ℕ → Bool) (n : ℕ) :
    pointedTreeNav T hT x n =
      Nat.rec [] (fun k u ↦ leastSplittingNode T hT u ++ [x k]) n := rfl

/-- Value of `pointedTreeNav` at `0`. -/
theorem pointedTreeNav_zero (T : tree Bool) (hT : IsPerfectTree T) (x : ℕ → Bool) :
    pointedTreeNav T hT x 0 = [] := rfl

/-- Step equation of `pointedTreeNav` at `n + 1`. -/
theorem pointedTreeNav_succ (T : tree Bool) (hT : IsPerfectTree T) (x : ℕ → Bool) (n : ℕ) :
    pointedTreeNav T hT x (n + 1) =
      leastSplittingNode T hT (pointedTreeNav T hT x n) ++ [x n] := rfl

private theorem pointedTreeNav_mem {T : tree Bool} (hT : IsPerfectTree T) (x : ℕ → Bool) :
    ∀ n : ℕ, pointedTreeNav T hT x n ∈ T
  | 0 => hT.nil_mem
  | n + 1 => by
    have hsp := leastSplittingNode_spec hT (pointedTreeNav_mem hT x n)
    rw [pointedTreeNav_succ]; cases x n; exacts [hsp.2.1, hsp.2.2]

private theorem pointedTreeNav_len {T : tree Bool} (hT : IsPerfectTree T) (x : ℕ → Bool) :
    ∀ n : ℕ, n ≤ (pointedTreeNav T hT x n).length
  | 0 => le_rfl
  | n + 1 => by
    have ih := pointedTreeNav_len hT x n
    have hle := (leastSplittingNode_spec hT (pointedTreeNav_mem hT x n)).1.length_le
    rw [pointedTreeNav_succ]; simp; omega

private theorem pointedTreeNav_congr {T : tree Bool} (hT : IsPerfectTree T) {x₁ x₂ : ℕ → Bool} :
    ∀ {n : ℕ}, (∀ k < n, x₁ k = x₂ k) → pointedTreeNav T hT x₁ n = pointedTreeNav T hT x₂ n
  | 0, _ => rfl
  | n + 1, h => by
    rw [pointedTreeNav_succ, pointedTreeNav_succ,
      pointedTreeNav_congr hT fun k hk ↦ h k (by omega), h n (Nat.lt_succ_self n)]

/-- Explicit continuous branch map `x ↦ x̃` (`main.tex:352, 801`) sending each `x : 2^ω` to a
branch of a pointed perfect tree `T` that is Turing equivalent to `x` whenever `x ≥_T T`. -/
noncomputable def pointedTreeBranch (T : tree Bool) (hT : IsPointedPerfectTree T)
    (x : ℕ → Bool) : ℕ → Bool :=
  fun i ↦ (pointedTreeNav T hT.1 x (i + 1)).getD i false

/-- Definitional unfolding of `pointedTreeBranch`. -/
theorem pointedTreeBranch_def (T : tree Bool) (hT : IsPointedPerfectTree T) (x : ℕ → Bool) :
    pointedTreeBranch T hT x = fun i ↦ (pointedTreeNav T hT.1 x (i + 1)).getD i false := rfl

private theorem seqPrefix_pointedTreeBranch {T : tree Bool} (hT : IsPointedPerfectTree T)
    (x : ℕ → Bool) (n : ℕ) :
    seqPrefix (pointedTreeBranch T hT x) (pointedTreeNav T hT.1 x n).length =
      pointedTreeNav T hT.1 x n := by
  have hmono : ∀ {m k : ℕ}, m ≤ k → pointedTreeNav T hT.1 x m <+: pointedTreeNav T hT.1 x k :=
    fun {m k} h ↦ Nat.le_induction (List.prefix_refl _) (fun r _ ih ↦ ih.trans <|
      (leastSplittingNode_spec hT.1 (pointedTreeNav_mem hT.1 x r)).1.trans
        (List.prefix_append _ _)) k h
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi1 : i < (pointedTreeNav T hT.1 x (i + 1)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (pointedTreeNav_len hT.1 x (i + 1))
  simp only [getElem_seqPrefix, pointedTreeBranch, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi1, Option.getD_some]
  rw [(hmono (le_max_right n (i + 1))).getElem hi1,
    ← (hmono (le_max_left n (i + 1))).getElem (by simpa using hi)]

/-- `pointedTreeBranch T hT` is continuous on Cantor space. -/
theorem continuous_pointedTreeBranch (T : tree Bool) (hT : IsPointedPerfectTree T) :
    Continuous (pointedTreeBranch T hT) := by
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt, nhds_discrete (α := Bool), Filter.tendsto_pure]
  refine Filter.mem_of_superset ((isOpen_wordCylinder (seqPrefix x (i + 1))).mem_nhds
    (self_mem_wordCylinder_seqPrefix x (i + 1))) fun x' hx' ↦ ?_
  have hpref : ∀ k < i + 1, x' k = x k := fun k hk ↦
    (mem_wordCylinder_iff.mp hx' k (by simpa using hk)).trans (getElem_seqPrefix x (i + 1) k _)
  change pointedTreeBranch T hT x' i = pointedTreeBranch T hT x i
  rw [pointedTreeBranch, pointedTreeBranch, pointedTreeNav_congr hT.1 hpref]

/-- Every output of `pointedTreeBranch T hT` lies in `body T`. -/
theorem pointedTreeBranch_mem_body (T : tree Bool) (hT : IsPointedPerfectTree T) (x : ℕ → Bool) :
    pointedTreeBranch T hT x ∈ body T := fun k ↦
  mem_of_prefix (seqPrefix_pointedTreeBranch hT x k ▸
    seqPrefix_prefix_of_le (pointedTreeBranch T hT x) (pointedTreeNav_len hT.1 x k))
    (pointedTreeNav_mem hT.1 x k)

/-- For every `x ∈ turingCone (treeToCantor T)`, `pointedTreeBranch T hT x` is Turing equivalent
to `x` (`main.tex:352, 801`). -/
theorem pointedTreeBranch_turingEquiv (T : tree Bool) (hT : IsPointedPerfectTree T)
    {x : ℕ → Bool} (hx : x ∈ turingCone (treeToCantor T)) :
    turingEquiv x (pointedTreeBranch T hT x) := by
  let y := pointedTreeBranch T hT x
  have hy_body : y ∈ body T := pointedTreeBranch_mem_body T hT x
  have hTm : ComputablePredIn {cantorOracle (treeToCantor T)} (fun u : List Bool ↦ u ∈ T) :=
    computablePredIn_iff.mpr ⟨fun u ↦ treeToCantor T (encode u),
      (turingLe_iff_computableIn.mp (turingLe_refl _)).comp Primrec.encode.computableIn,
      fun u ↦ (treeToCantor_encode_eq_true_iff T u).symm⟩
  have hsplit_c : ComputableIn {cantorOracle (treeToCantor T)} (leastSplittingNode T hT.1) := by
    let hv := Primrec.list_ofNatBool.comp (Primrec.snd (α := List Bool))
    have hpref : ComputablePredIn {cantorOracle (treeToCantor T)}
        (fun q : List Bool × ℕ ↦ q.1 <+: List.ofNatBool q.2) :=
      (computablePredIn_eq ComputableIn.fst (Primrec.list_take.computableIn.comp
        ((Primrec.list_length.computableIn.comp ComputableIn.fst).pair hv.computableIn))).of_eq
        fun _ ↦ List.prefix_iff_eq_take.symm
    exact Primrec.list_ofNatBool.computableIn.comp <|
      @computableIn_natFind' (treeToCantor T) (List Bool) _ _ (fun _ ↦ Classical.decPred _)
        ((hTm.preimage (ComputableIn.fst (α := List Bool) (β := ℕ))).not.or <| hpref.and <|
          (hTm.preimage (Primrec.list_concat.comp hv (Primrec.const false)).computableIn).and
            (hTm.preimage (Primrec.list_concat.comp hv (Primrec.const true)).computableIn))
        (exists_splittingNode_code hT.1)
  have hy_le : turingLe y (turingJoin (treeToCantor T) x) := by
    let hsp' := computableIn_of_turingLe'' (turingLe_turingJoin_left (treeToCantor T) x) hsplit_c
    let hx' := turingLe_iff_computableIn.mp (turingLe_turingJoin_right (treeToCantor T) x)
    have hst : ComputableIn₂ {cantorOracle (turingJoin (treeToCantor T) x)}
        (fun (_ : ℕ) (q : ℕ × List Bool) ↦ leastSplittingNode T hT.1 q.2 ++ [x q.1]) :=
      Primrec.list_concat.computableIn.comp
        ((hsp'.comp (ComputableIn.snd.comp ComputableIn.snd)).pair
          (hx'.comp (ComputableIn.fst.comp ComputableIn.snd)))
    have hnav_c : ComputableIn {cantorOracle (turingJoin (treeToCantor T) x)}
        (pointedTreeNav T hT.1 x) :=
      computableIn_of_eq' (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hst)
        (Nat.rec rfl fun n ih ↦ by dsimp only [id_eq] at ih ⊢; rw [ih]; rfl)
    exact turingLe_iff_computableIn.mpr <| computableIn_of_eq'
      ((Primrec.list_getD false).computableIn.comp
        ((hnav_c.comp Primrec.succ.computableIn).pair ComputableIn.id)) fun _ ↦ rfl
  have hx_le : turingLe x (turingJoin (treeToCantor T) y) := by
    let hsp' := computableIn_of_turingLe'' (turingLe_turingJoin_left (treeToCantor T) y) hsplit_c
    let hy' := turingLe_iff_computableIn.mp (turingLe_turingJoin_right (treeToCantor T) y)
    have hbit : ∀ k : ℕ, x k = y (leastSplittingNode T hT.1 (pointedTreeNav T hT.1 x k)).length :=
      fun k ↦ by
        simpa [pointedTreeNav] using (mem_wordCylinder_iff.mp (mem_wordCylinder_iff_seqPrefix_eq.mpr
          (seqPrefix_pointedTreeBranch hT x (k + 1)))
          (leastSplittingNode T hT.1 (pointedTreeNav T hT.1 x k)).length
          (by simp [pointedTreeNav])).symm
    have hsp2 := hsp'.comp
      (ComputableIn.snd.comp (ComputableIn.snd (α := ℕ) (β := ℕ × List Bool)))
    have hst : ComputableIn₂ {cantorOracle (turingJoin (treeToCantor T) y)}
        (fun (_ : ℕ) (q : ℕ × List Bool) ↦
          leastSplittingNode T hT.1 q.2 ++ [y (leastSplittingNode T hT.1 q.2).length]) :=
      Primrec.list_concat.computableIn.comp
        (hsp2.pair (hy'.comp (Primrec.list_length.computableIn.comp hsp2)))
    have hnav_c : ComputableIn {cantorOracle (turingJoin (treeToCantor T) y)}
        (pointedTreeNav T hT.1 x) :=
      computableIn_of_eq' (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hst)
        (Nat.rec rfl fun n ih ↦ by dsimp only [id_eq] at ih ⊢; rw [ih, ← hbit n]; rfl)
    exact turingLe_iff_computableIn.mpr <| computableIn_of_eq'
      (hy'.comp (Primrec.list_length.computableIn.comp (hsp'.comp hnav_c))) fun k ↦ (hbit k).symm
  exact turingEquiv_iff.mpr
    ⟨turingLe_trans hx_le (turingJoin_turingLe_iff.mpr ⟨hT.2 y hy_body, turingLe_refl y⟩),
     turingLe_trans hy_le (turingJoin_turingLe_iff.mpr ⟨hx, turingLe_refl x⟩)⟩

end BranchMap

/-- Totalized Borel extension of an oracle functional `c : Code` on Cantor space `ℕ → Bool`,
returning `true` on input `n` iff `1 ∈ Code.eval (cantorOracle x) c n`. -/
noncomputable def evalCodeCantor (c : Code) (x : ℕ → Bool) (n : ℕ) : Bool :=
  @decide (1 ∈ Code.eval (cantorOracle x) c n) (Classical.propDecidable _)

/-- Definitional unfolding of `evalCodeCantor`. -/
theorem evalCodeCantor_def (c : Code) (x : ℕ → Bool) (n : ℕ) :
    evalCodeCantor c x n =
      @decide (1 ∈ Code.eval (cantorOracle x) c n) (Classical.propDecidable _) := rfl

private theorem measurable_evalCodeCantor (c : Code) : Measurable (evalCodeCantor c) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  have hopen : IsOpen {x : ℕ → Bool | 1 ∈ Code.eval (cantorOracle x) c n} := by
    have hEq : {x : ℕ → Bool | 1 ∈ Code.eval (cantorOracle x) c n} =
        ⋃ k : ℕ, ⋃ d ∈ {d : Code.Halt | d.output = 1},
          {x : ℕ → Bool | Code.evaln (Code.partAnswers (cantorOracle x)) k c n = some d} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle x))
        (fun _ _ ↦ Code.partAnswers_eq_some_iff)]
      exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_comm
    rw [hEq]
    exact isOpen_iUnion fun k ↦ isOpen_iUnion fun d ↦ isOpen_iUnion fun _ ↦
      (isClopen_evaln_cantor k c n d).2
  have hfun : (fun x : ℕ → Bool ↦ evalCodeCantor c x n) =
      fun x ↦ @ite _ (x ∈ {y : ℕ → Bool | 1 ∈ Code.eval (cantorOracle y) c n})
        (Classical.propDecidable _) true false := by
    funext x; by_cases h : 1 ∈ Code.eval (cantorOracle x) c n <;> simp [evalCodeCantor, h]
  rw [hfun]
  exact Measurable.ite hopen.measurableSet measurable_const measurable_const

private theorem evalCodeCantor_eq_of_computesOn {c : Code} {S : Set (ℕ → Bool)}
    {k : (ℕ → Bool) → (ℕ → Bool)} (hc : ComputesOn c S k) {x : ℕ → Bool} (hx : x ∈ S) :
    evalCodeCantor c x = k x := by
  funext n
  cases hkn : k x n with
  | false =>
    have hm0 : 0 ∈ Code.eval (cantorOracle x) c n := by simpa [hkn] using hc x hx n
    have hnot1 : 1 ∉ Code.eval (cantorOracle x) c n := fun hm1 ↦
      absurd (Part.mem_unique hm0 hm1) (by decide)
    simp [evalCodeCantor, hnot1]
  | true =>
    have hm1 : 1 ∈ Code.eval (cantorOracle x) c n := by simpa [hkn] using hc x hx n
    simp [evalCodeCantor, hm1]

/-- The "difference" function `h(x) = g(k(x̃))` on `Cone(T)` (and `zeroReal` outside `Cone(T)`)
constructed in the proof of Theorem 3.8 (`main.tex:803`). -/
noncomputable def diffFunOf (g : (ℕ → Bool) → (ℕ → Bool)) (T : tree Bool)
    (hT : IsPointedPerfectTree T) (c₀ : Code) (x : ℕ → Bool) : ℕ → Bool :=
  @ite _ (x ∈ turingCone (treeToCantor T)) (Classical.propDecidable _)
    (g (evalCodeCantor c₀ (pointedTreeBranch T hT x))) zeroReal

/-- Definitional unfolding of `diffFunOf`. -/
theorem diffFunOf_def (g : (ℕ → Bool) → (ℕ → Bool)) (T : tree Bool)
    (hT : IsPointedPerfectTree T) (c₀ : Code) (x : ℕ → Bool) :
    diffFunOf g T hT c₀ x =
      @ite _ (x ∈ turingCone (treeToCantor T)) (Classical.propDecidable _)
        (g (evalCodeCantor c₀ (pointedTreeBranch T hT x))) zeroReal := rfl

private theorem isProjectiveFun_diffFunOf {g : (ℕ → Bool) → (ℕ → Bool)} (hg : IsProjectiveFun g)
    (T : tree Bool) (hT : IsPointedPerfectTree T) (c₀ : Code) :
    IsProjectiveFun (diffFunOf g T hT c₀) := by
  rw [isProjectiveFun_def] at hg ⊢
  let φ : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ evalCodeCantor c₀ (pointedTreeBranch T hT x)
  have hφ_graph : IsProjectiveSet
      {q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) | φ q.1.1 = q.2} :=
    isProjectiveSet_of_measurableSet <| measurableSet_eq_fun
      (((measurable_evalCodeCantor c₀).comp
        (continuous_pointedTreeBranch T hT).measurable).comp
        (measurable_fst.comp measurable_fst)) measurable_snd
  have hgφ : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | g (φ p.1) = p.2} := by
    rw [show {p : (ℕ → Bool) × (ℕ → Bool) | g (φ p.1) = p.2} =
        {p | ∃ w : ℕ → Bool, (p, w) ∈
          {q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) | φ q.1.1 = q.2} ∩
          ((fun q ↦ (q.2, q.1.2)) ⁻¹' {r | g r.1 = r.2})} by
      ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      exact ⟨fun h ↦ ⟨φ x, rfl, h⟩, fun ⟨_, hw, hgw⟩ ↦ hw ▸ hgw⟩]
    exact isProjectiveSet_exists_polish <| isProjectiveSet_inter hφ_graph <|
      hg.preimage (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hcone : IsProjectiveSet
      ((Prod.fst : (ℕ → Bool) × (ℕ → Bool) → ℕ → Bool) ⁻¹' turingCone (treeToCantor T)) :=
    isProjectiveSet_of_measurableSet
      ((measurableSet_turingCone (treeToCantor T)).preimage measurable_fst)
  have hzero : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | p.2 = zeroReal} :=
    (isClosed_eq continuous_snd continuous_const).isProjectiveSigma_one.isProjectiveSet le_rfl
  rw [show {p : (ℕ → Bool) × (ℕ → Bool) | diffFunOf g T hT c₀ p.1 = p.2} =
      ((Prod.fst ⁻¹' turingCone (treeToCantor T)) ∩ {p | g (φ p.1) = p.2}) ∪
      ((Prod.fst ⁻¹' turingCone (treeToCantor T))ᶜ ∩ {p | p.2 = zeroReal}) by
    ext ⟨x, y⟩
    simp only [diffFunOf_def, φ, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage,
      mem_compl_iff]
    by_cases hx : x ∈ turingCone (treeToCantor T) <;> simp [hx, eq_comm]]
  exact isProjectiveSet_union (isProjectiveSet_inter hcone hgφ)
    (isProjectiveSet_inter (isProjectiveSet_compl hcone) hzero)

private theorem martinLe_of_turingEquiv_imp_of_forall_le {f g : (ℕ → Bool) → (ℕ → Bool)}
    (hf_inc : ∀ x : ℕ → Bool, turingLe x (f x)) (hg_id : IsAboveIdOnCone g)
    (himp : ∀ x y : ℕ → Bool, turingEquiv (f x) (f y) → turingEquiv (g x) (g y))
    (hdet_inv : ∀ d : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f p.2} d)))
    (hdet_cone : ∀ (T : tree Bool) (hT : IsPointedPerfectTree T) (c₀ : Code) (a : ℕ → Bool),
      IsDetermined (martinPointedPayoff {z : ℕ → Bool | turingLe a (diffFunOf g T hT c₀ z)}))
    (hdet_ord : ∀ (T : tree Bool) (hT : IsPointedPerfectTree T) (c₀ : Code),
      IsMeasurePreserving (diffFunOf g T hT c₀) →
      ∀ d : Code, IsDetermined (martinPointedPayoff (computableUniformizationSet
        {p : (ℕ → Bool) × (ℕ → Bool) |
          turingLe p.2 p.1 ∧ turingLe p.2 (diffFunOf g T hT c₀ p.1) ∧
          modulusOrd (diffFunOf g T hT c₀) p.1 = modulusOrd (diffFunOf g T hT c₀) p.2} d))) :
    MartinLe f g := by
  obtain ⟨c₂, hc₂⟩ := hg_id
  obtain ⟨T, k, hT, ⟨c₀, hc₀⟩, hk_inv⟩ :=
    exists_pointedPerfectTree_computable_rightInverse hf_inc hdet_inv
  let h := diffFunOf g T hT c₀
  have hk'_inv : ∀ b ∈ body T, f (evalCodeCantor c₀ b) = b := fun b hb ↦ by
    rw [evalCodeCantor_eq_of_computesOn hc₀ hb]; exact hk_inv b hb
  have hinv_h : IsTuringInvariant h := fun x₁ x₂ hx ↦ by
    have hcone : x₁ ∈ turingCone (treeToCantor T) ↔ x₂ ∈ turingCone (treeToCantor T) :=
      ⟨fun h1 ↦ turingLe_trans h1 (turingEquiv_iff.mp hx).1,
       fun h2 ↦ turingLe_trans h2 (turingEquiv_iff.mp hx).2⟩
    by_cases hx1 : x₁ ∈ turingCone (treeToCantor T)
    · have hx2 : x₂ ∈ turingCone (treeToCantor T) := hcone.mp hx1
      simp only [h, diffFunOf_def, hx1, hx2, ↓reduceIte]
      refine himp _ _ ?_
      rw [hk'_inv _ (pointedTreeBranch_mem_body T hT x₁),
        hk'_inv _ (pointedTreeBranch_mem_body T hT x₂)]
      exact turingEquiv_trans (turingEquiv_symm (pointedTreeBranch_turingEquiv T hT hx1))
        (turingEquiv_trans hx (pointedTreeBranch_turingEquiv T hT hx2))
    · have hx2 : x₂ ∉ turingCone (treeToCantor T) := fun h2 ↦ hx1 (hcone.mpr h2)
      simp only [h, diffFunOf_def, hx1, hx2, ↓reduceIte]; rfl
  have hhf : ∀ y : ℕ → Bool, f y ∈ turingCone (treeToCantor T) → turingEquiv (h (f y)) (g y) :=
    fun y hfy ↦ by
      simp only [h, diffFunOf_def, hfy, ↓reduceIte]
      refine himp _ _ ?_
      rw [hk'_inv _ (pointedTreeBranch_mem_body T hT (f y))]
      exact turingEquiv_symm (pointedTreeBranch_turingEquiv T hT hfy)
  have hmp_h : IsMeasurePreserving h := fun a ↦ by
    let A : Set (ℕ → Bool) := {z | turingLe a (h z)}
    have hA_inv : IsTuringInvariantSet A := fun _ _ hz ↦
      ⟨fun h1 ↦ turingLe_trans h1 (turingEquiv_iff.mp (hinv_h hz)).1,
       fun h2 ↦ turingLe_trans h2 (turingEquiv_iff.mp (hinv_h hz)).2⟩
    have hA_cof : IsCofinal A := fun b ↦ by
      let w := turingJoin (turingJoin a b) (turingJoin c₂ (treeToCantor T))
      have hw_fw : turingLe w (f w) := hf_inc w
      have hfw_T : f w ∈ turingCone (treeToCantor T) :=
        turingLe_trans (turingLe_trans (turingLe_turingJoin_right _ _)
          (turingLe_turingJoin_right _ _)) hw_fw
      have ha_hfw : turingLe a (h (f w)) :=
        turingLe_trans (turingLe_trans
          (turingLe_trans (turingLe_turingJoin_left a b) (turingLe_turingJoin_left _ _))
          (hc₂ w (turingLe_trans (turingLe_turingJoin_left _ _) (turingLe_turingJoin_right _ _))))
          (turingEquiv_iff.mp (hhf w hfw_T)).2
      exact ⟨f w, ha_hfw, turingLe_trans
        (turingLe_trans (turingLe_turingJoin_right a b) (turingLe_turingJoin_left _ _)) hw_fw⟩
    rcases martin_cone_theorem hA_inv (hdet_cone T hT c₀ a) with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact ⟨d, fun _ hz ↦ hd hz⟩
    · obtain ⟨z, hzA, hdz⟩ := hA_cof d; exact (hd hdz hzA).elim
  obtain ⟨d, hd⟩ := part1_measurePreserving_via_ordinalInvariant hinv_h hmp_h
    (hdet_ord T hT c₀ hmp_h)
  refine ⟨turingJoin d (treeToCantor T), fun x hx ↦ ?_⟩
  have hfx_T : f x ∈ turingCone (treeToCantor T) :=
    turingLe_trans (turingLe_trans (turingLe_turingJoin_right _ _) hx) (hf_inc x)
  exact turingLe_trans
    (hd (f x) (turingLe_trans (turingLe_trans (turingLe_turingJoin_left _ _) hx) (hf_inc x)))
    (turingEquiv_iff.mp (hhf x hfx_T)).1

/-- **Theorem 3.8** (`main.tex:790–837`, local-determinacy form): if `f, g : 2^ω → 2^ω` are
Turing-invariant and above the identity on a cone, `f(x) ≡_T f(y) → g(x) ≡_T g(y)` for all
`x, y`, and the inversion, cone, and `modulusOrd` uniformization games for shifted `f` and
`diffFunOf` are determined, then `f ≤_M g`. -/
theorem martinLe_of_turingEquiv_imp {f g : (ℕ → Bool) → (ℕ → Bool)}
    (hinv_f : IsTuringInvariant f) (hinv_g : IsTuringInvariant g)
    (hf_id : IsAboveIdOnCone f) (hg_id : IsAboveIdOnCone g)
    (himp : ∀ x y : ℕ → Bool, turingEquiv (f x) (f y) → turingEquiv (g x) (g y))
    (hdet_inv : ∀ c : ℕ → Bool, ∀ d : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet
        {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f (turingJoin p.2 c)} d)))
    (hdet_cone : ∀ (c : ℕ → Bool) (T : tree Bool) (hT : IsPointedPerfectTree T) (c₀ : Code)
      (a : ℕ → Bool),
      IsDetermined (martinPointedPayoff
        {z : ℕ → Bool | turingLe a (diffFunOf (fun x ↦ g (turingJoin x c)) T hT c₀ z)}))
    (hdet_ord : ∀ (c : ℕ → Bool) (T : tree Bool) (hT : IsPointedPerfectTree T) (c₀ : Code),
      IsMeasurePreserving (diffFunOf (fun x ↦ g (turingJoin x c)) T hT c₀) →
      ∀ d : Code, IsDetermined (martinPointedPayoff (computableUniformizationSet
        {p : (ℕ → Bool) × (ℕ → Bool) |
          turingLe p.2 p.1 ∧
          turingLe p.2 (diffFunOf (fun x ↦ g (turingJoin x c)) T hT c₀ p.1) ∧
          modulusOrd (diffFunOf (fun x ↦ g (turingJoin x c)) T hT c₀) p.1 =
            modulusOrd (diffFunOf (fun x ↦ g (turingJoin x c)) T hT c₀) p.2} d))) :
    MartinLe f g := by
  obtain ⟨c₁, hc₁⟩ := hf_id
  obtain ⟨c₂, hc₂⟩ := hg_id
  let fS : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ f (turingJoin x c₁)
  let gS : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ g (turingJoin x c₁)
  have hfS_inc : ∀ x, turingLe x (fS x) := fun x ↦
    turingLe_trans (turingLe_turingJoin_left x c₁)
      (hc₁ (turingJoin x c₁) (turingLe_turingJoin_right x c₁))
  have hgS_id : IsAboveIdOnCone gS := ⟨c₂, fun x hx ↦
    turingLe_trans (turingLe_turingJoin_left x c₁)
      (hc₂ (turingJoin x c₁) (turingLe_trans hx (turingLe_turingJoin_left x c₁)))⟩
  obtain ⟨d, hd⟩ := martinLe_of_turingEquiv_imp_of_forall_le hfS_inc hgS_id
    (fun x y h ↦ himp _ _ h) (hdet_inv c₁) (hdet_cone c₁) (hdet_ord c₁)
  refine ⟨turingJoin d c₁, fun x hx ↦ ?_⟩
  have hxeq : turingEquiv (turingJoin x c₁) x :=
    turingEquiv_iff.mpr ⟨turingJoin_turingLe_iff.mpr
      ⟨turingLe_refl x, turingLe_trans (turingLe_turingJoin_right d c₁) hx⟩,
      turingLe_turingJoin_left x c₁⟩
  exact turingLe_trans (turingEquiv_iff.mp (hinv_f hxeq)).2 <|
    turingLe_trans (hd x (turingLe_trans (turingLe_turingJoin_left d c₁) hx))
      (turingEquiv_iff.mp (hinv_g hxeq)).1

/-- **Theorem 3.8** (`main.tex:790–837`, projective form): under
`Descriptive.ProjectiveDeterminacy`, if projective Turing-invariant `f, g` are above the identity
on a cone and `f(x) ≡_T f(y) → g(x) ≡_T g(y)` for all `x, y`, then `f ≤_M g`. -/
theorem martinLe_of_turingEquiv_imp_projective (hPD : ProjectiveDeterminacy)
    {f g : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hg : IsProjectiveFun g)
    (hinv_f : IsTuringInvariant f) (hinv_g : IsTuringInvariant g)
    (hf_id : IsAboveIdOnCone f) (hg_id : IsAboveIdOnCone g)
    (himp : ∀ x y : ℕ → Bool, turingEquiv (f x) (f y) → turingEquiv (g x) (g y)) :
    MartinLe f g := by
  have hgShift : ∀ c : ℕ → Bool, IsProjectiveFun (fun x ↦ g (turingJoin x c)) := fun c ↦ by
    rw [isProjectiveFun_def] at hg ⊢
    exact hg.preimage ((continuous_turingJoin.comp (continuous_fst.prodMk continuous_const)).prodMk
      continuous_snd)
  refine martinLe_of_turingEquiv_imp hinv_f hinv_g hf_id hg_id himp ?_ ?_ ?_
  · intro c d
    rw [isProjectiveFun_def] at hf
    have hR : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f (turingJoin p.2 c)} := by
      rw [show {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = f (turingJoin p.2 c)} =
          (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (turingJoin p.2 c, p.1)) ⁻¹' {p | f p.1 = p.2} by
        ext ⟨x, y⟩; simp [eq_comm]]
      exact hf.preimage
        ((continuous_turingJoin.comp (continuous_snd.prodMk continuous_const)).prodMk
          continuous_fst)
    exact hPD.isDetermined_of_isProjectiveSet
      (isProjectiveSet_martinPointedPayoff (isProjectiveSet_computableUniformizationSet hR d))
  · intro c T hT c₀ a
    exact hPD.isDetermined_of_isProjectiveSet <| isProjectiveSet_martinPointedPayoff <|
      isProjectiveSet_turingLe_fun (isProjectiveFun_diffFunOf (hgShift c) T hT c₀)
        continuous_const continuous_id
  · intro c T hT c₀ hmp d
    exact hPD.isDetermined_of_isProjectiveSet <| isProjectiveSet_martinPointedPayoff <|
      isProjectiveSet_computableUniformizationSet
        (isProjectiveSet_modulusOrd_uniformizeRel
          (isProjectiveFun_diffFunOf (hgShift c) T hT c₀) hmp) d

/-- **Theorem 3.8** (Borel specialization under `Descriptive.ProjectiveDeterminacy`). -/
theorem martinLe_of_turingEquiv_imp_borel (hPD : ProjectiveDeterminacy)
    {f g : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f) (hg : Measurable g)
    (hinv_f : IsTuringInvariant f) (hinv_g : IsTuringInvariant g)
    (hf_id : IsAboveIdOnCone f) (hg_id : IsAboveIdOnCone g)
    (himp : ∀ x y : ℕ → Bool, turingEquiv (f x) (f y) → turingEquiv (g x) (g y)) :
    MartinLe f g :=
  martinLe_of_turingEquiv_imp_projective hPD (Measurable.isProjectiveFun hf)
    (Measurable.isProjectiveFun hg) hinv_f hinv_g hf_id hg_id himp

/-! ### 5. Section 4.2, Theorem 4.8 (`main.tex:1120–1126`) -/

/-- **Theorem 4.8** (`main.tex:1120–1126`): Part 1 of Martin's Conjecture holds for all projective
order-preserving functions under `Descriptive.ProjectiveDeterminacy`, proved via the Section 4.2
reduction to measure-preserving functions (`orderPreserving_const_or_measurePreserving_projective`
and `part1_measurePreserving_projective`). -/
theorem part1_orderPreserving_via_measurePreserving_projective (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hop : IsOrderPreserving f) :
    IsConstOnCone f ∨ IsAboveIdOnCone f :=
  (orderPreserving_const_or_measurePreserving_projective hPD hf hop).imp_right fun hmp ↦
    part1_measurePreserving_projective hPD hf hop.isTuringInvariant hmp

end Papers.arxiv_2305_19646
