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
public import Papers.arxiv_2305_19646.ExactPair
public import Papers.arxiv_2305_19646.MeasurePreserving

import Mathlib.SetTheory.Ordinal.Family

/-!
# Generalizations to Arithmetic Degrees, Non-Invariant Functions, and Turing Ideals

Formalization of Sections 6.1–6.3 (`main.tex:1717–1880`) of Patrick Lutz and Benjamin Siskind,
*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*
(`arXiv:2305.19646`, JAMS 2024), together with concrete intended-domain joint non-vacuity
witnesses, under standard Lean axioms (with explicit `Descriptive.ProjectiveDeterminacy` and
`ProjectiveUniformization` hypotheses where the source invokes $\mathrm{AD}$ or
$\mathrm{Unif}_{\mathbb{R}}$):

- **§6.1 Other Degree Structures — Arithmetic Degrees (`main.tex:1724–1788`)**: Borel
  measurability of `turingJump` and `arithLe`, arithmetic invariance, arithmetic
  measure-preservation, Turing-increasing arithmetic moduli, Theorem 6.2
  (`part1_arithMeasurePreserving_of_modulus`, `part1_arithMeasurePreserving_projective`,
  `part1_arithMeasurePreserving_borel`), and the Remark at L1784 showing that any counterexample
  to Part 1 for arithmetically order-preserving functions fails to be arithmetically
  measure-preserving.
- **§6.2 Non-Invariant Functions (`main.tex:1789–1823`)**: Theorem 6.4 without Turing invariance,
  proved both via uniformization (`part1_nonInvariant_measurePreserving_projective_of_unif`,
  `part1_nonInvariant_measurePreserving_borel_of_unif`) and from `ProjectiveDeterminacy` alone
  via `modulusOrd` (`part1_nonInvariant_measurePreserving_projective`,
  `part1_nonInvariant_measurePreserving_borel`).
- **§6.3 Ideal-Valued Functions (`main.tex:1824–1880`)**: measure-preserving and order-preserving
  maps `2^ω → Spec(D_T)`, Theorem 6.6 (`mem_self_onCone_of_increasingModulusIdeal`,
  `mem_self_onCone_of_isMeasurePreservingIdeal_projective`), and the Remark at L1874 turning an
  arithmetically order-preserving counterexample into an ideal-valued counterexample
  (`arithIdealOf`, `counterexample_orderPreservingIdeal_of_arithOP`).
- **Intended-domain joint non-vacuity witnesses**: explicit verification on `turingJump`,
  `(turingJump, turingJump ∘ turingJump)`, a genuinely non-Turing-invariant jump switch
  `nonInvJump`, and the principal jump ideal map `principalJumpIdeal`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 6.1 (L1724–1788): Definition (L1744), Theorem 6.2 (L1752–1766), Remark (L1784).
  - Section 6.2 (L1789–1823): Theorem 6.4 (L1807–1819), Remark on $\mathrm{AD} + \mathrm{DC}_\R$
    (L1791).
  - Section 6.3 (L1824–1880): Definitions (L1841, L1868), Theorem 6.6 (L1850–1866), Remark
    (L1874–1878).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Descriptive Descriptive.Tree MeasureTheory Ordinal Set
open PaperLib.Oracle.Single TauCeti.Oracle.Single TopologicalSpace Topology

/-! ### Private projective-set closure helpers -/

section ProjectiveHelpers

private theorem isProjectiveSet_of_measurableSet' {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) : IsProjectiveSet A :=
  (measurableSet_iff_isProjectiveDelta_one.mp hA).isProjectiveSet le_rfl

private theorem isProjectiveSet_compl' {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsProjectiveSet A) : IsProjectiveSet Aᶜ :=
  let ⟨n, hn, hAn⟩ := hA
  ⟨n + 1, Nat.le_add_left 1 n, hAn.isProjectivePi_compl.isProjectiveSigma_succ hn⟩

private theorem isProjectiveSet_inter' {X : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {A B : Set X} (hA : IsProjectiveSet A) (hB : IsProjectiveSet B) : IsProjectiveSet (A ∩ B) :=
  let ⟨m, hm, hAm⟩ := hA
  let ⟨n, _, hBn⟩ := hB
  ⟨max m n, hm.trans (le_max_left m n),
    (hAm.mono (le_max_left m n)).inter (hBn.mono (le_max_right m n))⟩

private theorem isProjectiveSet_union' {X : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {A B : Set X} (hA : IsProjectiveSet A) (hB : IsProjectiveSet B) : IsProjectiveSet (A ∪ B) :=
  let ⟨m, hm, hAm⟩ := hA
  let ⟨n, _, hBn⟩ := hB
  ⟨max m n, hm.trans (le_max_left m n),
    (hAm.mono (le_max_left m n)).union (hBn.mono (le_max_right m n))⟩

private theorem isProjectiveSet_exists_polish' {X P : Type} [TopologicalSpace X]
    [TopologicalSpace P] [PolishSpace P] {B : Set (X × P)} (hB : IsProjectiveSet B) :
    IsProjectiveSet {x : X | ∃ y : P, (x, y) ∈ B} :=
  let ⟨n, hn, hBn⟩ := hB; ⟨n, hn, hBn.setOf_exists_of_polish⟩

private theorem isProjectiveSet_forall_polish' {X P : Type} [TopologicalSpace X]
    [TopologicalSpace P] [PolishSpace P] {B : Set (X × P)} (hB : IsProjectiveSet B) :
    IsProjectiveSet {x : X | ∀ y : P, (x, y) ∈ B} := by
  have hEq : {x : X | ∀ y : P, (x, y) ∈ B} = ({x : X | ∃ y : P, (x, y) ∈ Bᶜ})ᶜ := by ext x; simp
  rw [hEq]
  exact isProjectiveSet_compl' (isProjectiveSet_exists_polish' (isProjectiveSet_compl' hB))

private theorem isProjectiveSet_turingLe_prod' :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2} :=
  isProjectiveSet_of_measurableSet' measurableSet_turingLe_prod

private theorem isProjectiveSet_rel_fun {X : Type} [TopologicalSpace X] [PolishSpace X]
    {R : Set ((ℕ → Bool) × (ℕ → Bool))} (hR : IsProjectiveSet R)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f)
    {g₁ g₂ : X → ℕ → Bool} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    IsProjectiveSet {x : X | (g₁ x, f (g₂ x)) ∈ R} := by
  rw [isProjectiveFun_def] at hf
  have hEq : {x : X | (g₁ x, f (g₂ x)) ∈ R} =
      {x : X | ∃ w : ℕ → Bool, (x, w) ∈
        ((fun q : X × (ℕ → Bool) ↦ (g₂ q.1, q.2)) ⁻¹' {p | f p.1 = p.2}) ∩
        ((fun q : X × (ℕ → Bool) ↦ (g₁ q.1, q.2)) ⁻¹' R)} := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun h ↦ ⟨f (g₂ x), rfl, h⟩, fun ⟨_, hw, hmem⟩ ↦ hw ▸ hmem⟩
  rw [hEq]
  exact isProjectiveSet_exists_polish' <| isProjectiveSet_inter'
    (hf.preimage ((hg₂.comp continuous_fst).prodMk continuous_snd))
    (hR.preimage ((hg₁.comp continuous_fst).prodMk continuous_snd))

private theorem isDetermined_rightInverse_of_isProjectiveFun (hPD : ProjectiveDeterminacy)
    {g : (ℕ → Bool) → (ℕ → Bool)} (hg : IsProjectiveFun g) (c : Code) :
    IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} c)) := by
  rw [isProjectiveFun_def] at hg
  have hR : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} := by
    have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} =
        Prod.swap ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | g p.1 = p.2} := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [hEq]; exact hg.preimage continuous_swap
  exact hPD.isDetermined_of_isProjectiveSet
    (isProjectiveSet_martinPointedPayoff (isProjectiveSet_computableUniformizationSet hR c))

end ProjectiveHelpers

/-! ### 1. Section 6.1: Other Degree Structures — Arithmetic Degrees (`main.tex:1724–1788`) -/

/-- A function `f : 2^ω → 2^ω` is **arithmetically invariant** if `x ≡_A y → f(x) ≡_A f(y)`
(`main.tex:1745`). -/
def IsArithInvariant (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ ⦃x y : ℕ → Bool⦄, arithEquiv x y → arithEquiv (f x) (f y)

/-- Definitional unfolding of `IsArithInvariant`. -/
theorem isArithInvariant_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsArithInvariant f = ∀ ⦃x y : ℕ → Bool⦄, arithEquiv x y → arithEquiv (f x) (f y) := rfl

/-- A function `f : 2^ω → 2^ω` is **arithmetically measure-preserving** (Definition,
`main.tex:1744–1750`) if for every `a`, `f(x) ≥_A a` on a cone of arithmetic degrees. -/
def IsArithMeasurePreserving (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, arithLe b x → arithLe a (f x)

/-- Definitional unfolding of `IsArithMeasurePreserving`. -/
theorem isArithMeasurePreserving_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsArithMeasurePreserving f =
      ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, arithLe b x → arithLe a (f x) := rfl

/-- `f : 2^ω → 2^ω` is **arithmetically above the identity on a cone** of arithmetic degrees
(`main.tex:1753`): `∃ b, ∀ x ≥_A b, f(x) ≥_A x`. -/
def IsArithAboveIdOnCone (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, arithLe b x → arithLe x (f x)

/-- Definitional unfolding of `IsArithAboveIdOnCone`. -/
theorem isArithAboveIdOnCone_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsArithAboveIdOnCone f =
      ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, arithLe b x → arithLe x (f x) := rfl

/-- `f : 2^ω → 2^ω` is **arithmetically order-preserving** (`main.tex:1779`) if
`x ≤_A y → f(x) ≤_A f(y)`. -/
def IsArithOrderPreserving (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ ⦃x y : ℕ → Bool⦄, arithLe x y → arithLe (f x) (f y)

/-- Definitional unfolding of `IsArithOrderPreserving`. -/
theorem isArithOrderPreserving_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsArithOrderPreserving f = ∀ ⦃x y : ℕ → Bool⦄, arithLe x y → arithLe (f x) (f y) := rfl

/-- Every arithmetically order-preserving function is arithmetically invariant. -/
theorem IsArithOrderPreserving.isArithInvariant {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsArithOrderPreserving f) : IsArithInvariant f := fun _ _ hxy ↦
  ⟨hf hxy.1, hf hxy.2⟩

/-- `f : 2^ω → 2^ω` is **arithmetically constant on a cone** of arithmetic degrees
(`main.tex:1779`): `∃ c b, ∀ x ≥_A b, f(x) ≡_A c`. -/
def IsArithConstOnCone (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ c b : ℕ → Bool, ∀ x : ℕ → Bool, arithLe b x → arithEquiv (f x) c

/-- Definitional unfolding of `IsArithConstOnCone`. -/
theorem isArithConstOnCone_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsArithConstOnCone f =
      ∃ c b : ℕ → Bool, ∀ x : ℕ → Bool, arithLe b x → arithEquiv (f x) c := rfl

/-- A **Turing-increasing arithmetic modulus** `g` for `f` (`main.tex:1758–1760`): `g(x) ≥_T x`
everywhere and `y ≥_A g(x) → f(y) ≥_A x` for all `x, y`. -/
def IsArithTuringModulus (f g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  (∀ x : ℕ → Bool, turingLe x (g x)) ∧
    ∀ x y : ℕ → Bool, arithLe (g x) y → arithLe x (f y)

/-- Definitional unfolding of `IsArithTuringModulus`. -/
theorem isArithTuringModulus_def (f g : (ℕ → Bool) → (ℕ → Bool)) :
    IsArithTuringModulus f g =
      ((∀ x : ℕ → Bool, turingLe x (g x)) ∧
        ∀ x y : ℕ → Bool, arithLe (g x) y → arithLe x (f y)) := rfl

/-- The binary relation `{(x, y) | x ≤_T y ∧ ∀ z ≥_A y, x ≤_A f(z)}` uniformized to produce a
Turing-increasing arithmetic modulus (`main.tex:1757–1763`). -/
def arithModulusRel (f : (ℕ → Bool) → (ℕ → Bool)) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p : (ℕ → Bool) × (ℕ → Bool) |
    turingLe p.1 p.2 ∧ ∀ z : ℕ → Bool, arithLe p.2 z → arithLe p.1 (f z)}

/-- Definitional unfolding of `arithModulusRel`. -/
theorem arithModulusRel_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    arithModulusRel f =
      {p : (ℕ → Bool) × (ℕ → Bool) |
        turingLe p.1 p.2 ∧ ∀ z : ℕ → Bool, arithLe p.2 z → arithLe p.1 (f z)} := rfl

/-- The Turing jump `turingJump : (ℕ → Bool) → (ℕ → Bool)` is Borel measurable. -/
theorem measurable_turingJump : Measurable turingJump := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hopen : IsOpen {x : ℕ → Bool | turingJump x e = true} := by
    have hEq : {x : ℕ → Bool | turingJump x e = true} =
        ⋃ k : ℕ, ⋃ d : Code.Halt,
          {x : ℕ → Bool |
            Code.evaln (Code.partAnswers (cantorOracle x)) k (Denumerable.ofNat Code e) e =
              some d} := by
      ext x
      simp only [turingJump_def, setToCantor_eq_true_iff, Set.mem_jump, mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hdom
        obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨k, d, hk, _⟩ :=
          (Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle x))
            (fun _ _ ↦ Code.partAnswers_eq_some_iff)).mp hv
        exact ⟨k, d, hk⟩
      · rintro ⟨k, d, hk⟩
        exact Part.dom_iff_mem.mpr ⟨d.output,
          (Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle x))
            (fun _ _ ↦ Code.partAnswers_eq_some_iff)).mpr ⟨k, d, hk, rfl⟩⟩
    rw [hEq]
    exact isOpen_iUnion fun k ↦ isOpen_iUnion fun d ↦
      (isClopen_evaln_cantor k (Denumerable.ofNat Code e) e d).2
  have hfun : (fun x : ℕ → Bool ↦ turingJump x e) =
      fun x ↦ @ite _ (x ∈ {y : ℕ → Bool | turingJump y e = true})
        (Classical.propDecidable _) true false := by
    funext x; cases h : turingJump x e <;> simp [h]
  rw [hfun]
  exact Measurable.ite hopen.measurableSet measurable_const measurable_const

private theorem cantorToSet_iterate_turingJump (n : ℕ) (x : ℕ → Bool) :
    cantorToSet (turingJump^[n] x) = Set.jump^[n] (cantorToSet x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', turingJump_def,
      cantorToSet_setToCantor, ih]

private theorem measurable_iterate_turingJump (n : ℕ) : Measurable (turingJump^[n]) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    simpa only [Function.iterate_succ'] using measurable_turingJump.comp ih

/-- Arithmetic reducibility `x ≤_A y` holds iff `x ≤_T y^(n)` for some finite jump iterate `n`. -/
theorem arithLe_iff_exists_turingLe_iterate_turingJump {x y : ℕ → Bool} :
    arithLe x y ↔ ∃ n : ℕ, turingLe x (turingJump^[n] y) := by
  rw [arithLe_iff_exists_iterate_jump]
  refine exists_congr fun n ↦ ?_
  rw [turingLe_iff_oracle, cantorOracle_def, cantorOracle_def, cantorToSet_iterate_turingJump]

/-- Arithmetic reducibility `{(x, y) | x ≤_A y}` is a Borel subset of `2^ω × 2^ω`. -/
theorem measurableSet_arithLe_prod :
    MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | arithLe p.1 p.2} := by
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | arithLe p.1 p.2} =
      ⋃ n : ℕ, (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1, turingJump^[n] p.2)) ⁻¹'
        {q : (ℕ → Bool) × (ℕ → Bool) | turingLe q.1 q.2} := by
    ext ⟨x, y⟩; simp [arithLe_iff_exists_turingLe_iterate_turingJump]
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_turingLe_prod.preimage
    (measurable_fst.prodMk ((measurable_iterate_turingJump n).comp measurable_snd))

/-- If `f : 2^ω → 2^ω` is projective, then `arithModulusRel f` is projective. -/
theorem isProjectiveSet_arithModulusRel {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) :
    IsProjectiveSet (arithModulusRel f) := by
  have hArith : IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | arithLe p.1 p.2} :=
    isProjectiveSet_of_measurableSet' measurableSet_arithLe_prod
  let B : Set (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) :=
    {q | arithLe q.1.2 q.2}ᶜ ∪ {q | arithLe q.1.1 (f q.2)}
  have hB : IsProjectiveSet B := isProjectiveSet_union'
    (isProjectiveSet_compl' <| hArith.preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (isProjectiveSet_rel_fun hArith hf (continuous_fst.comp continuous_fst) continuous_snd)
  have hEq : arithModulusRel f =
      {p | turingLe p.1 p.2} ∩ {p | ∀ z : ℕ → Bool, (p, z) ∈ B} := by
    ext ⟨x, y⟩
    simp only [arithModulusRel_def, B, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_iff_not_or
  rw [hEq]
  exact isProjectiveSet_inter' isProjectiveSet_turingLe_prod' (isProjectiveSet_forall_polish' hB)

/-- Under `ProjectiveUniformization`, every projective arithmetically measure-preserving function
admits a projective Turing-increasing arithmetic modulus (`main.tex:1757–1763`). -/
theorem exists_projective_arithTuringModulus (hUnif : ProjectiveUniformization)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hmp : IsArithMeasurePreserving f) :
    ∃ g : (ℕ → Bool) → (ℕ → Bool), IsProjectiveFun g ∧ IsArithTuringModulus f g := by
  have htot : ∀ x : ℕ → Bool, ∃ y : ℕ → Bool, (x, y) ∈ arithModulusRel f := fun x ↦ by
    obtain ⟨b, hb⟩ := hmp x
    exact ⟨turingJoin x b, turingLe_turingJoin_left x b, fun z hz ↦
      hb z (arithLe_trans (turingLe_imp_arithLe (turingLe_turingJoin_right x b)) hz)⟩
  obtain ⟨g, hgProj, hgRel⟩ :=
    hUnif.exists_fun_cantor (isProjectiveSet_arithModulusRel hf) htot
  exact ⟨g, hgProj, fun x ↦ (hgRel x).1, fun x y hy ↦ (hgRel x).2 y hy⟩

/-- **Theorem 6.2** (`main.tex:1752–1766`, local-determinacy form): if `f : 2^ω → 2^ω` is
arithmetically invariant and arithmetically measure-preserving with a Turing-increasing arithmetic
modulus `g` whose right-inverse games are determined, then `f(x) ≥_A x` on a cone of arithmetic
degrees. -/
theorem part1_arithMeasurePreserving_of_modulus {f g : (ℕ → Bool) → (ℕ → Bool)}
    (hinv : IsArithInvariant f) (hmp : IsArithMeasurePreserving f) (hg : IsArithTuringModulus f g)
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} c))) :
    IsArithAboveIdOnCone f := by
  obtain ⟨T, h, hT, hh_comp, hright⟩ :=
    exists_pointedPerfectTree_computable_rightInverse hg.1 hdet
  have hh_inj : Set.InjOn h (body T) := fun x hx y hy hxy ↦ by
    rw [← hright x hx, hxy, hright y hy]
  obtain ⟨b, hb⟩ := hmp (treeToCantor T)
  refine ⟨turingJoin b (treeToCantor T), fun z hz ↦ ?_⟩
  have hbz : arithLe b z := (turingJoin_arithLe_iff.mp hz).1
  have hTz : arithLe (treeToCantor T) z := (turingJoin_arithLe_iff.mp hz).2
  let w : ℕ → Bool := turingJoin z (treeToCantor T)
  have hzw : arithEquiv z w :=
    ⟨turingLe_imp_arithLe (turingLe_turingJoin_left z (treeToCantor T)),
      turingJoin_arithLe_iff.mpr ⟨arithLe_refl z, hTz⟩⟩
  obtain ⟨y, hyT, hwy⟩ :=
    hT.exists_mem_body_turingEquiv (turingLe_turingJoin_right z (treeToCantor T))
  have hzy : arithEquiv z y := arithEquiv_trans hzw
    ⟨turingLe_imp_arithLe (turingEquiv_iff.mp hwy).1,
      turingLe_imp_arithLe (turingEquiv_iff.mp hwy).2⟩
  have hhy_fy : arithLe (h y) (f y) := hg.2 (h y) y (by rw [hright y hyT])
  have hhy_fz : arithLe (h y) (f z) := arithLe_trans hhy_fy (hinv hzy).2
  have hT_fz : arithLe (treeToCantor T) (f z) := hb z hbz
  have hy_join : arithLe y (turingJoin (h y) (treeToCantor T)) :=
    turingLe_imp_arithLe (turingLe_of_isComputableOn_injOn_body hT.1 hh_comp hh_inj hyT)
  exact arithLe_trans hzy.1 (arithLe_trans hy_join (turingJoin_arithLe_iff.mpr ⟨hhy_fz, hT_fz⟩))

/-- **Theorem 6.2** (`main.tex:1752–1766`, projective form): under `ProjectiveDeterminacy` and
`ProjectiveUniformization`, every projective arithmetically invariant, arithmetically
measure-preserving function satisfies `f(x) ≥_A x` on a cone of arithmetic degrees. -/
theorem part1_arithMeasurePreserving_projective (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hinv : IsArithInvariant f) (hmp : IsArithMeasurePreserving f) :
    IsArithAboveIdOnCone f := by
  obtain ⟨g, hg_proj, hg_mod⟩ := exists_projective_arithTuringModulus hUnif hf hmp
  exact part1_arithMeasurePreserving_of_modulus hinv hmp hg_mod
    (isDetermined_rightInverse_of_isProjectiveFun hPD hg_proj)

/-- **Theorem 6.2** (Borel specialization under `ProjectiveDeterminacy` and
`ProjectiveUniformization`). -/
theorem part1_arithMeasurePreserving_borel (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hinv : IsArithInvariant f) (hmp : IsArithMeasurePreserving f) :
    IsArithAboveIdOnCone f :=
  part1_arithMeasurePreserving_projective hPD hUnif (Measurable.isProjectiveFun hf) hinv hmp

/-- **Remark** (`main.tex:1784`): under `ProjectiveDeterminacy` and `ProjectiveUniformization`, any
projective arithmetically order-preserving function that is not arithmetically above the identity
on a cone of arithmetic degrees fails to be arithmetically measure-preserving. -/
theorem not_isArithMeasurePreserving_of_arithOP_counterexample (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hop : IsArithOrderPreserving f)
    (hnot : ¬ IsArithAboveIdOnCone f) : ¬ IsArithMeasurePreserving f :=
  fun hmp ↦ hnot (part1_arithMeasurePreserving_projective hPD hUnif hf hop.isArithInvariant hmp)

/-! ### 2. Section 6.2: Non-Invariant Functions (`main.tex:1789–1823`) -/

/-- **Theorem 6.4** (`main.tex:1807–1819`, local-determinacy form, without Turing invariance): if
`f : 2^ω → 2^ω` is measure-preserving with an increasing modulus `g` whose right-inverse games are
determined, then `f(x) ≥_T x` on a cone. -/
theorem part1_nonInvariant_measurePreserving_of_increasingModulus {f g : (ℕ → Bool) → (ℕ → Bool)}
    (hmp : IsMeasurePreserving f) (hg : IsIncreasingModulus f g)
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} c))) :
    IsAboveIdOnCone f := by
  obtain ⟨T, h, hT, hh_comp, hright⟩ :=
    exists_pointedPerfectTree_computable_rightInverse hg.2 hdet
  have hh_inj : Set.InjOn h (body T) := fun x hx y hy hxy ↦ by
    rw [← hright x hx, hxy, hright y hy]
  obtain ⟨b, hb⟩ := hmp (treeToCantor T)
  refine ⟨turingJoin b (treeToCantor T), fun x hx ↦ ?_⟩
  have hbx : turingLe b x := turingLe_trans (turingLe_turingJoin_left b (treeToCantor T)) hx
  have hTx : turingLe (treeToCantor T) x :=
    turingLe_trans (turingLe_turingJoin_right b (treeToCantor T)) hx
  obtain ⟨y, hyT, hxy⟩ := hT.exists_mem_body_turingEquiv hTx
  have hhy_fx : turingLe (h y) (f x) :=
    hg.1 (h y) x (by rw [hright y hyT]; exact (turingEquiv_iff.mp hxy).2)
  have hT_fx : turingLe (treeToCantor T) (f x) := hb x hbx
  have hy_join : turingLe y (turingJoin (h y) (treeToCantor T)) :=
    turingLe_of_isComputableOn_injOn_body hT.1 hh_comp hh_inj hyT
  exact turingLe_trans (turingEquiv_iff.mp hxy).1
    (turingLe_trans hy_join (turingJoin_turingLe_iff.mpr ⟨hhy_fx, hT_fx⟩))

/-- **Theorem 6.4** (`main.tex:1807–1819`, projective form via uniformization): under
`ProjectiveDeterminacy` and `ProjectiveUniformization`, every projective measure-preserving
function (not assumed Turing-invariant) is above the identity on a cone. -/
theorem part1_nonInvariant_measurePreserving_projective_of_unif (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hmp : IsMeasurePreserving f) : IsAboveIdOnCone f := by
  obtain ⟨g, hg_proj, hg_mod⟩ := exists_projective_increasingModulus hUnif hf hmp
  exact part1_nonInvariant_measurePreserving_of_increasingModulus hmp hg_mod
    (isDetermined_rightInverse_of_isProjectiveFun hPD hg_proj)

/-- **Theorem 6.4** (Borel specialization via `ProjectiveDeterminacy` and
`ProjectiveUniformization`, without Turing invariance). -/
theorem part1_nonInvariant_measurePreserving_borel_of_unif (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : Measurable f) (hmp : IsMeasurePreserving f) : IsAboveIdOnCone f :=
  part1_nonInvariant_measurePreserving_projective_of_unif hPD hUnif
    (Measurable.isProjectiveFun hf) hmp

private theorem exists_modulusSeq_achieving_modulusOrd {f : (ℕ → Bool) → (ℕ → Bool)}
    (hmp : IsMeasurePreserving f) (x : ℕ → Bool) :
    ∃ seq : ℕ → ℕ → Bool, IsModulusSeq f x seq ∧ modulusOrd f x = ⨆ n, omega1CK (seq n) := by
  have hne : {α : Ordinal.{0} |
      ∃ seq : ℕ → ℕ → Bool, IsModulusSeq f x seq ∧ α = ⨆ n, omega1CK (seq n)}.Nonempty :=
    let ⟨seq, hseq⟩ := exists_modulusSeq hmp x; ⟨_, seq, hseq, rfl⟩
  exact csInf_mem hne

private theorem modulusOrd_le_sup_of_isModulusSeq {f : (ℕ → Bool) → (ℕ → Bool)} {x : ℕ → Bool}
    {seq : ℕ → ℕ → Bool} (hseq : IsModulusSeq f x seq) :
    modulusOrd f x ≤ ⨆ n, omega1CK (seq n) :=
  csInf_le' ⟨seq, hseq, rfl⟩

/-- **Theorem 6.4** (`main.tex:1791, 1807`, `ProjectiveDeterminacy`-only form without
`ProjectiveUniformization` or Turing invariance): adapts the `modulusOrd` proof to non-invariant
projective measure-preserving functions by uniformizing the cone-wide witness relation
`y ≤_T x ∧ (∀ z ≥_T x, y ≤_T f(z)) ∧ modulusOrd f x = modulusOrd f y`. -/
theorem part1_nonInvariant_measurePreserving_projective (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hmp : IsMeasurePreserving f) :
    IsAboveIdOnCone f := by
  let R : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | turingLe p.2 p.1 ∧ (∀ z : ℕ → Bool, turingLe p.1 z → turingLe p.2 (f z)) ∧
      modulusOrd f p.1 = modulusOrd f p.2}
  have hR_cone : IsProjectiveSet
      {p : (ℕ → Bool) × (ℕ → Bool) | ∀ z : ℕ → Bool, turingLe p.1 z → turingLe p.2 (f z)} := by
    let B : Set (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) :=
      {q | turingLe q.1.1 q.2}ᶜ ∪ {q | turingLe q.1.2 (f q.2)}
    have hB : IsProjectiveSet B := isProjectiveSet_union'
      (isProjectiveSet_compl' <| isProjectiveSet_turingLe_prod'.preimage
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (isProjectiveSet_rel_fun isProjectiveSet_turingLe_prod' hf
        (continuous_snd.comp continuous_fst) continuous_snd)
    have hEq : {p : (ℕ → Bool) × (ℕ → Bool) |
        ∀ z : ℕ → Bool, turingLe p.1 z → turingLe p.2 (f z)} =
        {p | ∀ z : ℕ → Bool, (p, z) ∈ B} := by
      ext ⟨x, y⟩
      simp only [B, mem_ofPred_eq, mem_union, mem_compl_iff]
      exact forall_congr' fun _ ↦ imp_iff_not_or
    rw [hEq]; exact isProjectiveSet_forall_polish' hB
  have hR : IsProjectiveSet R := by
    have hEq : R = ({p | turingLe p.2 p.1} ∩
        {p | ∀ z : ℕ → Bool, turingLe p.1 z → turingLe p.2 (f z)}) ∩
        {p | modulusOrd f p.1 = modulusOrd f p.2} := by
      ext p; simp [R, and_assoc]
    rw [hEq]
    exact isProjectiveSet_inter'
      (isProjectiveSet_inter' (isProjectiveSet_turingLe_prod'.preimage continuous_swap) hR_cone)
      (isProjectiveSet_modulusOrd_eq hf hmp)
  have hdom : IsCofinal (Prod.fst '' R) := fun a ↦ by
    obtain ⟨seq, hseq, hEq⟩ := exists_modulusSeq_achieving_modulusOrd hmp a
    have ha1 : turingLe a (seq 1) := hseq.1 ▸ hseq.2.1 0
    have hcone : ∀ z : ℕ → Bool, turingLe (seq 1) z → turingLe a (f z) := fun z hz ↦
      hseq.1 ▸ hseq.2.2 0 z hz
    have hle₁ : modulusOrd f (seq 1) ≤ modulusOrd f a := by
      have hshift : IsModulusSeq f (seq 1) (fun n ↦ seq (n + 1)) :=
        ⟨rfl, fun n ↦ hseq.2.1 (n + 1), fun n z hz ↦ hseq.2.2 (n + 1) z hz⟩
      exact (modulusOrd_le_sup_of_isModulusSeq hshift).trans <|
        (Ordinal.iSup_le fun n ↦ Ordinal.le_iSup (fun k ↦ omega1CK (seq k)) (n + 1)).trans_eq
          hEq.symm
    have hle₂ : modulusOrd f a ≤ modulusOrd f (seq 1) := by
      obtain ⟨τ, hτ, hτEq⟩ := exists_modulusSeq_achieving_modulusOrd hmp (seq 1)
      let σ : ℕ → ℕ → Bool := fun n ↦ match n with | 0 => a | k + 1 => τ k
      have hσ : IsModulusSeq f a σ := by
        refine ⟨rfl, fun n ↦ ?_, fun n z hz ↦ ?_⟩
        · cases n with
          | zero => change turingLe a (τ 0); rw [hτ.1]; exact ha1
          | succ k => exact hτ.2.1 k
        · cases n with
          | zero => change turingLe a (f z); exact hcone z (hτ.1 ▸ hz)
          | succ k => exact hτ.2.2 k z hz
      refine (modulusOrd_le_sup_of_isModulusSeq hσ).trans (hτEq ▸ Ordinal.iSup_le fun n ↦ ?_)
      cases n with
      | zero =>
        exact (omega1CK_mono ha1).trans (hτ.1 ▸ Ordinal.le_iSup (fun k ↦ omega1CK (τ k)) 0)
      | succ k => exact Ordinal.le_iSup (fun j ↦ omega1CK (τ j)) k
    exact ⟨seq 1, ⟨(seq 1, a), ⟨ha1, hcone, le_antisymm hle₁ hle₂⟩, rfl⟩, ha1⟩
  obtain ⟨T, g, hT, hg_comp, hmem⟩ :=
    computable_uniformization_projective hPD hR hdom (fun _ hp ↦ hp.1)
  obtain ⟨S, hST, hS, hcase⟩ := exists_pointedPerfectTree_const_or_injOn hT hg_comp
  rcases hcase with hconst | hinj
  · exfalso
    obtain ⟨x₀, hx₀⟩ := hS.1.nonempty_body
    refine not_isConstOnConeOrd_modulusOrd hmp ⟨modulusOrd f (g x₀), treeToCantor S, fun x hx ↦ ?_⟩
    obtain ⟨y, hyS, hxy⟩ := hS.exists_mem_body_turingEquiv hx
    have hαx : modulusOrd f x = modulusOrd f y := isOrdinalInvariant_modulusOrd hmp hxy
    have hαy : modulusOrd f y = modulusOrd f (g y) := (hmem y (body_mono hST hyS)).2.2
    rw [hαx, hαy, hconst y hyS x₀ hx₀]
  · obtain ⟨c, hc⟩ := hg_comp
    have hg_comp_S : IsComputableOn (body S) g := ⟨c, fun y hy ↦ hc y (body_mono hST hy)⟩
    obtain ⟨b, hb⟩ := hmp (treeToCantor S)
    refine ⟨turingJoin b (treeToCantor S), fun x hx ↦ ?_⟩
    have hbx : turingLe b x := turingLe_trans (turingLe_turingJoin_left b (treeToCantor S)) hx
    have hSx : turingLe (treeToCantor S) x :=
      turingLe_trans (turingLe_turingJoin_right b (treeToCantor S)) hx
    obtain ⟨y, hyS, hxy⟩ := hS.exists_mem_body_turingEquiv hSx
    have hgy_fx : turingLe (g y) (f x) :=
      (hmem y (body_mono hST hyS)).2.1 x (turingEquiv_iff.mp hxy).2
    have hS_fx : turingLe (treeToCantor S) (f x) := hb x hbx
    have hy_join : turingLe y (turingJoin (g y) (treeToCantor S)) :=
      turingLe_of_isComputableOn_injOn_body hS.1 hg_comp_S hinj hyS
    exact turingLe_trans (turingEquiv_iff.mp hxy).1
      (turingLe_trans hy_join (turingJoin_turingLe_iff.mpr ⟨hgy_fx, hS_fx⟩))

/-- **Theorem 6.4** (Borel specialization under `ProjectiveDeterminacy` alone, without Turing
invariance). -/
theorem part1_nonInvariant_measurePreserving_borel (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f) (hmp : IsMeasurePreserving f) :
    IsAboveIdOnCone f :=
  part1_nonInvariant_measurePreserving_projective hPD (Measurable.isProjectiveFun hf) hmp

/-! ### 3. Section 6.3: Ideal-Valued Functions (`main.tex:1824–1880`) -/

/-- An ideal-valued function `I : 2^ω → Spec(D_T)` is **measure-preserving** (Definition,
`main.tex:1841–1846`) if for every `a ∈ 2^ω`, `deg_T(a) ∈ I(x)` on a cone. -/
def IsMeasurePreservingIdeal (I : (ℕ → Bool) → SpecDT) : Prop :=
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → degT a ∈ (I x).1

/-- Definitional unfolding of `IsMeasurePreservingIdeal`. -/
theorem isMeasurePreservingIdeal_def (I : (ℕ → Bool) → SpecDT) :
    IsMeasurePreservingIdeal I =
      ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → degT a ∈ (I x).1 := rfl

/-- A **modulus** `g : 2^ω → 2^ω` for an ideal-valued function `I : 2^ω → Spec(D_T)`
(`main.tex:1855–1858`): `x ≥_T g(a) → deg_T(a) ∈ I(x)` for all `a, x`. -/
def IsModulusIdeal (I : (ℕ → Bool) → SpecDT) (g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ a x : ℕ → Bool, turingLe (g a) x → degT a ∈ (I x).1

/-- Definitional unfolding of `IsModulusIdeal`. -/
theorem isModulusIdeal_def (I : (ℕ → Bool) → SpecDT) (g : (ℕ → Bool) → (ℕ → Bool)) :
    IsModulusIdeal I g = ∀ a x : ℕ → Bool, turingLe (g a) x → degT a ∈ (I x).1 := rfl

/-- An **increasing modulus** `g` for an ideal-valued function `I` (`main.tex:1859`): a modulus `g`
satisfying `g(x) ≥_T x` everywhere. -/
def IsIncreasingModulusIdeal (I : (ℕ → Bool) → SpecDT) (g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  IsModulusIdeal I g ∧ ∀ x : ℕ → Bool, turingLe x (g x)

/-- Definitional unfolding of `IsIncreasingModulusIdeal`. -/
theorem isIncreasingModulusIdeal_def (I : (ℕ → Bool) → SpecDT) (g : (ℕ → Bool) → (ℕ → Bool)) :
    IsIncreasingModulusIdeal I g = (IsModulusIdeal I g ∧ ∀ x : ℕ → Bool, turingLe x (g x)) := rfl

/-- The binary increasing-modulus relation `{(a, b) | a ≤_T b ∧ ∀ z ≥_T b, deg_T(a) ∈ I(z)}` for
an ideal-valued function `I : 2^ω → Spec(D_T)`. -/
def idealModulusRel (I : (ℕ → Bool) → SpecDT) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p : (ℕ → Bool) × (ℕ → Bool) |
    turingLe p.1 p.2 ∧ ∀ z : ℕ → Bool, turingLe p.2 z → degT p.1 ∈ (I z).1}

/-- Definitional unfolding of `idealModulusRel`. -/
theorem idealModulusRel_def (I : (ℕ → Bool) → SpecDT) :
    idealModulusRel I =
      {p : (ℕ → Bool) × (ℕ → Bool) |
        turingLe p.1 p.2 ∧ ∀ z : ℕ → Bool, turingLe p.2 z → degT p.1 ∈ (I z).1} := rfl

/-- An ideal-valued function `I : 2^ω → Spec(D_T)` is **projective** if its membership relation
`{(x, y) | deg_T(y) ∈ I(x)}` is a projective subset of `2^ω × 2^ω`. -/
def IsProjectiveIdealFun (I : (ℕ → Bool) → SpecDT) : Prop :=
  IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 ∈ (I p.1).1}

/-- Definitional unfolding of `IsProjectiveIdealFun`. -/
theorem isProjectiveIdealFun_def (I : (ℕ → Bool) → SpecDT) :
    IsProjectiveIdealFun I =
      IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 ∈ (I p.1).1} := rfl

/-- An ideal-valued function `I : 2^ω → Spec(D_T)` is **order-preserving** (`main.tex:1868–1871`)
if `x ≤_T y → I(x) ⊆ I(y)`. -/
def IsOrderPreservingIdeal (I : (ℕ → Bool) → SpecDT) : Prop :=
  ∀ ⦃x y : ℕ → Bool⦄, turingLe x y → (I x).1 ⊆ (I y).1

/-- Definitional unfolding of `IsOrderPreservingIdeal`. -/
theorem isOrderPreservingIdeal_def (I : (ℕ → Bool) → SpecDT) :
    IsOrderPreservingIdeal I = ∀ ⦃x y : ℕ → Bool⦄, turingLe x y → (I x).1 ⊆ (I y).1 := rfl

/-- An ideal-valued function `I : 2^ω → Spec(D_T)` is **constant on a cone** (`main.tex:1872`) if
`∃ J b, ∀ x ≥_T b, I(x) = J`. -/
def IsConstOnConeIdeal (I : (ℕ → Bool) → SpecDT) : Prop :=
  ∃ J : SpecDT, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → I x = J

/-- Definitional unfolding of `IsConstOnConeIdeal`. -/
theorem isConstOnConeIdeal_def (I : (ℕ → Bool) → SpecDT) :
    IsConstOnConeIdeal I =
      ∃ J : SpecDT, ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → I x = J := rfl

/-- If `I : 2^ω → Spec(D_T)` is projective, then `idealModulusRel I` is projective. -/
theorem isProjectiveSet_idealModulusRel {I : (ℕ → Bool) → SpecDT} (hI : IsProjectiveIdealFun I) :
    IsProjectiveSet (idealModulusRel I) := by
  rw [isProjectiveIdealFun_def] at hI
  let B : Set (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) :=
    {q | turingLe q.1.2 q.2}ᶜ ∪ {q | degT q.1.1 ∈ (I q.2).1}
  have hB : IsProjectiveSet B := isProjectiveSet_union'
    (isProjectiveSet_compl' <| isProjectiveSet_turingLe_prod'.preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (hI.preimage (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))
  have hEq : idealModulusRel I =
      {p | turingLe p.1 p.2} ∩ {p | ∀ z : ℕ → Bool, (p, z) ∈ B} := by
    ext ⟨x, y⟩
    simp only [idealModulusRel_def, B, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_iff_not_or
  rw [hEq]
  exact isProjectiveSet_inter' isProjectiveSet_turingLe_prod' (isProjectiveSet_forall_polish' hB)

/-- Under `ProjectiveUniformization`, every projective measure-preserving ideal-valued function
admits a projective increasing modulus (`main.tex:1859`). -/
theorem exists_projective_increasingModulusIdeal (hUnif : ProjectiveUniformization)
    {I : (ℕ → Bool) → SpecDT} (hI : IsProjectiveIdealFun I) (hmp : IsMeasurePreservingIdeal I) :
    ∃ g : (ℕ → Bool) → (ℕ → Bool), IsProjectiveFun g ∧ IsIncreasingModulusIdeal I g := by
  have htot : ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (a, b) ∈ idealModulusRel I := fun a ↦ by
    obtain ⟨b, hb⟩ := hmp a
    exact ⟨turingJoin a b, turingLe_turingJoin_left a b, fun z hz ↦
      hb z (turingLe_trans (turingLe_turingJoin_right a b) hz)⟩
  obtain ⟨g, hgProj, hgRel⟩ :=
    hUnif.exists_fun_cantor (isProjectiveSet_idealModulusRel hI) htot
  exact ⟨g, hgProj, fun a x hx ↦ (hgRel a).2 x hx, fun a ↦ (hgRel a).1⟩

/-- **Theorem 6.6** (`main.tex:1850–1866`, local-determinacy form): if `I : 2^ω → Spec(D_T)` is
measure-preserving with an increasing modulus `g` whose right-inverse games are determined, then
`deg_T(x) ∈ I(x)` on a cone. -/
theorem mem_self_onCone_of_increasingModulusIdeal {I : (ℕ → Bool) → SpecDT}
    {g : (ℕ → Bool) → (ℕ → Bool)} (hmp : IsMeasurePreservingIdeal I)
    (hg : IsIncreasingModulusIdeal I g)
    (hdet : ∀ c : Code, IsDetermined (martinPointedPayoff
      (computableUniformizationSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = g p.2} c))) :
    ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → degT x ∈ (I x).1 := by
  obtain ⟨T, h, hT, hh_comp, hright⟩ :=
    exists_pointedPerfectTree_computable_rightInverse hg.2 hdet
  have hh_inj : Set.InjOn h (body T) := fun x hx y hy hxy ↦ by
    rw [← hright x hx, hxy, hright y hy]
  obtain ⟨bT, hbT⟩ := hmp (treeToCantor T)
  refine ⟨turingJoin (treeToCantor T) bT, fun x hx ↦ ?_⟩
  have hTx : turingLe (treeToCantor T) x :=
    turingLe_trans (turingLe_turingJoin_left (treeToCantor T) bT) hx
  have hbTx : turingLe bT x :=
    turingLe_trans (turingLe_turingJoin_right (treeToCantor T) bT) hx
  obtain ⟨y, hyT, hxy⟩ := hT.exists_mem_body_turingEquiv hTx
  have hhy_mem : degT (h y) ∈ (I x).1 :=
    hg.1 (h y) x (by rw [hright y hyT]; exact (turingEquiv_iff.mp hxy).2)
  have hT_mem : degT (treeToCantor T) ∈ (I x).1 := hbT x hbTx
  have hjoin_mem : degT (turingJoin (h y) (treeToCantor T)) ∈ (I x).1 := by
    rw [degT_turingJoin]; exact (I x).2.supDeg_mem hhy_mem hT_mem
  have hx_le : degT x ≤ degT (turingJoin (h y) (treeToCantor T)) :=
    turingLe_trans (turingEquiv_iff.mp hxy).1
      (turingLe_of_isComputableOn_injOn_body hT.1 hh_comp hh_inj hyT)
  exact (I x).2.downward hjoin_mem hx_le

/-- **Theorem 6.6** (`main.tex:1850–1866`, projective form): under `ProjectiveDeterminacy` and
`ProjectiveUniformization`, every projective measure-preserving ideal-valued function
`I : 2^ω → Spec(D_T)` satisfies `deg_T(x) ∈ I(x)` on a cone. -/
theorem mem_self_onCone_of_isMeasurePreservingIdeal_projective (hPD : ProjectiveDeterminacy)
    (hUnif : ProjectiveUniformization) {I : (ℕ → Bool) → SpecDT}
    (hI : IsProjectiveIdealFun I) (hmp : IsMeasurePreservingIdeal I) :
    ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → degT x ∈ (I x).1 := by
  obtain ⟨g, hg_proj, hg_mod⟩ := exists_projective_increasingModulusIdeal hUnif hI hmp
  exact mem_self_onCone_of_increasingModulusIdeal hmp hg_mod
    (isDetermined_rightInverse_of_isProjectiveFun hPD hg_proj)

/-- The arithmetic lower-cone Turing ideal `I(x) = {deg_T(y) | y ≤_A f(x)}` associated to a
function `f : 2^ω → 2^ω` (`main.tex:1874–1878`). -/
def arithIdealOf (f : (ℕ → Bool) → (ℕ → Bool)) (x : ℕ → Bool) : SpecDT :=
  ⟨{d : TotalTuringDegree | ∃ y : ℕ → Bool, degT y = d ∧ arithLe y (f x)},
    ⟨fun d _ ⟨y, hye, hyfx⟩ hde ↦ by
      obtain ⟨z, rfl⟩ := degT_surjective d
      have hzy : turingLe z y := by rw [turingLe_def]; exact hye ▸ hde
      exact ⟨z, rfl, arithLe_trans (turingLe_imp_arithLe hzy) hyfx⟩,
     fun _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
      ⟨turingJoin y₁ y₂, by rw [degT_turingJoin, hy₁, hy₂],
        turingJoin_arithLe_iff.mpr ⟨h₁, h₂⟩⟩⟩⟩

/-- Definitional unfolding of `arithIdealOf`. -/
theorem arithIdealOf_def (f : (ℕ → Bool) → (ℕ → Bool)) (x : ℕ → Bool) :
    (arithIdealOf f x).1 =
      {d : TotalTuringDegree | ∃ y : ℕ → Bool, degT y = d ∧ arithLe y (f x)} := rfl

/-- Membership in `arithIdealOf f x` is equivalent to arithmetic reducibility to `f x`. -/
theorem mem_arithIdealOf_iff {f : (ℕ → Bool) → (ℕ → Bool)} {x y : ℕ → Bool} :
    degT y ∈ (arithIdealOf f x).1 ↔ arithLe y (f x) := by
  constructor
  · rintro ⟨z, hzy, hzfx⟩
    exact arithLe_trans (turingLe_imp_arithLe (turingEquiv_iff.mp hzy.symm).1) hzfx
  · intro hyfx
    exact ⟨y, rfl, hyfx⟩

/-- **Remark** (`main.tex:1874–1878`): if `f : 2^ω → 2^ω` is arithmetically order-preserving and
neither arithmetically constant on a cone nor arithmetically above the identity on a cone, then
`arithIdealOf f` is an order-preserving ideal-valued function that is neither constant on a cone
nor satisfies `deg_T(x) ∈ I(x)` on a cone. -/
theorem counterexample_orderPreservingIdeal_of_arithOP {f : (ℕ → Bool) → (ℕ → Bool)}
    (hop : IsArithOrderPreserving f) (hnc : ¬ IsArithConstOnCone f)
    (hnab : ¬ IsArithAboveIdOnCone f) :
    IsOrderPreservingIdeal (arithIdealOf f) ∧
    ¬ IsConstOnConeIdeal (arithIdealOf f) ∧
    ¬ ∃ b : ℕ → Bool, ∀ x : ℕ → Bool, turingLe b x → degT x ∈ (arithIdealOf f x).1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy d ⟨z, hzd, hzfx⟩
    exact ⟨z, hzd, arithLe_trans hzfx (hop (turingLe_imp_arithLe hxy))⟩
  · rintro ⟨J, b, hb⟩
    refine hnc ⟨f b, b, fun x hbx ↦ ?_⟩
    let w : ℕ → Bool := turingJoin b x
    have hxw : arithEquiv x w :=
      ⟨turingLe_imp_arithLe (turingLe_turingJoin_right b x),
        turingJoin_arithLe_iff.mpr ⟨hbx, arithLe_refl x⟩⟩
    have hIw : arithIdealOf f w = arithIdealOf f b :=
      (hb w (turingLe_turingJoin_left b x)).trans (hb b (turingLe_refl b)).symm
    have hfw_fb : arithEquiv (f w) (f b) := by
      refine ⟨?_, ?_⟩
      · have hmem : degT (f w) ∈ (arithIdealOf f w).1 :=
          mem_arithIdealOf_iff.mpr (arithLe_refl (f w))
        rw [hIw] at hmem
        exact mem_arithIdealOf_iff.mp hmem
      · have hmem : degT (f b) ∈ (arithIdealOf f b).1 :=
          mem_arithIdealOf_iff.mpr (arithLe_refl (f b))
        rw [← hIw] at hmem
        exact mem_arithIdealOf_iff.mp hmem
    exact arithEquiv_trans (hop.isArithInvariant hxw) hfw_fb
  · rintro ⟨b, hb⟩
    refine hnab ⟨b, fun x hbx ↦ ?_⟩
    let w : ℕ → Bool := turingJoin b x
    have hxw : arithEquiv x w :=
      ⟨turingLe_imp_arithLe (turingLe_turingJoin_right b x),
        turingJoin_arithLe_iff.mpr ⟨hbx, arithLe_refl x⟩⟩
    have hw_fw : arithLe w (f w) :=
      mem_arithIdealOf_iff.mp (hb w (turingLe_turingJoin_left b x))
    exact arithLe_trans hxw.1 (arithLe_trans hw_fw (hop.isArithInvariant hxw).2)

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- `turingJump` is projective (since it is Borel measurable). -/
theorem isProjectiveFun_turingJump : IsProjectiveFun turingJump :=
  Measurable.isProjectiveFun measurable_turingJump

/-- `turingJump` is Turing-invariant. -/
theorem isTuringInvariant_turingJump : IsTuringInvariant turingJump :=
  fun _ _ h ↦ turingJump_turingEquiv h

/-- `turingJump` is order-preserving on the Turing degrees. -/
theorem isOrderPreserving_turingJump : IsOrderPreserving turingJump := fun x y hxy ↦ by
  rw [turingLe_iff_oracle, cantorOracle_def, cantorOracle_def, turingJump_def, turingJump_def,
    cantorToSet_setToCantor, cantorToSet_setToCantor]
  exact Set.turingReducible_jump_jump (turingLe_iff_oracle.mp hxy)

/-- `turingJump` is above the identity on a cone (in fact everywhere). -/
theorem isAboveIdOnCone_turingJump : IsAboveIdOnCone turingJump :=
  ⟨zeroReal, fun x _ ↦ turingLe_turingJump x⟩

/-- `turingJump` is measure-preserving. -/
theorem isMeasurePreserving_turingJump : IsMeasurePreserving turingJump :=
  isAboveIdOnCone_turingJump.isMeasurePreserving

/-- `turingJump` is not constant on any Turing cone. -/
theorem not_isConstOnCone_turingJump : ¬ IsConstOnCone turingJump :=
  isMeasurePreserving_turingJump.not_isConstOnCone

/-- Every real is arithmetically equivalent to its own Turing jump. -/
theorem turingJump_arithEquiv_self (x : ℕ → Bool) : arithEquiv (turingJump x) x :=
  ⟨arithLe_iff_exists_turingLe_iterate_turingJump.mpr ⟨1, turingLe_refl (turingJump x)⟩,
    turingLe_imp_arithLe (turingLe_turingJump x)⟩

/-- `turingJump` is arithmetically invariant. -/
theorem isArithInvariant_turingJump : IsArithInvariant turingJump := fun x y hxy ↦
  arithEquiv_trans (turingJump_arithEquiv_self x)
    (arithEquiv_trans hxy (arithEquiv_symm (turingJump_arithEquiv_self y)))

/-- `turingJump` is arithmetically measure-preserving. -/
theorem isArithMeasurePreserving_turingJump : IsArithMeasurePreserving turingJump := fun a ↦
  ⟨a, fun x hax ↦ arithLe_trans hax (turingLe_imp_arithLe (turingLe_turingJump x))⟩

/-- Joint non-vacuity witness for Theorem 3.8 (`martinLe_of_turingEquiv_imp_projective` and
`martinLe_of_turingEquiv_imp_borel`): the non-degenerate pair `(x ↦ x', x ↦ x'')` satisfies all
hypotheses jointly. -/
theorem turingJump_pair_satisfies_thm3_8_hypotheses :
    Measurable turingJump ∧
    Measurable (fun x ↦ turingJump (turingJump x)) ∧
    IsProjectiveFun turingJump ∧
    IsProjectiveFun (fun x ↦ turingJump (turingJump x)) ∧
    IsTuringInvariant turingJump ∧
    IsTuringInvariant (fun x ↦ turingJump (turingJump x)) ∧
    IsAboveIdOnCone turingJump ∧
    IsAboveIdOnCone (fun x ↦ turingJump (turingJump x)) ∧
    (∀ x y : ℕ → Bool,
      turingEquiv (turingJump x) (turingJump y) →
        turingEquiv (turingJump (turingJump x)) (turingJump (turingJump y))) := by
  have hmeas2 : Measurable (fun x ↦ turingJump (turingJump x)) :=
    measurable_turingJump.comp measurable_turingJump
  exact ⟨measurable_turingJump, hmeas2, isProjectiveFun_turingJump,
    Measurable.isProjectiveFun hmeas2, isTuringInvariant_turingJump,
    fun _ _ h ↦ turingJump_turingEquiv (turingJump_turingEquiv h),
    isAboveIdOnCone_turingJump,
    ⟨zeroReal, fun x _ ↦ turingLe_trans (turingLe_turingJump x) (turingLe_turingJump _)⟩,
    fun _ _ h ↦ turingJump_turingEquiv h⟩

/-- Concrete non-Turing-invariant Borel measure-preserving function switching between `x'` and
`x''` according to the bit `x 0`, witnessing non-vacuity of Theorem 6.4 outside Turing-invariant
functions. -/
noncomputable def nonInvJump (x : ℕ → Bool) : ℕ → Bool :=
  if x 0 then turingJump (turingJump x) else turingJump x

/-- Definitional unfolding of `nonInvJump`. -/
theorem nonInvJump_def (x : ℕ → Bool) :
    nonInvJump x = if x 0 then turingJump (turingJump x) else turingJump x := rfl

/-- Joint non-vacuity witness for Theorem 6.4: `nonInvJump` is Borel (hence projective),
measure-preserving, and strictly non-Turing-invariant. -/
theorem nonInvJump_satisfies_nonInvariant_hypotheses :
    Measurable nonInvJump ∧
    IsProjectiveFun nonInvJump ∧
    IsMeasurePreserving nonInvJump ∧
    ¬ IsTuringInvariant nonInvJump := by
  have hmeas : Measurable nonInvJump := by
    have hpred : MeasurableSet {x : ℕ → Bool | x 0 = true} := by
      change MeasurableSet ((fun x : ℕ → Bool ↦ x 0) ⁻¹' ({true} : Set Bool))
      exact ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)).measurableSet
    have hfun : nonInvJump = fun x ↦
        if x ∈ {y : ℕ → Bool | y 0 = true} then turingJump (turingJump x) else turingJump x := by
      funext x; simp [nonInvJump_def]
    rw [hfun]
    exact Measurable.ite hpred (measurable_turingJump.comp measurable_turingJump)
      measurable_turingJump
  have hab : IsAboveIdOnCone nonInvJump := ⟨zeroReal, fun x _ ↦ by
    unfold nonInvJump
    cases x 0
    · simpa using turingLe_turingJump x
    · simpa using turingLe_trans (turingLe_turingJump x) (turingLe_turingJump _)⟩
  have hnot_inv : ¬ IsTuringInvariant nonInvJump := fun hinv ↦ by
    let y : ℕ → Bool := fun n ↦ decide (n = 0)
    have hfin : (symmDiff (cantorToSet zeroReal) (cantorToSet y)).Finite := by
      refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
      rcases hn with ⟨h1, _⟩ | ⟨h2, _⟩
      · simp [mem_cantorToSet_iff, zeroReal_def] at h1
      · simpa [mem_cantorToSet_iff, y] using h2
    have hxy : turingEquiv zeroReal y :=
      Subtype.ext (TuringDegree.ofSet_eq_ofSet_of_symmDiff_finite hfin)
    have hEq : turingEquiv (turingJump zeroReal) (turingJump (turingJump y)) := by
      simpa [nonInvJump_def, zeroReal_def, y] using hinv hxy
    have hEq2 : degT (turingJump y) = degT (turingJump (turingJump y)) :=
      (turingJump_turingEquiv hxy).symm.trans hEq
    exact (degT_lt_degT_turingJump (turingJump y)).ne hEq2
  exact ⟨hmeas, Measurable.isProjectiveFun hmeas, hab.isMeasurePreserving, hnot_inv⟩

/-- The principal jump ideal map `x ↦ {d ≤ deg_T(x')}` into `Spec(D_T)`, witnessing joint
non-vacuity of Theorem 6.6 and ideal-valued order preservation. -/
noncomputable def principalJumpIdeal (x : ℕ → Bool) : SpecDT :=
  ⟨{d : TotalTuringDegree | d ≤ degT (turingJump x)},
    isTuringIdealDeg_principal (degT (turingJump x))⟩

/-- Definitional unfolding of `principalJumpIdeal`. -/
theorem principalJumpIdeal_def (x : ℕ → Bool) :
    (principalJumpIdeal x).1 = {d : TotalTuringDegree | d ≤ degT (turingJump x)} := rfl

/-- `principalJumpIdeal` is a projective ideal-valued function (in fact Borel). -/
theorem isProjectiveIdealFun_principalJumpIdeal : IsProjectiveIdealFun principalJumpIdeal := by
  rw [isProjectiveIdealFun_def]
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 ∈ (principalJumpIdeal p.1).1} =
      (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.2, turingJump p.1)) ⁻¹'
        {q : (ℕ → Bool) × (ℕ → Bool) | turingLe q.1 q.2} := by
    ext ⟨x, y⟩; rfl
  rw [hEq]
  exact isProjectiveSet_of_measurableSet' <| measurableSet_turingLe_prod.preimage
    (measurable_snd.prodMk (measurable_turingJump.comp measurable_fst))

/-- `principalJumpIdeal` is measure-preserving. -/
theorem isMeasurePreservingIdeal_principalJumpIdeal :
    IsMeasurePreservingIdeal principalJumpIdeal := fun a ↦
  ⟨a, fun x hax ↦ turingLe_trans hax (turingLe_turingJump x)⟩

/-- `principalJumpIdeal` is order-preserving. -/
theorem isOrderPreservingIdeal_principalJumpIdeal :
    IsOrderPreservingIdeal principalJumpIdeal := fun _ _ hxy _ hd ↦
  le_trans hd (isOrderPreserving_turingJump hxy)

/-- `principalJumpIdeal` is not constant on any Turing cone. -/
theorem not_isConstOnConeIdeal_principalJumpIdeal :
    ¬ IsConstOnConeIdeal principalJumpIdeal := by
  rintro ⟨J, b, hb⟩
  have hEq : principalJumpIdeal (turingJump b) = principalJumpIdeal b :=
    (hb (turingJump b) (turingLe_turingJump b)).trans (hb b (turingLe_refl b)).symm
  have hmem : degT (turingJump (turingJump b)) ∈ (principalJumpIdeal (turingJump b)).1 := by
    rw [principalJumpIdeal_def]
    exact le_refl (degT (turingJump (turingJump b)))
  rw [hEq] at hmem
  exact (degT_lt_degT_turingJump (turingJump b)).not_ge hmem

end Papers.arxiv_2305_19646
