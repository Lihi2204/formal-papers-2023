module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Tekgül Kalaycı, "A note on
   the hull and linear complementary pair of cyclic codes", arXiv:2304.12229 (v1),
   https://arxiv.org/abs/2304.12229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CyclotomicCoset
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.InformationTheory.Coding.CyclicHull

import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Section 2: Preliminaries on Cyclic Codes, Coset Factorization, and Trace Representations

Formalizes Section 2 of Zohreh Aliabadi and Tekgül Kalaycı,
*"A note on the hull and linear complementary pair of cyclic codes"* (`arXiv:2304.12229v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing the canonical
cyclic-code, cyclotomic-coset, and zero-trace carriers in `PaperLib`.

## Main declarations

* `Papers.arxiv_2304_12229.cosetLeaderRoots`: the set $T = \{\alpha^l \mid l \in L\}$ of
  primitive root powers indexed by a transversal $L$.
* `Papers.arxiv_2304_12229.eq_factor`, `Papers.arxiv_2304_12229.eq_factor_transversal`:
  irreducible factorization `\eqref{factor}` of $X^n - 1$ over $\mathbb{F}_q$.
* `Papers.arxiv_2304_12229.lemma_self`: Lemma `\ref{SELF}` characterizing normalized
  self-reciprocity of $m_{\alpha^i}(X)$ via $B_i = B_{-i}$.
* `Papers.arxiv_2304_12229.eq_rewritten_repaired`: repaired factorization `\eqref{rewritten}`
  grouping non-self-reciprocal cosets in opposite pairs via `ZMod.oppositeLeader`.
* `Papers.arxiv_2304_12229.primitiveRootUnitsEquiv`,
  `Papers.arxiv_2304_12229.prop_tracerepr`,
  `Papers.arxiv_2304_12229.prop_tracerepr_units`: Wolfmann's trace representation
  (Proposition `\ref{tracerepr}`).
* `Papers.arxiv_2304_12229.thm_zerotrace_repaired`,
  `Papers.arxiv_2304_12229.thm_zerotrace_of_ne_zero`: Güneri's zero-trace criterion
  (Theorem `\ref{ZEROTRACE}`).
* `Papers.arxiv_2304_12229.exists_splittingField_isPrimitiveRoot`,
  `Papers.arxiv_2304_12229.exists_extension_isPrimitiveRoot`: existence of finite field
  extensions carrying primitive $n$-th roots of unity.

## Source correspondence

* `main.tex`:
  * Eq. `\eqref{factor}` (L110–112): `eq_factor`, `eq_factor_transversal`.
  * Lemma `\ref{SELF}` (L113–121): `lemma_self`.
  * Eq. `\eqref{rewritten}` (L122–125): `eq_rewritten_repaired` (see `README.md`
    `## Formalization Notes`).
  * Proposition `\ref{tracerepr}` (L139–143): `prop_tracerepr`, `prop_tracerepr_units`.
  * Theorem `\ref{ZEROTRACE}` (L145–150): `thm_zerotrace_repaired`, `thm_zerotrace_of_ne_zero`
    (see `README.md` `## Formalization Notes`).

## Formalization notes

* Eq. `\eqref{rewritten}` (`main.tex:122-125`) sums the $m \cdot m^*$ product over all of
  $T_2 = T \setminus T_1$ rather than one representative per opposite pair; counterexample and
  repair in `Errata.lean` and `eq_rewritten_repaired`.
* Theorem `\ref{ZEROTRACE}` (`main.tex:145-150`) omits $\lambda_j \neq 0$ for the
  $|B_j| < m$ conclusion; counterexample in `Errata.lean` and sharp forms in
  `thm_zerotrace_repaired`, `thm_zerotrace_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2304_12229

open Finset Polynomial TauCeti InformationTheory PaperLib PaperLib.InformationTheory

section FactorizationAndSelfReciprocal

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Given a transversal `L : Finset (ZMod n)` and `α : E`, `cosetLeaderRoots α L` is the set
`T = {α ^ l.val | l ∈ L}` of root-of-unity coset representatives. -/
noncomputable def cosetLeaderRoots {n : ℕ} (α : E) (L : Finset (ZMod n)) : Finset E :=
  let _ := Classical.decEq E
  L.image fun l : ZMod n ↦ α ^ l.val

/-- Defining equation for `cosetLeaderRoots`. -/
theorem cosetLeaderRoots_def {n : ℕ} (α : E) (L : Finset (ZMod n)) :
    cosetLeaderRoots α L =
      let _ := Classical.decEq E
      L.image fun l : ZMod n ↦ α ^ l.val := by rfl

/-- Membership in `cosetLeaderRoots`. -/
@[simp]
theorem mem_cosetLeaderRoots_iff {n : ℕ} {α : E} {L : Finset (ZMod n)} {z : E} :
    z ∈ cosetLeaderRoots α L ↔ ∃ l ∈ L, α ^ l.val = z := by
  classical
  simp [cosetLeaderRoots_def]

/-- **Equation `\eqref{factor}` (transversal form)**: over `F`, `X ^ n - 1` factors into
pairwise distinct monic irreducible minimal polynomials over any complete transversal `L`. -/
theorem eq_factor_transversal {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L) :
    (X ^ n - 1 : F[X]) = ∏ l ∈ L, minpoly F (α ^ l.val) :=
  FiniteField.X_pow_sub_one_eq_prod_minpoly hα hL

/-- **Equation `\eqref{factor}` (canonical leaders $B(n, q)$)**: factorization of `X ^ n - 1`
over the canonical minimal $q$-cyclotomic coset leaders `ZMod.cyclotomicCosetLeaders n q`. -/
theorem eq_factor {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (hcop : (Fintype.card F).Coprime n) :
    (X ^ n - 1 : F[X]) =
      ∏ l ∈ ZMod.cyclotomicCosetLeaders n (Fintype.card F), minpoly F (α ^ l.val) :=
  FiniteField.X_pow_sub_one_eq_prod_minpoly hα
    (ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders n (Fintype.card F) hcop)

/-- **Lemma `\ref{SELF}`**: `minpoly F (α ^ i.val)` is normalized self-reciprocal if and only
if `B_i = B_{-i}` modulo `n`. -/
theorem lemma_self {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (i : ZMod n) :
    (minpoly F (α ^ i.val)).IsNormSelfReciprocal ↔
      ZMod.cyclotomicCoset n (Fintype.card F) i =
        ZMod.cyclotomicCoset n (Fintype.card F) (-i) :=
  FiniteField.isNormSelfReciprocal_minpoly_pow_iff hα i

/-- **Repaired Equation `\eqref{rewritten}`**: splitting any transversal `L` into self-opposite
leaders `L₁ = {l ∈ L | B_l = B_{-l}}` and one representative `l` per opposite pair from
`L₂⁺ = {l ∈ L | l.val < (oppositeLeader l).val}` yields
`X ^ n - 1 = (∏ l ∈ L₁, minpoly F (α ^ l.val)) * ∏ l ∈ L₂⁺, m_l * m_l.reciprocal`. -/
theorem eq_rewritten_repaired {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (hcop : (Fintype.card F).Coprime n) {L : Finset (ZMod n)}
    (hL : ZMod.IsCyclotomicTransversal n (Fintype.card F) L) :
    let _ := Classical.decPred fun l : ZMod n ↦
      ZMod.cyclotomicCoset n (Fintype.card F) l = ZMod.cyclotomicCoset n (Fintype.card F) (-l)
    let _ := Classical.decPred fun l : ZMod n ↦
      l.val < (ZMod.oppositeLeader n (Fintype.card F) L l).val
    let L₁ := L.filter fun l ↦
      ZMod.cyclotomicCoset n (Fintype.card F) l = ZMod.cyclotomicCoset n (Fintype.card F) (-l)
    let L₂Pos := L.filter fun l ↦
      l.val < (ZMod.oppositeLeader n (Fintype.card F) L l).val
    (X ^ n - 1 : F[X]) =
      (∏ l ∈ L₁, minpoly F (α ^ l.val)) *
        ∏ l ∈ L₂Pos, minpoly F (α ^ l.val) * (minpoly F (α ^ l.val)).reciprocal := by
  intro d1 d2 L₁ L₂Pos
  classical
  let L₂Neg := L.filter fun l ↦ (ZMod.oppositeLeader n (Fintype.card F) L l).val < l.val
  have h12 : Disjoint L₁ L₂Pos := Finset.disjoint_filter.mpr fun l hlL hself hlt ↦ by
    have hopp : ZMod.oppositeLeader n (Fintype.card F) L l = l :=
      (ZMod.oppositeLeader_eq_self_iff hcop hL hlL).mpr hself
    rw [hopp] at hlt
    exact lt_irrefl _ hlt
  have h13 : Disjoint L₁ L₂Neg := Finset.disjoint_filter.mpr fun l hlL hself hlt ↦ by
    have hopp : ZMod.oppositeLeader n (Fintype.card F) L l = l :=
      (ZMod.oppositeLeader_eq_self_iff hcop hL hlL).mpr hself
    rw [hopp] at hlt
    exact lt_irrefl _ hlt
  have h23 : Disjoint L₂Pos L₂Neg := Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : L₁ ∪ (L₂Pos ∪ L₂Neg) = L := by
    ext l
    simp only [Finset.mem_union, Finset.mem_filter, L₁, L₂Pos, L₂Neg]
    refine ⟨?_, fun hlL ↦ ?_⟩
    · rintro (⟨h, _⟩ | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
    · by_cases hself : ZMod.cyclotomicCoset n (Fintype.card F) l =
          ZMod.cyclotomicCoset n (Fintype.card F) (-l)
      · exact Or.inl ⟨hlL, hself⟩
      · have hne : ZMod.oppositeLeader n (Fintype.card F) L l ≠ l :=
          fun heq ↦ hself ((ZMod.oppositeLeader_eq_self_iff hcop hL hlL).mp heq)
        have hval : (ZMod.oppositeLeader n (Fintype.card F) L l).val ≠ l.val :=
          fun h ↦ hne (ZMod.val_injective n h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · exact Or.inr (Or.inr ⟨hlL, hlt⟩)
        · exact Or.inr (Or.inl ⟨hlL, hgt⟩)
  have hneg_prod :
      (∏ l ∈ L₂Neg, minpoly F (α ^ l.val)) =
        ∏ l ∈ L₂Pos, (minpoly F (α ^ l.val)).reciprocal := by
    refine Finset.prod_bij (fun l _ ↦ ZMod.oppositeLeader n (Fintype.card F) L l) ?_ ?_ ?_ ?_
    · intro l hl
      have hlL : l ∈ L := (Finset.mem_filter.mp hl).1
      have hlt : (ZMod.oppositeLeader n (Fintype.card F) L l).val < l.val :=
        (Finset.mem_filter.mp hl).2
      rw [Finset.mem_filter]
      refine ⟨ZMod.oppositeLeader_mem hL l, ?_⟩
      rwa [ZMod.oppositeLeader_oppositeLeader hcop hL hlL]
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := ZMod.oppositeLeader_oppositeLeader hcop hL (Finset.mem_filter.mp hl₁).1
      have h2 := ZMod.oppositeLeader_oppositeLeader hcop hL (Finset.mem_filter.mp hl₂).1
      rw [← h1, heq, h2]
    · intro k hk
      have hkL : k ∈ L := (Finset.mem_filter.mp hk).1
      have hlt : k.val < (ZMod.oppositeLeader n (Fintype.card F) L k).val :=
        (Finset.mem_filter.mp hk).2
      refine ⟨ZMod.oppositeLeader n (Fintype.card F) L k,
        Finset.mem_filter.mpr ⟨ZMod.oppositeLeader_mem hL k, ?_⟩,
        ZMod.oppositeLeader_oppositeLeader hcop hL hkL⟩
      rwa [ZMod.oppositeLeader_oppositeLeader hcop hL hkL]
    · intro l hl
      have hlL : l ∈ L := (Finset.mem_filter.mp hl).1
      rw [FiniteField.reciprocal_minpoly_pow hα (ZMod.oppositeLeader n (Fintype.card F) L l)]
      refine (FiniteField.minpoly_pow_val_eq_iff hα).mpr ?_
      have hopp : ZMod.oppositeLeader n (Fintype.card F) L
          (ZMod.oppositeLeader n (Fintype.card F) L l) = l :=
        ZMod.oppositeLeader_oppositeLeader hcop hL hlL
      rw [← ZMod.cyclotomicCoset_oppositeLeader hcop hL
        (ZMod.oppositeLeader n (Fintype.card F) L l), hopp]
      exact ZMod.self_mem_cyclotomicCoset n (Fintype.card F) l
  rw [eq_factor_transversal hα hL, ← hunion,
    Finset.prod_union (Finset.disjoint_union_right.mpr ⟨h12, h13⟩),
    Finset.prod_union h23, hneg_prod, Finset.prod_mul_distrib]

end FactorizationAndSelfReciprocal

section TraceAndZeroTrace

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- Canonical bijection `Fin (q ^ m - 1) ≃ Eˣ` induced by a primitive `(q ^ m - 1)`-th root
of unity `α : E`, sending `i ↦ α ^ (i : ℕ)`. -/
noncomputable def primitiveRootUnitsEquiv {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1)) :
    Fin (Fintype.card F ^ Module.finrank F E - 1) ≃ Eˣ :=
  let _ := Fintype.ofFinite E
  let _ := Classical.decEq E
  have hm : 0 < Module.finrank F E := Module.finrank_pos
  have hn_pos : 0 < Fintype.card F ^ Module.finrank F E - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Fintype.one_lt_card hm.ne')
  let f : Fin (Fintype.card F ^ Module.finrank F E - 1) → Eˣ := fun i ↦
    Units.mk0 (α ^ (i : ℕ)) (pow_ne_zero _ (hα.ne_zero hn_pos.ne'))
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext <|
    hα.pow_inj i.isLt j.isLt (congrArg Units.val hij)
  have hcard : Fintype.card (Fin (Fintype.card F ^ Module.finrank F E - 1)) = Fintype.card Eˣ := by
    rw [Fintype.card_fin, Fintype.card_units, ← Nat.card_eq_fintype_card (α := E),
      Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- Evaluation of `primitiveRootUnitsEquiv`. -/
@[simp]
theorem coe_primitiveRootUnitsEquiv_apply {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    (i : Fin (Fintype.card F ^ Module.finrank F E - 1)) :
    (primitiveRootUnitsEquiv hα i : E) = α ^ (i : ℕ) := by rfl

/-- **Proposition `\ref{tracerepr}` (coordinate form)**: trace representation of any cyclic code
of length `n = q ^ m - 1` over `F`. -/
theorem prop_tracerepr {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    {L : Finset (ZMod (Fintype.card F ^ Module.finrank F E - 1))}
    (hL : ZMod.IsCyclotomicTransversal (Fintype.card F ^ Module.finrank F E - 1)
      (Fintype.card F) L)
    {C : LinearCode F (Fin (Fintype.card F ^ Module.finrank F E - 1))} (hC : IsCyclicCode C)
    (v : Fin (Fintype.card F ^ Module.finrank F E - 1) → F) :
    v ∈ C ↔
      ∃ lam : basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C → E,
        v = fun i : Fin (Fintype.card F ^ Module.finrank F E - 1) ↦ Algebra.trace F E
          (∑ l : basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C,
            lam l * (α ^ (i : ℕ)) ^ (l : ZMod (Fintype.card F ^ Module.finrank F E - 1)).val) :=
  mem_cyclicCode_iff_exists_trace_sum hα hL hC v

/-- **Proposition `\ref{tracerepr}` ($E^\times$-indexed form)**: trace representation indexed by
`x : Eˣ` via `primitiveRootUnitsEquiv hα`, matching `(∑_{j ∈ S} Tr_{q^m/q}(λ_j x^{i_j}))_{x ∈ Eˣ}`.
-/
theorem prop_tracerepr_units {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ Module.finrank F E - 1))
    {L : Finset (ZMod (Fintype.card F ^ Module.finrank F E - 1))}
    (hL : ZMod.IsCyclotomicTransversal (Fintype.card F ^ Module.finrank F E - 1)
      (Fintype.card F) L)
    {C : LinearCode F (Fin (Fintype.card F ^ Module.finrank F E - 1))} (hC : IsCyclicCode C)
    (v : Fin (Fintype.card F ^ Module.finrank F E - 1) → F) :
    v ∈ C ↔
      ∃ lam : basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C → E,
        ∀ x : Eˣ, v ((primitiveRootUnitsEquiv hα).symm x) =
          ∑ l : basicDualZeroLeaders (Fintype.card F ^ Module.finrank F E - 1) α L C,
            Algebra.trace F E
              (lam l * (x : E) ^ (l : ZMod (Fintype.card F ^ Module.finrank F E - 1)).val) := by
  rw [prop_tracerepr hα hL hC v]
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, rfl⟩
    refine ⟨lam, fun x ↦ ?_⟩
    have hx : α ^ (((primitiveRootUnitsEquiv hα).symm x :
        Fin (Fintype.card F ^ Module.finrank F E - 1)) : ℕ) = (x : E) := by
      rw [← coe_primitiveRootUnitsEquiv_apply hα ((primitiveRootUnitsEquiv hα).symm x),
        Equiv.apply_symm_apply]
    dsimp only
    rw [hx, map_sum]
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, funext fun i ↦ ?_⟩
    have hi := hlam (primitiveRootUnitsEquiv hα i)
    rw [Equiv.symm_apply_apply, coe_primitiveRootUnitsEquiv_apply] at hi
    rw [hi, map_sum]

/-- **Theorem `\ref{ZEROTRACE}` (repaired general form)**: trace-sum vanishing over all `x : E`
holds iff `Tr_{E / E^{q^{δ_j}}}(λ_j) = 0` for all `j`, without requiring `|B_j| < m` when
`λ_j = 0`. -/
theorem thm_zerotrace_repaired {t : ℕ} (k : Fin t → ℕ) (hk : ∀ j, 0 < k j)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₁))
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₂)))
    (lam : Fin t → E) :
    (∀ x : E, Algebra.trace F E (∑ j : Fin t, lam j * x ^ k j) = 0) ↔
      ∀ j : Fin t,
        Algebra.trace
          (IntermediateField.frobeniusPow F E
            (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
              (Fintype.card F) (k j)).card)
          E (lam j) = 0 :=
  FiniteField.forall_trace_mul_pow_eq_zero_iff k hk hdisj lam

/-- **Theorem `\ref{ZEROTRACE}` (sharp nonzero-scalar form)**: when `λ_j ≠ 0` for every `j`,
trace-sum vanishing over all `x : E` holds iff `|B_{k_j}| < m` and
`Tr_{E / E^{q^{δ_j}}}(λ_j) = 0` for all `j`. -/
theorem thm_zerotrace_of_ne_zero {t : ℕ} (k : Fin t → ℕ) (hk : ∀ j, 0 < k j)
    (hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₁))
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1) (Fintype.card F) (k j₂)))
    (lam : Fin t → E) (hlam : ∀ j, lam j ≠ 0) :
    (∀ x : E, Algebra.trace F E (∑ j : Fin t, lam j * x ^ k j) = 0) ↔
      ∀ j : Fin t,
        (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
          (Fintype.card F) (k j)).card < Module.finrank F E ∧
        Algebra.trace
          (IntermediateField.frobeniusPow F E
            (ZMod.cyclotomicCoset (Fintype.card F ^ Module.finrank F E - 1)
              (Fintype.card F) (k j)).card)
          E (lam j) = 0 :=
  FiniteField.forall_trace_mul_pow_eq_zero_iff_of_ne_zero k hk hdisj lam hlam

end TraceAndZeroTrace

section ExtensionExistence

universe u

/-- For any finite field `F` and `n ≥ 1` coprime to `Fintype.card F`, the splitting field of
`X ^ n - 1` over `F` is a finite field extension containing a primitive `n`-th root of unity. -/
theorem exists_splittingField_isPrimitiveRoot (F : Type u) [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (hcop : (Fintype.card F).Coprime n) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E) (α : E),
      IsPrimitiveRoot α n := by
  let E := (X ^ n - 1 : F[X]).SplittingField
  have _ : FiniteDimensional F E := Polynomial.IsSplittingField.finiteDimensional E (X ^ n - 1)
  let _ : Fintype E := Module.fintypeOfFintype (Module.finBasis F E)
  obtain ⟨p, hp_char⟩ := CharP.exists F
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have hp_dvd_card : p ∣ Fintype.card F := by
    obtain ⟨q₀, hchar_q, ⟨s, hspos⟩, _, hcard⟩ := FiniteField.card' F
    have hpeq : p = q₀ := CharP.eq F hp_char hchar_q
    rw [hpeq, hcard]
    exact dvd_pow_self q₀ hspos.ne'
  have hndvd : ¬ p ∣ n := fun h ↦ hp_prime.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd h hp_dvd_card)
  have hsep : (X ^ n - 1 : F[X]).Separable := by
    simpa only [C_1] using Polynomial.separable_X_pow_sub_C' p n (1 : F) hndvd one_ne_zero
  have hsepE : (X ^ n - 1 : E[X]).Separable := by
    have hsepE' : ((X ^ n - 1 : F[X]).map (algebraMap F E)).Separable := hsep.map
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using hsepE'
  have hsplits : (X ^ n - 1 : E[X]).Splits := by
    have hs := Polynomial.IsSplittingField.splits E (X ^ n - 1 : F[X])
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using
      hs
  have hnodup : (X ^ n - 1 : E[X]).roots.Nodup := Polynomial.nodup_roots hsepE
  have hdeg : (X ^ n - 1 : E[X]).natDegree = n := by
    simpa only [C_1] using natDegree_X_pow_sub_C (n := n) (1 : E)
  have hcard_roots : (X ^ n - 1 : E[X]).roots.card = n := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg]
  classical
  let S : Finset E := (X ^ n - 1 : E[X]).roots.toFinset
  have hS_card : S.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hroot_mem : ∀ r : S, r.1 ^ n = 1 := fun ⟨r, hr⟩ ↦ by
    have hne : (X ^ n - 1 : E[X]) ≠ 0 := by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : E) (NeZero.ne n)).ne_zero
    have hr' := (Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp hr)
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hr'
    exact hr'
  have hroot_ne : ∀ r : S, r.1 ≠ 0 := fun r hr0 ↦ by
    have hp := hroot_mem r
    rw [hr0, zero_pow (NeZero.ne n)] at hp
    exact zero_ne_one hp
  let f : S → rootsOfUnity n E := fun r ↦
    ⟨Units.mk0 r.1 (hroot_ne r), (mem_rootsOfUnity' n _).mpr (hroot_mem r)⟩
  have hinj : Function.Injective f := fun r₁ r₂ h ↦ Subtype.ext (congrArg (fun u ↦ (u.1 : E)) h)
  have hle : n ≤ Nat.card (rootsOfUnity n E) :=
    calc
      n = S.card := hS_card.symm
      _ = Nat.card S := (Nat.card_eq_finsetCard S).symm
      _ ≤ Nat.card (rootsOfUnity n E) := Nat.card_le_card_of_injective f hinj
  have hcard_eq : Nat.card (rootsOfUnity n E) = n := le_antisymm (card_rootsOfUnity E n) hle
  obtain ⟨α, hα⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp hcard_eq
  exact ⟨E, inferInstance, inferInstance, inferInstance, α, hα⟩

/-- For any finite field `F` and `m ≥ 1`, there exists a degree-`m` finite field extension `E / F`
containing a primitive `(Fintype.card F ^ m - 1)`-th root of unity `α : E`. -/
theorem exists_extension_isPrimitiveRoot (F : Type u) [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E) (α : E),
      Module.finrank F E = m ∧ IsPrimitiveRoot α (Fintype.card F ^ m - 1) := by
  obtain ⟨E, instF, instFT, instA, hfin⟩ := FiniteField.exists_finiteField_extension F hm
  let _ := Classical.decEq E
  have hcardE : Fintype.card E = Fintype.card F ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hfin,
      Nat.card_eq_fintype_card]
  have hcardU : Fintype.card Eˣ = Fintype.card F ^ m - 1 := by
    rw [Fintype.card_units, hcardE]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf u = Fintype.card F ^ m - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hu
  have hu_prim : IsPrimitiveRoot (u : E) (Fintype.card F ^ m - 1) :=
    { pow_eq_one := by
        rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
      dvd_of_pow_eq_one := fun l hl ↦ by
        rw [← hord]
        exact orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using hl)) }
  exact ⟨E, instF, instFT, instA, (u : E), hfin, hu_prim⟩

end ExtensionExistence

end Papers.arxiv_2304_12229
