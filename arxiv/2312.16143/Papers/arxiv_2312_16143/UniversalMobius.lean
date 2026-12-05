module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.WithoutReplacement
public import Papers.arxiv_2312_16143.ChainExpectation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Universal Finpartition Möbius Inversion and Ordered Operator Products

This module proves the vector-valued set-partition Möbius inversion identity for injective
tuples (`sum_injTuples_eq_sum_finpartition`) and introduces the ordered continuous linear map
product `clmVecProd` together with its norm bound (`norm_clmVecProd_le`) and subset-split
binomial expansion (`clmVecProd_add`), laying the foundation for non-commutative operator-vector
covariance expansions in arbitrary real Banach/Hilbert spaces.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2312_16143

/-! ### Universal Finpartition Möbius inversion and ordered CLM products -/

section UniversalMobius

variable {α Z : Type*}

private def constOnParts [DecidableEq α] (s : Finset α) (z : s → Z) (P : Finpartition s) :
    Prop :=
  ∀ B ∈ P.parts, ∀ a b : s, a.1 ∈ B → b.1 ∈ B → z a = z b

private def fiberPart [DecidableEq α] [DecidableEq Z]
    (s : Finset α) (z : s → Z) : Finpartition s :=
  let fib : Z → Finset α := fun v =>
    ((Finset.univ : Finset s).filter fun i => z i = v).map ⟨Subtype.val, Subtype.coe_injective⟩
  let vals : Finset Z := (Finset.univ : Finset s).image z
  { parts := vals.image fib
    supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun C₁ hC₁ C₂ hC₂ hne => by
      dsimp only [Function.onFun, id]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
      have hv : v₁ ≠ v₂ := fun h => hne (congrArg fib h)
      simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx₁ hx₂
      rcases hx₁ with ⟨i₁, hi₁, rfl⟩
      rcases hx₂ with ⟨i₂, hi₂, h12⟩
      have hieq : i₁ = i₂ := Subtype.ext h12.symm
      exact hv (hi₁.symm.trans (hieq ▸ hi₂))
    sup_parts := by
      ext x
      simp only [Finset.mem_sup, id_eq, Finset.mem_image, fib, vals]
      constructor
      · rintro ⟨_, ⟨_, ⟨i₀, _, rfl⟩, rfl⟩, hx⟩
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact i.2
      · intro hx
        refine ⟨fib (z ⟨x, hx⟩), ⟨z ⟨x, hx⟩, ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
        simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨⟨x, hx⟩, rfl, rfl⟩
    bot_notMem := fun h => by
      rcases Finset.mem_image.mp h with ⟨v, hv, hbot⟩
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have hi : i.1 ∈ fib (z i) := by
        simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨i, rfl, rfl⟩
      rw [Finset.bot_eq_empty] at hbot
      rw [hbot] at hi
      exact Finset.notMem_empty _ hi }

private theorem constOnParts_iff_refines [DecidableEq α] [DecidableEq Z]
    {s : Finset α} (z : s → Z) (P : Finpartition s) :
    constOnParts s z P ↔ ∀ B ∈ P.parts, ∃ C ∈ (fiberPart s z).parts, B ⊆ C := by
  constructor
  · intro hP B hB
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    have has : a ∈ s := P.le hB ha
    let C := ((Finset.univ : Finset s).filter fun i => z i = z ⟨a, has⟩).map
      ⟨Subtype.val, Subtype.coe_injective⟩
    refine ⟨C, Finset.mem_image.mpr ⟨z ⟨a, has⟩,
      Finset.mem_image_of_mem z (Finset.mem_univ _), rfl⟩, fun x hx => ?_⟩
    have hxs : x ∈ s := P.le hB hx
    simp only [C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨⟨x, hxs⟩, hP B hB ⟨x, hxs⟩ ⟨a, has⟩ hx ha, rfl⟩
  · intro href B hB a b ha hb
    obtain ⟨C, hC, hBC⟩ := href B hB
    rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
    have haC := hBC ha
    have hbC := hBC hb
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at haC hbC
    rcases haC with ⟨a', ha', hae⟩
    rcases hbC with ⟨b', hb', hbe⟩
    have haeq : a = a' := Subtype.ext hae.symm
    have hbeq : b = b' := Subtype.ext hbe.symm
    rw [haeq, hbeq, ha', hb']

private theorem sum_finpartition_refines [DecidableEq α] {s : Finset α}
    (Q : Finpartition s) (w : Finset α → ℝ) :
    ∑ P ∈ (Finset.univ : Finset (Finpartition s)).filter
        (fun P => ∀ B ∈ P.parts, ∃ C ∈ Q.parts, B ⊆ C),
        ∏ B ∈ P.parts, w B =
      ∏ C ∈ Q.parts, ∑ P_C : Finpartition C, ∏ B ∈ P_C.parts, w B := by
  classical
  let filt := (Finset.univ : Finset (Finpartition s)).filter
    (fun P => ∀ B ∈ P.parts, ∃ C ∈ Q.parts, B ⊆ C)
  let Φ : (∀ C : Q.parts, Finpartition C.1) → Finpartition s := fun f =>
    { parts := Q.parts.attach.biUnion fun C => (f C).parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne => by
        dsimp only [Function.onFun, id]
        rw [Finset.mem_coe, Finset.mem_biUnion] at hB₁ hB₂
        rcases hB₁ with ⟨C₁, _, hB₁⟩
        rcases hB₂ with ⟨C₂, _, hB₂⟩
        by_cases hC : C₁ = C₂
        · subst hC; exact (f C₁).disjoint hB₁ hB₂ hne
        · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
            Finset.disjoint_left.mp (Q.disjoint C₁.2 C₂.2 (fun h => hC (Subtype.ext h)))
              ((f C₁).le hB₁ hx₁) ((f C₂).le hB₂ hx₂)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_biUnion, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨B, ⟨C, hBC⟩, hxB⟩; exact Q.le C.2 ((f C).le hBC hxB)
        · intro hx
          obtain ⟨C, hC, hxC⟩ := Q.exists_mem hx
          obtain ⟨B, hB, hxB⟩ := (f ⟨C, hC⟩).exists_mem hxC
          exact ⟨B, ⟨⟨C, hC⟩, hB⟩, hxB⟩
      bot_notMem := fun h => by
        rw [Finset.mem_biUnion] at h
        rcases h with ⟨C, _, hbot⟩
        exact (f C).bot_notMem hbot }
  have hΦ_mem : ∀ f, Φ f ∈ filt := fun f =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun B hB => by
      rw [Finset.mem_biUnion] at hB
      rcases hB with ⟨C, _, hBC⟩
      exact ⟨C.1, C.2, (f C).le hBC⟩⟩
  have hΦ_inj : ∀ f₁ ∈ Finset.univ, ∀ f₂ ∈ Finset.univ, Φ f₁ = Φ f₂ → f₁ = f₂ :=
    fun f₁ _ f₂ _ h => funext fun C => Finpartition.ext (Finset.ext fun B => by
      have hmem : ∀ f (B : Finset α), B ∈ (f C).parts ↔ B ∈ (Φ f).parts ∧ B ⊆ C.1 := fun f B => by
        constructor
        · intro hB
          exact ⟨Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ C, hB⟩, (f C).le hB⟩
        · rintro ⟨hB, hBC⟩
          rw [Finset.mem_biUnion] at hB
          rcases hB with ⟨C', _, hBC'⟩
          by_cases heq : C' = C
          · exact heq ▸ hBC'
          · obtain ⟨x, hx⟩ := (f C').nonempty_of_mem_parts hBC'
            have hdisj := Q.disjoint C.2 C'.2 (fun hc => heq (Subtype.ext hc.symm))
            exact (Finset.disjoint_left.mp hdisj (hBC hx) ((f C').le hBC' hx)).elim
      rw [hmem f₁ B, hmem f₂ B, h])
  have hΦ_surj : ∀ P ∈ filt, ∃ f, ∃ (_ : f ∈ Finset.univ), Φ f = P := fun P hP => by
    have href := (Finset.mem_filter.mp hP).2
    let f : ∀ C : Q.parts, Finpartition C.1 := fun C =>
      { parts := P.parts.filter (· ⊆ C.1)
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne => by
          dsimp only [Function.onFun, id]
          exact P.disjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne
        sup_parts := by
          ext x
          simp only [Finset.mem_sup, id_eq, Finset.mem_filter]
          constructor
          · rintro ⟨B, ⟨_, hBC⟩, hxB⟩; exact hBC hxB
          · intro hxC
            obtain ⟨B, hB, hxB⟩ := P.exists_mem (Q.le C.2 hxC)
            obtain ⟨C', hC', hBC'⟩ := href B hB
            have heq : C' = C.1 := Q.eq_of_mem_parts hC' C.2 (hBC' hxB) hxC
            exact ⟨B, ⟨hB, heq ▸ hBC'⟩, hxB⟩
        bot_notMem := fun h => P.bot_notMem (Finset.mem_filter.mp h).1 }
    refine ⟨f, Finset.mem_univ _, Finpartition.ext (Finset.ext fun B => ?_)⟩
    simp only [Φ, Finset.mem_biUnion, Finset.mem_attach, true_and, f, Finset.mem_filter]
    exact ⟨fun ⟨C, hB, _⟩ => hB, fun hB => let ⟨C, hC, hBC⟩ := href B hB; ⟨⟨C, hC⟩, hB, hBC⟩⟩
  have hsum : ∑ P ∈ filt, ∏ B ∈ P.parts, w B =
      ∑ f : (∀ C : Q.parts, Finpartition C.1), ∏ B ∈ (Φ f).parts, w B :=
    (Finset.sum_bij (fun f _ => Φ f) (fun f _ => hΦ_mem f) hΦ_inj hΦ_surj
      fun _ _ => rfl).symm
  have hprod_eq : ∀ f : (∀ C : Q.parts, Finpartition C.1),
      ∏ B ∈ (Φ f).parts, w B = ∏ C : Q.parts, ∏ B ∈ (f C).parts, w B := fun f => by
    refine Finset.prod_biUnion fun C₁ _ C₂ _ hne => ?_
    exact Finset.disjoint_left.mpr fun B h1 h2 => by
      obtain ⟨x, hx⟩ := (f C₁).nonempty_of_mem_parts h1
      exact Finset.disjoint_left.mp (Q.disjoint C₁.2 C₂.2 (fun h => hne (Subtype.ext h)))
        ((f C₁).le h1 hx) ((f C₂).le h2 hx)
  have hpi : ∑ f : (∀ C : Q.parts, Finpartition C.1), ∏ C : Q.parts, ∏ B ∈ (f C).parts, w B =
      ∏ C : Q.parts, ∑ P_C : Finpartition C.1, ∏ B ∈ P_C.parts, w B :=
    (Fintype.prod_sum (fun (C : Q.parts) (P_C : Finpartition C.1) => ∏ B ∈ P_C.parts, w B)).symm
  rw [hsum, Finset.sum_congr rfl (fun f _ => hprod_eq f), hpi]
  exact Finset.prod_coe_sort Q.parts (fun C => ∑ P_C : Finpartition C, ∏ B ∈ P_C.parts, w B)

/-- Universal set-partition Möbius inversion identity for injective tuples with values in any real
vector space `W`. -/
theorem sum_injTuples_eq_sum_finpartition [DecidableEq α] [DecidableEq Z]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Finset α) (D : Finset Z) (G : (s → Z) → W) :
    ∑ z ∈ injTuples s D, G z =
      ∑ P : Finpartition s,
        (∏ B ∈ P.parts, (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)) •
          ∑ x : P.parts → D,
            G (fun i : s => (x ⟨P.part i.1, P.part_mem.mpr i.2⟩).1) := by
  classical
  let w : Finset α → ℝ := fun B => (-1 : ℝ) ^ (B.card - 1) * ((B.card - 1).factorial : ℝ)
  let partFill : ∀ P : Finpartition s, (P.parts → Z) → (s → Z) :=
    fun P x i => x ⟨P.part i.1, P.part_mem.mpr i.2⟩
  let T : Finset (s → Z) := Fintype.piFinset fun _ : s => D
  have hP_sum : ∀ P : Finpartition s,
      (∑ x : P.parts → D, G (partFill P (fun C => (x C).1))) =
        ∑ z ∈ T, if constOnParts s z P then G z else 0 := fun P => by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => partFill P fun C => (x C).1) ?_ ?_ ?_ fun _ _ => rfl
    · intro x _
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (x _).2, ?_⟩
      intro B hB a b ha hb
      simp only [partFill, P.part_eq_of_mem hB ha, P.part_eq_of_mem hB hb]
    · intro x₁ _ x₂ _ h
      funext C
      obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts C.2
      have hval := congrFun h ⟨a, P.le C.2 ha⟩
      simp only [partFill] at hval
      have hC : (⟨P.part a, P.part_mem.mpr (P.le C.2 ha)⟩ : P.parts) = C :=
        Subtype.ext (P.part_eq_of_mem C.2 ha)
      exact Subtype.ext (by simpa [hC] using hval)
    · intro z hz
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hz
      let pick : P.parts → Z := fun C => z ⟨(P.nonempty_of_mem_parts C.2).choose,
        P.le C.2 (P.nonempty_of_mem_parts C.2).choose_spec⟩
      have hpick_mem : ∀ C : P.parts, pick C ∈ D := fun C => hz.1 _
      refine ⟨fun C => ⟨pick C, hpick_mem C⟩, Finset.mem_univ _, funext fun i => ?_⟩
      dsimp only [partFill, pick]
      let C : P.parts := ⟨P.part i.1, P.part_mem.mpr i.2⟩
      exact hz.2 C.1 C.2 ⟨(P.nonempty_of_mem_parts C.2).choose,
        P.le C.2 (P.nonempty_of_mem_parts C.2).choose_spec⟩ i
        (P.nonempty_of_mem_parts C.2).choose_spec (P.mem_part i.2)
  have hpart_unit : ∀ C : Finset α,
      (∑ P_C : Finpartition C, ∏ B ∈ P_C.parts, w B) = if C.card ≤ 1 then (1 : ℝ) else 0 := by
    intro C
    have hmob := sum_injTuples_prod (R := ℝ) C ({0} : Finset ℕ) (fun _ _ => (1 : ℝ))
    simp only [Finset.sum_singleton, Finset.prod_const_one, mul_one] at hmob
    rw [← hmob, Finset.sum_const, nsmul_eq_mul, mul_one, injTuples_card]
    have hc1 : ({0} : Finset ℕ).card = 1 := Finset.card_singleton 0
    rw [hc1]
    by_cases hC1 : C.card ≤ 1
    · simp only [hC1, ↓reduceIte]
      rcases (by omega : C.card = 0 ∨ C.card = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [hC1, ↓reduceIte]
      have hlt : 1 < C.card := by omega
      exact_mod_cast Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (Nat.sub_self 1)
  have hfiber_val : ∀ z ∈ T,
      (∑ P : Finpartition s, if constOnParts s z P then ∏ B ∈ P.parts, w B else 0) =
        if Function.Injective z then (1 : ℝ) else 0 := fun z _ => by
    rw [← Finset.sum_filter]
    have hfilt_eq : (Finset.univ : Finset (Finpartition s)).filter (constOnParts s z) =
        (Finset.univ : Finset (Finpartition s)).filter
          (fun P => ∀ B ∈ P.parts, ∃ C ∈ (fiberPart s z).parts, B ⊆ C) := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, constOnParts_iff_refines]
    rw [hfilt_eq, sum_finpartition_refines (fiberPart s z) w]
    simp_rw [hpart_unit]
    by_cases hinj : Function.Injective z
    · simp only [hinj, ↓reduceIte]
      refine Finset.prod_eq_one fun C hC => ?_
      have hle1 : C.card ≤ 1 := by
        rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
        rw [Finset.card_map, Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact hinj (hi₁.trans hi₂.symm)
      simp [hle1]
    · simp only [hinj, ↓reduceIte]
      obtain ⟨i₁, i₂, heq, hne⟩ := Function.not_injective_iff.mp hinj
      let C := ((Finset.univ : Finset s).filter fun i => z i = z i₁).map
        ⟨Subtype.val, Subtype.coe_injective⟩
      have hC_mem : C ∈ (fiberPart s z).parts :=
        Finset.mem_image.mpr ⟨z i₁, Finset.mem_image_of_mem z (Finset.mem_univ _), rfl⟩
      have hnot : ¬ C.card ≤ 1 := by
        rw [Finset.card_map, Finset.card_le_one]
        intro hle
        have h1 : i₁ ∈ (Finset.univ : Finset s).filter fun i => z i = z i₁ := by simp
        have h2 : i₂ ∈ (Finset.univ : Finset s).filter fun i => z i = z i₁ := by simp [heq]
        exact hne (hle i₁ h1 i₂ h2)
      exact Finset.prod_eq_zero hC_mem (by simp [hnot])
  symm
  calc
    ∑ P : Finpartition s, (∏ B ∈ P.parts, w B) •
        ∑ x : P.parts → D, G (partFill P (fun C => (x C).1))
        = ∑ P : Finpartition s, (∏ B ∈ P.parts, w B) •
            ∑ z ∈ T, if constOnParts s z P then G z else 0 := by
          refine Finset.sum_congr rfl fun P _ => congrArg _ (hP_sum P)
    _ = ∑ P : Finpartition s, ∑ z ∈ T,
          (if constOnParts s z P then ∏ B ∈ P.parts, w B else 0) • G z := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    _ = ∑ z ∈ T, (∑ P : Finpartition s,
          if constOnParts s z P then ∏ B ∈ P.parts, w B else 0) • G z := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.sum_smul ..).symm
    _ = ∑ z ∈ T, (if Function.Injective z then (1 : ℝ) else 0) • G z := by
          exact Finset.sum_congr rfl fun z hz => congrArg (· • G z) (hfiber_val z hz)
    _ = ∑ z ∈ injTuples s D, G z := by
          simp_rw [ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
          congr 1
          ext z
          simp only [Finset.mem_filter, T, Fintype.mem_piFinset, mem_injTuples]

/-- Continuous linear product applied to a vector: `(A 0 ∘ ... ∘ A (r - 1)) v`. -/
def clmVecProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (A : Fin r → (E →L[ℝ] E)) (v : E) : E :=
  (List.ofFn fun j : Fin r => A j).prod v

/-- Defining formula for `clmVecProd`. -/
theorem clmVecProd_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (A : Fin r → (E →L[ℝ] E)) (v : E) :
    clmVecProd A v = (List.ofFn fun j : Fin r => A j).prod v := rfl

/-- Norm bound for `clmVecProd` from separate operator and vector norm bounds. -/
theorem norm_clmVecProd_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (A : Fin r → (E →L[ℝ] E)) (v : E) {M_A M_v : ℝ} (hMA : 0 ≤ M_A)
    (hA : ∀ j, ‖A j‖ ≤ M_A) (hv : ‖v‖ ≤ M_v) :
    ‖clmVecProd A v‖ ≤ M_A ^ r * M_v := by
  rw [clmVecProd]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hprod : ‖(List.ofFn fun j : Fin r => A j).prod‖ ≤ M_A ^ r := by
    have hgen : ∀ l : List (E →L[ℝ] E), (∀ T ∈ l, ‖T‖ ≤ M_A) → ‖l.prod‖ ≤ M_A ^ l.length := by
      intro l hl
      induction l with
      | nil => simp only [List.prod_nil, List.length_nil, pow_zero]
               exact ContinuousLinearMap.norm_id_le
      | cons T ts ih =>
        simp only [List.prod_cons, List.length_cons, pow_succ']
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hl T List.mem_cons_self)
            (ih fun U hU => hl U (List.mem_cons_of_mem T hU)) (norm_nonneg _) hMA)
    simpa [List.length_ofFn] using
      hgen (List.ofFn fun j : Fin r => A j) fun T hT => by
        rw [List.mem_ofFn] at hT
        rcases hT with ⟨j, rfl⟩
        exact hA j
  exact mul_le_mul hprod hv (norm_nonneg _) (pow_nonneg hMA _)

/-- Norm bound for `clmVecProd` from a single uniform operator/vector norm bound `M`. -/
theorem norm_clmVecProd_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (A : Fin r → (E →L[ℝ] E)) (v : E) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ j, ‖A j‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖clmVecProd A v‖ ≤ M ^ (r + 1) :=
  (norm_clmVecProd_le_mul A v hM hA hv).trans_eq (by ring)

/-- Subset-split expansion of `clmVecProd` for `A₀ j + A₁ j` and `v₀ + v₁` over subsets
`S : Finset (Fin (r + 1))`. -/
theorem clmVecProd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (A₀ A₁ : Fin r → (E →L[ℝ] E)) (v₀ v₁ : E) :
    clmVecProd (fun j => A₀ j + A₁ j) (v₀ + v₁) =
      ∑ S : Finset (Fin (r + 1)),
        clmVecProd (fun j : Fin r => if j.castSucc ∈ S then A₁ j else A₀ j)
          (if Fin.last r ∈ S then v₁ else v₀) := by
  induction r with
  | zero =>
    have hfin1 : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ S
      · right; ext i; rw [Fin.eq_zero i]; simpa using h0
      · left; ext i; rw [Fin.eq_zero i]; simpa using h0
    have hne : (∅ : Finset (Fin 1)) ≠ {0} := by
      intro h; exact Finset.notMem_empty 0 (h ▸ Finset.mem_singleton_self 0)
    rw [hfin1, Finset.sum_pair hne]
    simp [clmVecProd]
  | succ r ih =>
    have hstep : clmVecProd (fun j : Fin (r + 1) => A₀ j + A₁ j) (v₀ + v₁) =
        (A₀ 0 + A₁ 0) (clmVecProd (fun j : Fin r => A₀ j.succ + A₁ j.succ) (v₀ + v₁)) := by
      simp only [clmVecProd, List.ofFn_succ, List.prod_cons]
      rfl
    rw [hstep, ih (fun j => A₀ j.succ) (fun j => A₁ j.succ), add_apply, map_sum, map_sum]
    let e0 : Finset (Fin (r + 1)) → Finset (Fin (r + 2)) := fun S => S.map (Fin.succEmb (r + 1))
    let e1 : Finset (Fin (r + 1)) → Finset (Fin (r + 2)) :=
      fun S => insert 0 (S.map (Fin.succEmb (r + 1)))
    have hsplit : ∑ S : Finset (Fin (r + 2)),
          clmVecProd (fun j : Fin (r + 1) => if j.castSucc ∈ S then A₁ j else A₀ j)
            (if Fin.last (r + 1) ∈ S then v₁ else v₀) =
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 2)))).filter (fun S => 0 ∉ S),
            clmVecProd (fun j : Fin (r + 1) => if j.castSucc ∈ S then A₁ j else A₀ j)
              (if Fin.last (r + 1) ∈ S then v₁ else v₀)) +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 2)))).filter (fun S => 0 ∈ S),
            clmVecProd (fun j : Fin (r + 1) => if j.castSucc ∈ S then A₁ j else A₀ j)
              (if Fin.last (r + 1) ∈ S then v₁ else v₀) :=
      (Finset.sum_filter_not_add_sum_filter Finset.univ (fun S => (0 : Fin (r + 2)) ∈ S) _).symm
    have h0_eq : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 2)))).filter (fun S => 0 ∉ S),
          clmVecProd (fun j : Fin (r + 1) => if j.castSucc ∈ S then A₁ j else A₀ j)
            (if Fin.last (r + 1) ∈ S then v₁ else v₀) =
        ∑ S : Finset (Fin (r + 1)),
          A₀ 0 (clmVecProd (fun j : Fin r => if j.castSucc ∈ S then A₁ j.succ else A₀ j.succ)
            (if Fin.last r ∈ S then v₁ else v₀)) := by
      symm
      refine Finset.sum_bij (fun S _ => e0 S)
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [e0]⟩)
        (fun S₁ _ S₂ _ h => Finset.map_injective (Fin.succEmb (r + 1)) h)
        (fun S hS => by
          have h0 : (0 : Fin (r + 2)) ∉ S := (Finset.mem_filter.mp hS).2
          refine ⟨(Finset.univ : Finset (Fin (r + 1))).filter (fun j => j.succ ∈ S),
            Finset.mem_univ _, ?_⟩
          ext x
          cases x using Fin.cases with
          | zero => simp [e0, h0]
          | succ j => simp [e0])
        (fun S _ => by
          have h0 : (0 : Fin (r + 2)) ∉ e0 S := by simp [e0]
          have hcast0 : (0 : Fin (r + 1)).castSucc = 0 := rfl
          have hsucc : ∀ j : Fin r, (j.succ.castSucc ∈ e0 S) ↔ j.castSucc ∈ S := fun j => by
            dsimp only [e0]; rw [← Fin.succ_castSucc, Finset.mem_map]
            exact ⟨fun ⟨a, ha, h⟩ => (Fin.succ_inj.mp h) ▸ ha, fun hj => ⟨j.castSucc, hj, rfl⟩⟩
          have hlast : (Fin.last (r + 1) ∈ e0 S) ↔ Fin.last r ∈ S := by
            dsimp only [e0]; rw [← Fin.succ_last, Finset.mem_map]
            exact ⟨fun ⟨a, ha, h⟩ => (Fin.succ_inj.mp h) ▸ ha, fun hj => ⟨Fin.last r, hj, rfl⟩⟩
          simp only [clmVecProd, List.ofFn_succ, List.prod_cons,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            hcast0, h0, ↓reduceIte, hsucc, hlast])
    have h1_eq : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 2)))).filter (fun S => 0 ∈ S),
          clmVecProd (fun j : Fin (r + 1) => if j.castSucc ∈ S then A₁ j else A₀ j)
            (if Fin.last (r + 1) ∈ S then v₁ else v₀) =
        ∑ S : Finset (Fin (r + 1)),
          A₁ 0 (clmVecProd (fun j : Fin r => if j.castSucc ∈ S then A₁ j.succ else A₀ j.succ)
            (if Fin.last r ∈ S then v₁ else v₀)) := by
      symm
      refine Finset.sum_bij (fun S _ => e1 S)
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
        (fun S₁ _ S₂ _ h => Finset.map_injective (Fin.succEmb (r + 1)) (by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ j =>
            have := Finset.ext_iff.mp h j.succ
            simpa [e1, Fin.succ_ne_zero] using this))
        (fun S hS => by
          have h0 : (0 : Fin (r + 2)) ∈ S := (Finset.mem_filter.mp hS).2
          refine ⟨(Finset.univ : Finset (Fin (r + 1))).filter (fun j : Fin (r + 1) => j.succ ∈ S),
            Finset.mem_univ _, ?_⟩
          ext (x : Fin (r + 2))
          cases x using Fin.cases with
          | zero => simp [e1, h0]
          | succ j => simp [e1, Fin.succ_ne_zero])
        (fun S _ => by
          have h0 : (0 : Fin (r + 2)) ∈ e1 S := Finset.mem_insert_self _ _
          have hcast0 : (0 : Fin (r + 1)).castSucc = 0 := rfl
          have hsucc : ∀ j : Fin r, (j.succ.castSucc ∈ e1 S) ↔ j.castSucc ∈ S := fun j => by
            dsimp only [e1]; rw [← Fin.succ_castSucc, Finset.mem_insert, Finset.mem_map]
            refine ⟨?_, fun hj => Or.inr ⟨j.castSucc, hj, rfl⟩⟩
            rintro (h | ⟨a, ha, h⟩)
            · exact (Fin.succ_ne_zero _ h).elim
            · exact (Fin.succ_inj.mp h) ▸ ha
          have hlast : (Fin.last (r + 1) ∈ e1 S) ↔ Fin.last r ∈ S := by
            dsimp only [e1]; rw [← Fin.succ_last, Finset.mem_insert, Finset.mem_map]
            refine ⟨?_, fun hj => Or.inr ⟨Fin.last r, hj, rfl⟩⟩
            rintro (h | ⟨a, ha, h⟩)
            · exact (Fin.succ_ne_zero _ h).elim
            · exact (Fin.succ_inj.mp h) ▸ ha
          simp only [clmVecProd, List.ofFn_succ, List.prod_cons,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            hcast0, h0, ↓reduceIte, hsucc, hlast])
    rw [hsplit, h0_eq, h1_eq]

end UniversalMobius

end Papers.arxiv_2312_16143
