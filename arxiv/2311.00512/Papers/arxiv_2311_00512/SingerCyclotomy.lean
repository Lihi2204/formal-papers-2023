module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Davis, Sophie Huczynska, Laura
   Johnson, John Polhill, "Denniston partial difference sets exist in the odd prime case",
   arXiv:2311.00512, https://arxiv.org/abs/2311.00512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00512.QuadraticForms
public import Papers.arxiv_2311_00512.Cyclotomy
public import Papers.arxiv_2311_00512.Characters
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet

import PaperLib.Combinatorics.Additive.Bohr
import PaperLib.Combinatorics.DifferenceSet.DennistonOddFibers
import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Singer Difference Sets, Cyclotomic Quadric Decomposition, and Shifted PDSs

This module formalizes Section 3.2 (`main.tex:204-259`) together with the character-value
consequence in Section 4 (`main.tex:277`) of Davis, Huczynska, Johnson, and Polhill
(`arXiv:2311.00512v1`), proved entirely under standard Lean axioms:

1. **Norm of a primitive element and Theorem `cycPDS` (`main.tex:204-216`, `\label{cycPDS}`)**:
   if `α` is primitive in `E` (`|E| = |F|^2`), then `ω := Algebra.norm F α` is primitive in `F`
   (`isPrimitiveElement_norm`), `C_i^{|F|-1, 2m}` is the norm preimage of `ω^i` (`cycPDS_preimage`),
   and `xSet = ⋃ i ∈ I, C_i^{|F|-1, 2m}` (`cycPDS_biUnion`) where `|I| = p^(m-1) - 1`
   (`card_quadricNormIndices`).
2. **Trace hyperplane Singer difference set and Lemma `traceT` (`main.tex:220-232`)**:
   `traceHyperplaneSingerDiffSet p e F ω` is an `(e, (p^(m-1)-1)/(p-1), (p^(m-2)-1)/(p-1))`
   Singer difference set in `(ZMod e, +)` (`isDifferenceSet_traceHyperplaneSingerDiffSet`), and
   both `T = {x ∈ Fˣ | Tr x = 0}` and `I` decompose into `p - 1` pieces indexed by `D`
   (`traceT_eq_biUnion`, `quadricNormIndices_eq_biUnion`).
3. **Theorem `PDSthm` and Corollary `X_k` (`main.tex:239-259`, `277`)**:
   `cyclotomicUnionPDS` coincides with `xSet` (`xSet_eq_cyclotomicUnionPDS`, `PDSthm`), and the
   shifted union `shiftedQuadricPDS` (`X_k = α^{-k} X`) is a Type II regular PDS with nonprincipal
   character sums in `{p^(m-1) - 1, -((p - 1) * p^(m-1) + 1)}` (`shiftedQuadricPDS_isTypeIIPDS`,
   `charSum_shiftedQuadricPDS_mem`, `charSum_shiftedQuadricPDS_and_compl_mem`).
-/

public section

namespace Papers.arxiv_2311_00512

open Finset

/-! ### 1. Primitive Element Norms and Theorem `cycPDS` (`main.tex:204-218`) -/

section CycPDS

private lemma finrank_zmod_of_card_pow {p m : ℕ} [hp : Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hF : Fintype.card F = p ^ m) :
    Module.finrank (ZMod p) F = m := by
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
  rw [Nat.card_eq_fintype_card, hF, Nat.card_zmod] at hcard
  exact (Nat.pow_right_injective hp.out.one_lt hcard).symm

/-- If `Fintype.card E = Fintype.card F ^ 2` and `α : E` is a primitive element of `E`, then
`ω := Algebra.norm F α` is a primitive element of `F` (`main.tex:205`). -/
theorem isPrimitiveElement_norm {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) :
    IsPrimitiveElement (Algebra.norm F α) := by
  classical
  refine (isPrimitiveElement_iff _).mpr ⟨?_, fun c hc ↦ ?_⟩
  · intro h0
    exact hα.ne_zero ((norm_eq_zero_iff hE α).mp h0)
  · have hcard : 0 < #((Finset.univ : Finset E).filter fun y ↦ Algebra.norm F y = c) := by
      rw [card_norm_fiber_of_ne_zero hE hc]
      exact Nat.succ_pos _
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)] at hy
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, Algebra.norm_zero] at hy
      exact hc hy.symm
    obtain ⟨t, ht⟩ := hα.exists_pow_eq hy0
    refine ⟨t, ?_⟩
    rw [← map_pow, ht, hy]

/-- **Theorem `cycPDS`, part (i)** (`\label{cycPDS}`, `main.tex:207, 213-214`):
for primitive `α : E` (`|E| = |F|^2`) and `ω = Algebra.norm F α`, `C_i^{|F| - 1, 2m}` is the
nonzero preimage of `ω ^ i` under `Algebra.norm F` (matching `Q(x) = x ^ (|F| + 1)`). -/
theorem cycPDS_preimage {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) (i : ℕ) (x : E) :
    x ∈ cyclotomicClass α (Fintype.card F - 1) i ↔
      x ≠ 0 ∧ Algebra.norm F x = Algebra.norm F α ^ i := by
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  have hdvd : Fintype.card F - 1 ∣ Fintype.card E - 1 := by
    refine ⟨Fintype.card F + 1, ?_⟩
    rw [hE]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq2 : 1 ≤ Fintype.card F ^ 2 := one_le_pow₀ hq
    zify [hq, hq2]
    ring
  constructor
  · intro hx
    have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_cyclotomicClass hα.ne_zero _ _ (h0 ▸ hx)
    rw [mem_cyclotomicClass_iff] at hx
    rcases hx with ⟨t, rfl⟩
    refine ⟨hx0, ?_⟩
    rw [map_mul (Algebra.norm F), map_pow, map_pow, map_pow, hω.pow_card_sub_one, one_pow,
      mul_one]
  · rintro ⟨hx0, hnorm⟩
    obtain ⟨m, rfl⟩ := hα.exists_pow_eq hx0
    rw [map_pow] at hnorm
    have hmod : m ≡ i [MOD Fintype.card F - 1] := hω.pow_eq_pow_iff_modEq.mp hnorm
    have hm : α ^ m ∈ cyclotomicClass α (Fintype.card F - 1) m :=
      mem_cyclotomicClass_iff.mpr ⟨0, by simp⟩
    rwa [cyclotomicClass_eq_of_modEq hα.ne_zero hdvd hmod] at hm

/-- Corollary in terms of `quadFormNorm` (`main.tex:207`). -/
theorem mem_cyclotomicClass_iff_quadFormNorm_eq {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) (i : ℕ) (x : E) :
    x ∈ cyclotomicClass α (Fintype.card F - 1) i ↔
      x ≠ 0 ∧ quadFormNorm F E hE x = Algebra.norm F α ^ i := by
  simpa only [quadFormNorm_apply] using cycPDS_preimage hE hα i x

/-- The index set `I = {i < |F| - 1 | Tr(ω ^ i) = 0}` (`main.tex:208`). -/
noncomputable def quadricNormIndices (p : ℕ) (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (ω : F) : Finset ℕ :=
  (Finset.range (Fintype.card F - 1)).filter fun i ↦ Algebra.trace (ZMod p) F (ω ^ i) = 0

lemma quadricNormIndices_def (p : ℕ) (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (ω : F) :
    quadricNormIndices p F ω =
      (Finset.range (Fintype.card F - 1)).filter fun i ↦
        Algebra.trace (ZMod p) F (ω ^ i) = 0 := by
  rfl

@[simp]
lemma mem_quadricNormIndices_iff {p : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    {ω : F} {i : ℕ} :
    i ∈ quadricNormIndices p F ω ↔
      i < Fintype.card F - 1 ∧ Algebra.trace (ZMod p) F (ω ^ i) = 0 := by
  rw [quadricNormIndices_def, Finset.mem_filter, Finset.mem_range]

/-- The set `T = {x ∈ F \ {0} | Tr(x) = 0}` (`main.tex:224`). -/
noncomputable def traceZeroNonzero (p : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] : Finset F :=
  Finset.univ.filter fun x ↦ x ≠ 0 ∧ Algebra.trace (ZMod p) F x = 0

lemma traceZeroNonzero_def (p : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] :
    traceZeroNonzero p F =
      Finset.univ.filter fun x ↦ x ≠ 0 ∧ Algebra.trace (ZMod p) F x = 0 := by
  rfl

@[simp]
lemma mem_traceZeroNonzero_iff {p : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {x : F} :
    x ∈ traceZeroNonzero p F ↔ x ≠ 0 ∧ Algebra.trace (ZMod p) F x = 0 := by
  rw [traceZeroNonzero_def, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]

/-- Exact cardinality `#(traceZeroNonzero p F) = p ^ (m - 1) - 1` (`main.tex:225`). -/
theorem card_traceZeroNonzero {p m : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (hF : Fintype.card F = p ^ m) :
    #(traceZeroNonzero p F) = p ^ (m - 1) - 1 := by
  let kerFin : Finset F := Finset.univ.filter fun x ↦ Algebra.trace (ZMod p) F x = 0
  have h0 : (0 : F) ∈ kerFin := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero _⟩
  have herase : kerFin.erase 0 = traceZeroNonzero p F := by
    ext x
    simp [kerFin]
  have hker : #kerFin = p ^ (m - 1) := by
    classical
    have hnat := FiniteField.natCard_ker_trace (K := ZMod p) (L := F)
    rw [finrank_zmod_of_card_pow F hF, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at hnat
    convert hnat using 2
    ext x
    simp [kerFin]
  rw [← herase, Finset.card_erase_of_mem h0, hker]

/-- `quadricNormIndices p F ω` bijects onto `traceZeroNonzero p F` via `i ↦ ω ^ i`, hence has
cardinality `p ^ (m - 1) - 1` (`main.tex:218`). -/
theorem card_quadricNormIndices {p m : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ω : F} (hω : IsPrimitiveElement ω) (hF : Fintype.card F = p ^ m) :
    #(quadricNormIndices p F ω) = p ^ (m - 1) - 1 := by
  classical
  rw [← card_traceZeroNonzero hF]
  refine Finset.card_bij (fun i _ ↦ ω ^ i) ?_ ?_ ?_
  · intro i hi
    rw [mem_quadricNormIndices_iff] at hi
    exact mem_traceZeroNonzero_iff.mpr ⟨pow_ne_zero i hω.ne_zero, hi.2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [mem_quadricNormIndices_iff] at hi₁ hi₂
    exact hω.pow_injOn_range (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁.1))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₂.1)) heq
  · intro x hx
    rw [mem_traceZeroNonzero_iff] at hx
    obtain ⟨i, hi, rfl⟩ := hω.pow_surj_lt hx.1
    exact ⟨i, mem_quadricNormIndices_iff.mpr ⟨hi, hx.2⟩, rfl⟩

/-- **Theorem `cycPDS`, part (ii)** (`\label{cycPDS}`, `main.tex:208-210, 215`):
`xSet p F E hE = ⋃_{i ∈ I} C_i^{|F| - 1, 2m}`. -/
theorem cycPDS_biUnion (p : ℕ) [Fact p.Prime] {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α) :
    xSet p F E hE =
      (quadricNormIndices p F (Algebra.norm F α)).biUnion
        (cyclotomicClass α (Fintype.card F - 1)) := by
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  ext x
  rw [mem_xSet_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hx0, htr⟩
    have hn0 : Algebra.norm F x ≠ 0 := (norm_eq_zero_iff hE x).not.mpr hx0
    obtain ⟨i, hi, hi_eq⟩ := hω.pow_surj_lt hn0
    refine ⟨i, mem_quadricNormIndices_iff.mpr ⟨hi, by rw [hi_eq]; exact htr⟩, ?_⟩
    exact (cycPDS_preimage hE hα i x).mpr ⟨hx0, hi_eq.symm⟩
  · rintro ⟨i, hi, hx⟩
    rw [mem_quadricNormIndices_iff] at hi
    obtain ⟨hx0, hnorm⟩ := (cycPDS_preimage hE hα i x).mp hx
    exact ⟨hx0, by rw [hnorm]; exact hi.2⟩

end CycPDS

/-! ### 2. Trace Hyperplane Singer Difference Set and Lemma `traceT` (`main.tex:220-232`) -/

section SingerDifferenceSet

/-- When `Fintype.card F = p ^ m` (`p` prime, `1 ≤ m`), `e = (p ^ m - 1) / (p - 1)` is positive. -/
theorem primeSubfieldIndex_pos {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    0 < (p ^ m - 1) / (p - 1) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hdvd : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have hlt : 1 < p ^ m := one_lt_pow₀ hp1 (by omega)
  exact Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd) (Nat.sub_pos_of_lt hp1)

/-- `e = (Fintype.card F - 1) / (p - 1)` is positive for any finite field `F` of characteristic
`p`. -/
theorem primeSubfieldIndex_pos_of_charP (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [CharP F p] :
    0 < (Fintype.card F - 1) / (p - 1) := by
  obtain ⟨m, hm, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  rw [hF]
  exact primeSubfieldIndex_pos hm

/-- The trace hyperplane Singer difference set `D ⊆ ZMod e` (`main.tex:225-226`), defined by
`D = {i : ZMod e | Algebra.trace (ZMod p) F (ω ^ i.val) = 0}`. -/
noncomputable def traceHyperplaneSingerDiffSet (p e : ℕ) [NeZero e] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) : Finset (ZMod e) :=
  Finset.univ.filter fun i ↦ Algebra.trace (ZMod p) F (ω ^ i.val) = 0

lemma traceHyperplaneSingerDiffSet_def (p e : ℕ) [NeZero e] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) :
    traceHyperplaneSingerDiffSet p e F ω =
      Finset.univ.filter fun i ↦ Algebra.trace (ZMod p) F (ω ^ i.val) = 0 := by
  rfl

@[simp]
lemma mem_traceHyperplaneSingerDiffSet_iff {p e : ℕ} [NeZero e] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} {i : ZMod e} :
    i ∈ traceHyperplaneSingerDiffSet p e F ω ↔ Algebra.trace (ZMod p) F (ω ^ i.val) = 0 := by
  rw [traceHyperplaneSingerDiffSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

private lemma card_filter_cyclotomic_partition (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] {ω : F} (hω : IsPrimitiveElement ω)
    {e : ℕ} [NeZero e] (he : e = (Fintype.card F - 1) / (p - 1)) (P : F → Prop) [DecidablePred P]
    (hscale : ∀ (u : ZMod p) (x : F), u ≠ 0 → (P (u • x) ↔ P x))
    (h0 : ¬ P 0) :
    ((Finset.univ : Finset (ZMod e)).filter fun j ↦ P (ω ^ j.val)).card * (p - 1) =
      ((Finset.univ : Finset F).filter P).card := by
  classical
  obtain ⟨m, _, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul : (p - 1) * e = Fintype.card F - 1 := by
    rw [he, hF]; exact Nat.mul_div_cancel' hdvd_pm
  have hdvd : e ∣ Fintype.card F - 1 := ⟨p - 1, by rw [← he_mul, mul_comm]⟩
  let D₀ : Finset (ZMod e) := Finset.univ.filter fun j ↦ P (ω ^ j.val)
  have hbi :
      D₀.biUnion (fun j ↦ cyclotomicClass ω e j.val) = Finset.univ.filter P := by
    ext x
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨j, hj, hx⟩
      rw [Finset.mem_filter] at hj
      have hc0 : cyclotomicClass ω e 0 = (Finset.primeSubfieldFinset F p).erase 0 := by
        rw [he]; exact cyclotomicClass_zero_eq_primeSubfield_erase_zero p hω
      rw [cyclotomicClass_eq_image_mul_zero, Finset.mem_image] at hx
      rcases hx with ⟨u, hu, rfl⟩
      rw [hc0, Finset.mem_erase, Finset.mem_primeSubfieldFinset_iff] at hu
      rcases hu.2 with ⟨c, rfl⟩
      have hc0' : c ≠ 0 := fun h ↦ hu.1 (by rw [h, map_zero])
      have hcast : ZMod.castHom dvd_rfl F c = algebraMap (ZMod p) F c :=
        congrFun (congrArg DFunLike.coe (algebraMap_zmod_eq_castHom p).symm) c
      rw [hcast, mul_comm, ← Algebra.smul_def]
      exact ⟨Finset.mem_univ _, (hscale c (ω ^ j.val) hc0').mpr hj.2⟩
    · rintro ⟨_, hx⟩
      have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      obtain ⟨k, hk, rfl⟩ := hω.pow_surj_lt hx0
      let j : ZMod e := (k % e : ℕ)
      have hj_val : j.val = k % e := by simp [j]
      have hpow_div : (ω ^ e) ^ (k / e) ∈ (Finset.primeSubfieldFinset F p).erase 0 := by
        rw [← cyclotomicClass_zero_eq_primeSubfield_erase_zero p hω, ← he, mem_cyclotomicClass_iff]
        exact ⟨k / e, by rw [pow_zero, one_mul]⟩
      rw [Finset.mem_erase, Finset.mem_primeSubfieldFinset_iff] at hpow_div
      rcases hpow_div.2 with ⟨c, hc⟩
      have hc0' : c ≠ 0 := fun h ↦ hpow_div.1 (by rw [← hc, h, map_zero])
      have hcast : ZMod.castHom dvd_rfl F c = algebraMap (ZMod p) F c :=
        congrFun (congrArg DFunLike.coe (algebraMap_zmod_eq_castHom p).symm) c
      have hpow_eq : ω ^ k = c • ω ^ j.val := by
        conv_lhs => rw [← Nat.div_add_mod k e]
        rw [pow_add, pow_mul, ← hc, hcast, Algebra.smul_def, hj_val]
      rw [hpow_eq, hscale c (ω ^ j.val) hc0'] at hx
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩
      exact (mem_cyclotomicClass_iff_mod_eq hω hdvd j.val _).mpr
        ⟨k, hk, by rw [hj_val, Nat.mod_mod], rfl⟩
  rw [← hbi, Finset.card_biUnion]
  · have hcongr : ∑ j ∈ D₀, #(cyclotomicClass ω e j.val) = ∑ _j ∈ D₀, (p - 1) :=
      Finset.sum_congr rfl fun j _ ↦
        card_cyclotomicClass_prime_sub p hω hF (by rw [he, hF]) j.val
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  · intro j₁ _ j₂ _ hne
    exact pairwiseDisjoint_cyclotomicClass hω hdvd
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt j₁)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt j₂)))
      (fun h ↦ hne (ZMod.val_injective e h))

/-- **Lemma `traceT`, part (i)** (`\label{traceT}`, `main.tex:228-229`):
`T = {x ∈ F \ {0} | Tr(x) = 0}` is the disjoint union of the `p - 1`-element cosets
`cyclotomicClass ω e j.val` (`= ω^j ⟨ω^e⟩`) over `j ∈ D`. -/
theorem traceT_eq_biUnion (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] {ω : F} (hω : IsPrimitiveElement ω)
    {e : ℕ} [NeZero e] (he : e = (Fintype.card F - 1) / (p - 1)) :
    traceZeroNonzero p F =
      (traceHyperplaneSingerDiffSet p e F ω).biUnion fun j ↦ cyclotomicClass ω e j.val := by
  classical
  obtain ⟨m, _, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have hdvd : e ∣ Fintype.card F - 1 := by
    refine ⟨p - 1, ?_⟩
    rw [he, hF, mul_comm]
    exact (Nat.mul_div_cancel' hdvd_pm).symm
  ext x
  rw [mem_traceZeroNonzero_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hx0, htr⟩
    obtain ⟨k, hk, rfl⟩ := hω.pow_surj_lt hx0
    let j : ZMod e := (k : ZMod e)
    have hj_val : j.val = k % e := by simp [j]
    have htr_j : Algebra.trace (ZMod p) F (ω ^ j.val) = 0 := by
      rwa [hj_val, ← trace_pow_mod_eq_zero_iff p hω he k]
    refine ⟨j, mem_traceHyperplaneSingerDiffSet_iff.mpr htr_j, ?_⟩
    exact (mem_cyclotomicClass_iff_mod_eq hω hdvd j.val _).mpr
      ⟨k, hk, by rw [hj_val, Nat.mod_mod], rfl⟩
  · rintro ⟨j, hj, hx⟩
    rw [mem_traceHyperplaneSingerDiffSet_iff] at hj
    have hx0 : x ≠ 0 := fun h ↦ zero_notMem_cyclotomicClass hω.ne_zero e j.val (h ▸ hx)
    obtain ⟨k, _, hmod, rfl⟩ := (mem_cyclotomicClass_iff_mod_eq hω hdvd j.val x).mp hx
    refine ⟨hx0, ?_⟩
    rw [trace_pow_mod_eq_zero_iff p hω he k, hmod, ← trace_pow_mod_eq_zero_iff p hω he j.val]
    exact hj

/-- **Lemma `traceT`, part (ii)** (`\label{traceT}`, `main.tex:230-231`):
`quadricNormIndices p F ω = ⋃_{j ∈ D} {j + t * e | 0 ≤ t < p - 1}`. -/
theorem quadricNormIndices_eq_biUnion (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] {ω : F} (hω : IsPrimitiveElement ω)
    {e : ℕ} [NeZero e] (he : e = (Fintype.card F - 1) / (p - 1)) :
    quadricNormIndices p F ω =
      (traceHyperplaneSingerDiffSet p e F ω).biUnion fun j ↦
        (Finset.range (p - 1)).image fun t ↦ j.val + t * e := by
  classical
  obtain ⟨m, _, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul : (p - 1) * e = Fintype.card F - 1 := by
    rw [he, hF]; exact Nat.mul_div_cancel' hdvd_pm
  ext i
  rw [mem_quadricNormIndices_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hi, htr⟩
    let j : ZMod e := (i : ZMod e)
    have hj_val : j.val = i % e := by simp [j]
    have htr_j : Algebra.trace (ZMod p) F (ω ^ j.val) = 0 := by
      rwa [hj_val, ← trace_pow_mod_eq_zero_iff p hω he i]
    have ht_lt : i / e < p - 1 := by
      apply Nat.div_lt_of_lt_mul
      rwa [mul_comm, he_mul]
    refine ⟨j, mem_traceHyperplaneSingerDiffSet_iff.mpr htr_j,
      Finset.mem_image.mpr ⟨i / e, Finset.mem_range.mpr ht_lt, ?_⟩⟩
    rw [hj_val, mul_comm (i / e) e, Nat.mod_add_div i e]
  · rintro ⟨j, hj, hi⟩
    rw [mem_traceHyperplaneSingerDiffSet_iff] at hj
    rw [Finset.mem_image] at hi
    rcases hi with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    have hlt_card : j.val + t * e < Fintype.card F - 1 := by
      have h1 : t + 1 ≤ p - 1 := ht
      have hstep : e + t * e ≤ (p - 1) * e := by
        simpa [add_mul, one_mul, add_comm] using Nat.mul_le_mul_right e h1
      exact lt_of_lt_of_le (Nat.add_lt_add_right (ZMod.val_lt j) _) (hstep.trans_eq he_mul)
    refine ⟨hlt_card, ?_⟩
    rw [trace_pow_mod_eq_zero_iff p hω he (j.val + t * e), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (ZMod.val_lt j)]
    exact hj

/-- Cardinality of `traceHyperplaneSingerDiffSet p e F ω` is `(p ^ (m - 1) - 1) / (p - 1)`. -/
theorem card_traceHyperplaneSingerDiffSet (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] {ω : F} (hω : IsPrimitiveElement ω)
    {m e : ℕ} [NeZero e] (hF : Fintype.card F = p ^ m) (he : e = (p ^ m - 1) / (p - 1)) :
    #(traceHyperplaneSingerDiffSet p e F ω) = (p ^ (m - 1) - 1) / (p - 1) := by
  classical
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have he' : e = (Fintype.card F - 1) / (p - 1) := by rw [he, hF]
  have hmul := card_filter_cyclotomic_partition p hω he'
    (fun x ↦ x ≠ 0 ∧ Algebra.trace (ZMod p) F x = 0)
    (fun u x hu ↦ by
      have hu' : algebraMap (ZMod p) F u ≠ 0 := by
        intro h0
        exact hu ((algebraMap (ZMod p) F).injective (by simpa using h0))
      rw [Algebra.smul_def, mul_ne_zero_iff, and_iff_right hu', ← Algebra.smul_def,
        LinearMap.map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hu])
    (by simp)
  have hcard_T : ((Finset.univ : Finset F).filter
      (fun x ↦ x ≠ 0 ∧ Algebra.trace (ZMod p) F x = 0)).card = p ^ (m - 1) - 1 := by
    rw [← card_traceZeroNonzero hF]
    congr 1
  have hD_eq : ((Finset.univ : Finset (ZMod e)).filter fun j ↦
      ω ^ j.val ≠ 0 ∧ Algebra.trace (ZMod p) F (ω ^ j.val) = 0) =
      traceHyperplaneSingerDiffSet p e F ω := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_traceHyperplaneSingerDiffSet_iff]
    exact and_iff_right (pow_ne_zero j.val hω.ne_zero)
  rw [hD_eq, hcard_T] at hmul
  exact (Nat.div_eq_of_eq_mul_left hp_sub_pos hmul.symm).symm

private lemma trace_pair_linearMap_surjective (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] {ω : F} (hω : IsPrimitiveElement ω)
    {e : ℕ} [NeZero e] (he : e = (Fintype.card F - 1) / (p - 1))
    {d : ZMod e} (hd : d ≠ 0) :
    Function.Surjective
      ((Algebra.trace (ZMod p) F).prod
        ((Algebra.trace (ZMod p) F).comp (LinearMap.mulLeft (ZMod p) (ω ^ d.val)))) := by
  classical
  obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := ZMod p) (L := F) 1
  by_cases hker : ∃ z : F, Algebra.trace (ZMod p) F z = 0 ∧
      Algebra.trace (ZMod p) F (ω ^ d.val * z) ≠ 0
  · rcases hker with ⟨z, hz0, hz1⟩
    intro ab
    let t := Algebra.trace (ZMod p) F (ω ^ d.val * x₀)
    let c := Algebra.trace (ZMod p) F (ω ^ d.val * z)
    refine ⟨ab.1 • x₀ + ((ab.2 - ab.1 * t) * c⁻¹) • z, ?_⟩
    ext
    · simp [hx₀, hz0]
    · simp only [LinearMap.prod_apply, map_add, map_smul]
      change ab.1 * t + (ab.2 - ab.1 * t) * c⁻¹ * c = ab.2
      rw [mul_assoc, inv_mul_cancel₀ hz1, mul_one]
      ring
  · exfalso
    push Not at hker
    let t := Algebra.trace (ZMod p) F (ω ^ d.val * x₀)
    have hforall : ∀ x : F,
        @Algebra.trace (ZMod p) F _ _ (ZMod.algebra F p)
          ((ω ^ d.val - algebraMap (ZMod p) F t) * x) = 0 := by
      intro x
      rw [← trace_zmod_eq_zmodAlgebra p]
      let z := x - (Algebra.trace (ZMod p) F x) • x₀
      have hz0 : Algebra.trace (ZMod p) F z = 0 := by
        simp [z, hx₀]
      have hzw := hker z hz0
      have hrewrite :
          ω ^ d.val * z = ω ^ d.val * x - (Algebra.trace (ZMod p) F x) • (ω ^ d.val * x₀) := by
        simp [z, mul_sub, Algebra.mul_smul_comm]
      rw [hrewrite, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hzw
      change Algebra.trace (ZMod p) F (ω ^ d.val * x) =
          Algebra.trace (ZMod p) F x * t at hzw
      rw [sub_mul, map_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.map_smul, smul_eq_mul, hzw, mul_comm t, sub_self]
    have hzero := FiniteField.eq_zero_of_forall_trace_mul_eq_zero p hforall
    have hω_mem : ω ^ d.val ∈ (Finset.primeSubfieldFinset F p).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_primeSubfieldFinset_iff]
      refine ⟨pow_ne_zero d.val hω.ne_zero, ⟨t, ?_⟩⟩
      have hcast := algebraMap_zmod_eq_castHom p (R := F)
      have hsub : ω ^ d.val = algebraMap (ZMod p) F t := sub_eq_zero.mp hzero
      rw [hsub]
      exact (congrFun (congrArg DFunLike.coe hcast) t).symm
    rw [← cyclotomicClass_zero_eq_primeSubfield_erase_zero p hω, ← he] at hω_mem
    obtain ⟨mF, _, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
    have hdvd_pm : p - 1 ∣ p ^ mF - 1 := by
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 mF
    have he_mul : (p - 1) * e = Fintype.card F - 1 := by
      rw [he, hF]; exact Nat.mul_div_cancel' hdvd_pm
    have hdvd : e ∣ Fintype.card F - 1 := ⟨p - 1, by rw [← he_mul, mul_comm]⟩
    obtain ⟨m, hm, hmod0, hpow_eq⟩ := (mem_cyclotomicClass_iff_mod_eq hω hdvd 0 _).mp hω_mem
    have hd_lt : d.val < Fintype.card F - 1 := by
      have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
      have he_le : e ≤ Fintype.card F - 1 := by
        rw [← he_mul]; exact Nat.le_mul_of_pos_left e hp1
      exact lt_of_lt_of_le (ZMod.val_lt d) he_le
    have hdm : d.val = m := hω.pow_injOn_range
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hd_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hm)) hpow_eq
    rw [← hdm, Nat.zero_mod, Nat.mod_eq_of_lt (ZMod.val_lt d)] at hmod0
    exact hd (ZMod.val_injective e (by simpa using hmod0))

/-- **Hyperplane Singer Difference Set (`main.tex:225-226`)**:
`traceHyperplaneSingerDiffSet p e F ω` is an
`((p^m - 1) / (p - 1), (p^(m-1) - 1) / (p - 1), (p^(m-2) - 1) / (p - 1))`
Singer difference set in `(ZMod e, +)`. -/
theorem isDifferenceSet_traceHyperplaneSingerDiffSet (p : ℕ) [hp : Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    {ω : F} (hω : IsPrimitiveElement ω) {m e : ℕ} [NeZero e]
    (hF : Fintype.card F = p ^ m) (he : e = (p ^ m - 1) / (p - 1)) :
    (traceHyperplaneSingerDiffSet p e F ω).IsDifferenceSet
      e ((p ^ (m - 1) - 1) / (p - 1)) ((p ^ (m - 2) - 1) / (p - 1)) := by
  classical
  rw [Finset.isDifferenceSet_iff]
  refine ⟨ZMod.card e, card_traceHyperplaneSingerDiffSet p hω hF he, fun d hd ↦ ?_⟩
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exfalso
        have h1 : Fintype.card F = 1 := by simpa using hF
        exact Fintype.one_lt_card.ne h1.symm
      · exact hpos
    have hm_eq : m = 1 := by omega
    have he1 : e = 1 := by
      rw [he, hm_eq, pow_one, Nat.div_self (Nat.sub_pos_of_lt hp.out.one_lt)]
    subst he1
    exact hd (Subsingleton.elim d 0)
  have he' : e = (Fintype.card F - 1) / (p - 1) := by rw [he, hF]
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  let L : F →ₗ[ZMod p] ZMod p × ZMod p :=
    (Algebra.trace (ZMod p) F).prod
      ((Algebra.trace (ZMod p) F).comp (LinearMap.mulLeft (ZMod p) (ω ^ d.val)))
  have hsurj : Function.Surjective L := trace_pair_linearMap_surjective p hω he' hd
  have hrank : Module.finrank (ZMod p) (LinearMap.ker L) = m - 2 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_self, finrank_zmod_of_card_pow F hF] at hsum
    omega
  have hker_card : Nat.card (LinearMap.ker L) = p ^ (m - 2) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker L), Nat.card_zmod, hrank]
  let P : F → Prop := fun x ↦ x ≠ 0 ∧ Algebra.trace (ZMod p) F x = 0 ∧
    Algebra.trace (ZMod p) F (ω ^ d.val * x) = 0
  have hcard_P : ((Finset.univ : Finset F).filter P).card = p ^ (m - 2) - 1 := by
    let kerFin : Finset F := Finset.univ.filter fun x ↦ L x = 0
    have h0 : (0 : F) ∈ kerFin := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, map_zero _⟩
    have herase : kerFin.erase 0 = Finset.univ.filter P := by
      ext x
      simp [kerFin, P, L, Prod.ext_iff]
    have hkerFin : #kerFin = p ^ (m - 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hker_card
      convert hker_card using 2
      ext x
      simp [kerFin]
    rw [← herase, Finset.card_erase_of_mem h0, hkerFin]
  have hmul := card_filter_cyclotomic_partition p hω he' P
    (fun u x hu ↦ by
      have hu' : algebraMap (ZMod p) F u ≠ 0 := by
        intro h0
        exact hu ((algebraMap (ZMod p) F).injective (by simpa using h0))
      have h1 : (u • x ≠ 0) ↔ (x ≠ 0) := by
        rw [Algebra.smul_def, mul_ne_zero_iff, and_iff_right hu']
      have h2 : (Algebra.trace (ZMod p) F (u • x) = 0) ↔ Algebra.trace (ZMod p) F x = 0 := by
        rw [LinearMap.map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hu]
      have h3 : (Algebra.trace (ZMod p) F (ω ^ d.val * (u • x)) = 0) ↔
          Algebra.trace (ZMod p) F (ω ^ d.val * x) = 0 := by
        rw [Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hu]
      exact and_congr h1 (and_congr h2 h3))
    (by simp [P])
  rw [hcard_P] at hmul
  have hD₀_card : ((Finset.univ : Finset (ZMod e)).filter fun j ↦ P (ω ^ j.val)).card =
      (p ^ (m - 2) - 1) / (p - 1) :=
    (Nat.div_eq_of_eq_mul_left hp_sub_pos hmul.symm).symm
  rw [← hD₀_card]
  refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product, mem_traceHyperplaneSingerDiffSet_iff,
      mem_traceHyperplaneSingerDiffSet_iff] at hq
    rcases hq with ⟨⟨hq1, hq2⟩, hsub⟩
    have hq1_eq : q.1 = d + q.2 := eq_add_of_sub_eq hsub
    rw [hq1_eq, ZMod.val_add, ← trace_pow_mod_eq_zero_iff p hω he' (d.val + q.2.val),
      pow_add] at hq1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero _ hω.ne_zero, hq2, hq1⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_filter] at hq₁ hq₂
    ext
    · rw [eq_add_of_sub_eq hq₁.2, eq_add_of_sub_eq hq₂.2, heq]
    · exact heq
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨(d + j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
      add_sub_cancel_right d j⟩, rfl⟩
    · rw [mem_traceHyperplaneSingerDiffSet_iff, ZMod.val_add,
        ← trace_pow_mod_eq_zero_iff p hω he' (d.val + j.val), pow_add]
      exact hj.2.2.2
    · exact mem_traceHyperplaneSingerDiffSet_iff.mpr hj.2.2.1

end SingerDifferenceSet

/-! ### 3. Theorem `PDSthm` and Shifted Quadric PDSs `X_k` (`main.tex:239-259`, `277`) -/

section CyclotomicUnionAndShiftedPDS

/-- The cyclotomic union `⋃_{j ∈ D} C_j^{e, 2m}` of `main.tex:243`, expressed via
`e = (Fintype.card F - 1) / (p - 1)` and trace-zero indices `j < e` for `ω = Algebra.norm F α`. -/
noncomputable def cyclotomicUnionPDS (p : ℕ) (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    (α : E) : Finset E :=
  let e := (Fintype.card F - 1) / (p - 1)
  ((Finset.range e).filter fun j ↦
    Algebra.trace (ZMod p) F (Algebra.norm F α ^ j) = 0).biUnion (cyclotomicClass α e)

lemma cyclotomicUnionPDS_def (p : ℕ) (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E] (α : E) :
    cyclotomicUnionPDS p F E α =
      ((Finset.range ((Fintype.card F - 1) / (p - 1))).filter fun j ↦
        Algebra.trace (ZMod p) F (Algebra.norm F α ^ j) = 0).biUnion
          (cyclotomicClass α ((Fintype.card F - 1) / (p - 1))) := by
  rfl

/-- `cyclotomicUnionPDS` equals `⋃_{j ∈ D} C_j^{e, 2m}` over the Singer difference set
`D = traceHyperplaneSingerDiffSet p e F (Algebra.norm F α)` (`main.tex:243`). -/
theorem cyclotomicUnionPDS_eq_biUnion (p : ℕ) {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    {e : ℕ} [NeZero e] (he : e = (Fintype.card F - 1) / (p - 1)) (α : E) :
    cyclotomicUnionPDS p F E α =
      (traceHyperplaneSingerDiffSet p e F (Algebra.norm F α)).biUnion
        fun j ↦ cyclotomicClass α e j.val := by
  classical
  rw [cyclotomicUnionPDS_def, ← he]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    mem_traceHyperplaneSingerDiffSet_iff]
  constructor
  · rintro ⟨j, ⟨hj, htr⟩, hx⟩
    let jz : ZMod e := (j : ZMod e)
    have hjz : jz.val = j := by simp [jz, Nat.mod_eq_of_lt hj]
    exact ⟨jz, by rwa [hjz], by rwa [hjz]⟩
  · rintro ⟨jz, htr, hx⟩
    exact ⟨jz.val, ⟨ZMod.val_lt jz, htr⟩, hx⟩

/-- **Theorem `PDSthm`, part (ii)** (`\label{PDSthm}`, `main.tex:245`):
`xSet p F E hE = cyclotomicUnionPDS p F E α`. -/
theorem xSet_eq_cyclotomicUnionPDS (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p] [Algebra (ZMod p) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α) :
    xSet p F E hE = cyclotomicUnionPDS p F E α := by
  classical
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  have he_pos : 0 < (Fintype.card F - 1) / (p - 1) := primeSubfieldIndex_pos_of_charP p (F := F)
  have : NeZero ((Fintype.card F - 1) / (p - 1)) := ⟨he_pos.ne'⟩
  set e := (Fintype.card F - 1) / (p - 1)
  obtain ⟨m, _, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul : (p - 1) * e = Fintype.card F - 1 := by
    dsimp only [e]; rw [hF]; exact Nat.mul_div_cancel' hdvd_pm
  have hee' : e ∣ Fintype.card F - 1 := ⟨p - 1, by rw [← he_mul, mul_comm]⟩
  have hdvd_E : Fintype.card F - 1 ∣ Fintype.card E - 1 := by
    refine ⟨Fintype.card F + 1, ?_⟩
    rw [hE]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq2 : 1 ≤ Fintype.card F ^ 2 := one_le_pow₀ hq
    zify [hq, hq2]
    ring
  have hquot : (Fintype.card F - 1) / e = p - 1 :=
    Nat.div_eq_of_eq_mul_left he_pos he_mul.symm
  rw [cycPDS_biUnion p hE hα, quadricNormIndices_eq_biUnion p hω (e := e) rfl,
    cyclotomicUnionPDS_eq_biUnion p (e := e) rfl α]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨j, hj, t, ht, rfl⟩, hx⟩
    refine ⟨j, hj, ?_⟩
    rw [cyclotomicClass_sub_union hα he_pos hee' hdvd_E j.val, hquot]
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, hx⟩
  · rintro ⟨j, hj, hx⟩
    rw [cyclotomicClass_sub_union hα he_pos hee' hdvd_E j.val, hquot, Finset.mem_biUnion] at hx
    rcases hx with ⟨t, ht, hx⟩
    rw [Finset.mem_range] at ht
    exact ⟨j.val + t * e, ⟨j, hj, t, ht, rfl⟩, hx⟩

/-- **Theorem `PDSthm`, part (i)** (`\label{PDSthm}`, `main.tex:239-244`):
`cyclotomicUnionPDS p F E α` (`= ⋃_{j ∈ D} C_j^{e, 2m}`) is a Type II regular PDS with
parameters `(p^(2m), p^(2m-1) - p^(m-1)(p-1) - 1, p^(2m-2) - p^(m-1)(p-1) - 2, p^(2m-2) - p^(m-1))`.
-/
theorem cyclotomicUnionPDS_isTypeIIPDS {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p] [Algebra (ZMod p) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) :
    (cyclotomicUnionPDS p F E α).IsTypeIIPDS
      (p ^ (2 * m))
      (p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1)
      (p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) - 2)
      (p ^ (2 * m - 2) - p ^ (m - 1)) := by
  rw [← xSet_eq_cyclotomicUnionPDS p hE hα]
  exact xSet_isTypeIIPDS hp hm hF hE

/-- The shifted quadric PDS `X_k = ⋃_{j ∈ (-k) + D} C_j^{e, 2m}` of Corollary `X_k`
(`main.tex:251-259`). -/
noncomputable def shiftedQuadricPDS (p : ℕ) (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    (α : E) (k : ℕ) : Finset E :=
  let e := (Fintype.card F - 1) / (p - 1)
  ((Finset.range e).filter fun j ↦
    Algebra.trace (ZMod p) F (Algebra.norm F α ^ (k + j)) = 0).biUnion (cyclotomicClass α e)

lemma shiftedQuadricPDS_def (p : ℕ) (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E]
    (α : E) (k : ℕ) :
    shiftedQuadricPDS p F E α k =
      ((Finset.range ((Fintype.card F - 1) / (p - 1))).filter fun j ↦
        Algebra.trace (ZMod p) F (Algebra.norm F α ^ (k + j)) = 0).biUnion
          (cyclotomicClass α ((Fintype.card F - 1) / (p - 1))) := by
  rfl

@[simp]
lemma shiftedQuadricPDS_zero (p : ℕ) (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) F] [Algebra F E] (α : E) :
    shiftedQuadricPDS p F E α 0 = cyclotomicUnionPDS p F E α := by
  ext x
  simp [shiftedQuadricPDS_def, cyclotomicUnionPDS_def]

/-- `shiftedQuadricPDS p F E α k` equals `⋃_{j ∈ (-k) + D} C_j^{e, 2m}` (`main.tex:252`). -/
theorem shiftedQuadricPDS_eq_biUnion_neg_add (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p] [Algebra (ZMod p) F]
    [Algebra F E] (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) {e : ℕ} [NeZero e]
    (he : e = (Fintype.card F - 1) / (p - 1)) (k : ℕ) :
    shiftedQuadricPDS p F E α k =
      ((traceHyperplaneSingerDiffSet p e F (Algebra.norm F α)).image
        fun i ↦ -(k : ZMod e) + i).biUnion fun j ↦ cyclotomicClass α e j.val := by
  classical
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  rw [shiftedQuadricPDS_def, ← he]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    mem_traceHyperplaneSingerDiffSet_iff]
  constructor
  · rintro ⟨j, ⟨hj, htr⟩, hx⟩
    let jz : ZMod e := (j : ZMod e)
    have hjz : jz.val = j := by simp [jz, Nat.mod_eq_of_lt hj]
    refine ⟨jz, ⟨(k : ZMod e) + jz, ?_, by ring⟩, by rwa [hjz]⟩
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod, hjz,
      ← trace_pow_mod_eq_zero_iff p hω he (k + j)]
    exact htr
  · rintro ⟨jz, ⟨i, htr, hij⟩, hx⟩
    refine ⟨jz.val, ⟨ZMod.val_lt jz, ?_⟩, hx⟩
    have hi_eq : i = (k : ZMod e) + jz := eq_add_of_neg_add_eq hij
    rw [trace_pow_mod_eq_zero_iff p hω he (k + jz.val)]
    have hmod_eq : ((k + jz.val) % e) = i.val := by
      rw [hi_eq, ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
    rwa [hmod_eq]

/-- `shiftedQuadricPDS p F E α k` equals `(α ^ k)⁻¹ • xSet p F E hE` (`main.tex:257`). -/
theorem shiftedQuadricPDS_eq_image (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p] [Algebra (ZMod p) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α)
    (k : ℕ) :
    shiftedQuadricPDS p F E α k = (xSet p F E hE).image ((α ^ k)⁻¹ * ·) := by
  classical
  have hω : IsPrimitiveElement (Algebra.norm F α) := isPrimitiveElement_norm hE hα
  have he_pos : 0 < (Fintype.card F - 1) / (p - 1) := primeSubfieldIndex_pos_of_charP p (F := F)
  have : NeZero ((Fintype.card F - 1) / (p - 1)) := ⟨he_pos.ne'⟩
  set e := (Fintype.card F - 1) / (p - 1)
  obtain ⟨m, _, hF⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul : (p - 1) * e = Fintype.card F - 1 := by
    dsimp only [e]; rw [hF]; exact Nat.mul_div_cancel' hdvd_pm
  have hdvd_F : e ∣ Fintype.card F - 1 := ⟨p - 1, by rw [← he_mul, mul_comm]⟩
  have hdvd_E : e ∣ Fintype.card E - 1 := hdvd_F.trans <| by
    refine ⟨Fintype.card F + 1, ?_⟩
    rw [hE]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq2 : 1 ≤ Fintype.card F ^ 2 := one_le_pow₀ hq
    zify [hq, hq2]
    ring
  rw [xSet_eq_cyclotomicUnionPDS p hE hα, cyclotomicUnionPDS_def, shiftedQuadricPDS_def]
  change _ =
    (((Finset.range e).filter fun j ↦
      Algebra.trace (ZMod p) F (Algebra.norm F α ^ j) = 0).biUnion
        (cyclotomicClass α e)).image ((α ^ k)⁻¹ * ·)
  rw [Finset.biUnion_image]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, htr⟩, hx⟩
    let i : ℕ := (k + j) % e
    refine ⟨i, ⟨Nat.mod_lt _ he_pos, ?_⟩, ?_⟩
    · rwa [← trace_pow_mod_eq_zero_iff p hω rfl (k + j)]
    · rw [cyclotomicClass_image_inv_pow hα.ne_zero hdvd_E he_pos i k]
      have hmod : i + k * (e - 1) ≡ j [MOD e] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        have he1 : ((e - 1 : ℕ) : ZMod e) = -1 := by
          rw [Nat.cast_sub he_pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
        have hi_z : (i : ZMod e) = (k : ZMod e) + (j : ZMod e) := by
          simp [i, ZMod.natCast_mod]
        push_cast
        rw [hi_z, he1]
        ring
      rwa [cyclotomicClass_eq_of_modEq hα.ne_zero hdvd_E hmod]
  · rintro ⟨i, ⟨hi, htr⟩, hx⟩
    rw [cyclotomicClass_image_inv_pow hα.ne_zero hdvd_E he_pos i k] at hx
    let j : ℕ := (i + k * (e - 1)) % e
    refine ⟨j, ⟨Nat.mod_lt _ he_pos, ?_⟩, ?_⟩
    · have hmod_kj : k + j ≡ i [MOD e] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        have he1 : ((e - 1 : ℕ) : ZMod e) = -1 := by
          rw [Nat.cast_sub he_pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
        have hj_z : (j : ZMod e) = (i : ZMod e) + (k : ZMod e) * (-1 : ZMod e) := by
          simp [j, ZMod.natCast_mod, he1]
        push_cast
        rw [hj_z]
        ring
      rw [trace_pow_mod_eq_zero_iff p hω rfl (k + j), hmod_kj, Nat.mod_eq_of_lt hi]
      exact htr
    · rwa [cyclotomicClass_eq_of_modEq hα.ne_zero hdvd_E (Nat.mod_modEq _ e)]

/-- **Corollary `X_k`** (`\label{X_k}`, `main.tex:251-259`):
for every `k : ℕ`, `shiftedQuadricPDS p F E α k` is a Type II regular PDS in `(E, +)` with the
same parameters as `xSet`. -/
theorem shiftedQuadricPDS_isTypeIIPDS {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p] [Algebra (ZMod p) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) (k : ℕ) :
    (shiftedQuadricPDS p F E α k).IsTypeIIPDS
      (p ^ (2 * m))
      (p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1)
      (p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) - 2)
      (p ^ (2 * m - 2) - p ^ (m - 1)) := by
  have hk0 : α ^ k ≠ 0 := pow_ne_zero k hα.ne_zero
  let eMul : E ≃+ E :=
    { toFun := ((α ^ k)⁻¹ * ·)
      invFun := (α ^ k * ·)
      left_inv := fun x ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
      right_inv := fun x ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
      map_add' := fun x y ↦ mul_add _ x y }
  have himg : (xSet p F E hE).map eMul.toEmbedding = shiftedQuadricPDS p F E α k := by
    rw [Finset.map_eq_image, shiftedQuadricPDS_eq_image p hE hα k]
    rfl
  rw [← himg, AddEquiv.isTypeIIPDS_map_iff]
  exact xSet_isTypeIIPDS hp hm hF hE

/-- Nonprincipal character values of `shiftedQuadricPDS p F E α k` (`main.tex:277, 367-374`):
for every `ψ ≠ 0`, `ψ.charSum (X_k)` is either `p ^ (m - 1) - 1` or `-((p - 1) * p ^ (m - 1) + 1)`.
-/
theorem charSum_shiftedQuadricPDS_mem {p m : ℕ} [hpFact : Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p] [Algebra (ZMod p) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) (k : ℕ) {ψ : AddChar E ℂ} (hψ : ψ ≠ 0) :
    ψ.charSum (shiftedQuadricPDS p F E α k) = (p : ℂ) ^ (m - 1) - 1 ∨
      ψ.charSum (shiftedQuadricPDS p F E α k) = -(((p : ℂ) - 1) * (p : ℂ) ^ (m - 1) + 1) := by
  have hPDS : (shiftedQuadricPDS p F E α k).IsRegularPDS
      (p ^ (2 * m))
      (p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1)
      (p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) - 2)
      (p ^ (2 * m - 2) - p ^ (m - 1)) :=
    (shiftedQuadricPDS_isTypeIIPDS hp hm hF hE hα k).1
  have hp1 : 1 ≤ p := hpFact.out.one_lt.le
  have hp2 : 2 ≤ p := hpFact.out.two_le
  have hpm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp1
  have hmul1 : p ^ (2 * m - 1) = p ^ (m - 1) * p ^ m := by rw [← pow_add]; congr 1; omega
  have hmul2 : p ^ (2 * m - 2) = p ^ (m - 1) * p ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have hk_pos : 0 < p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1 := by
    have hpm_sq : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp1 hm
    have hp_sq : p - 1 + 2 ≤ p ^ 2 := by nlinarith [Nat.sub_add_cancel hp1]
    have h1 : p ^ (m - 1) * (p - 1 + 2) ≤ p ^ (m - 1) * p ^ 2 := Nat.mul_le_mul_left _ hp_sq
    have h2 : p ^ (m - 1) * p ^ 2 ≤ p ^ (m - 1) * p ^ m := Nat.mul_le_mul_left _ hpm_sq
    have hlt : p ^ (m - 1) * (p - 1) + 1 < p ^ (2 * m - 1) := by
      rw [hmul1]
      nlinarith
    omega
  have hval := hPDS.charSum_eq_real_sqrt hk_pos hψ
  set kX := p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) - 1
  set lX := p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) - 2
  set mX := p ^ (2 * m - 2) - p ^ (m - 1)
  have hlX_le : p ^ (m - 1) * (p - 1) + 2 ≤ p ^ (2 * m - 2) := by
    have hpm_ge : p ≤ p ^ (m - 1) :=
      (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp1 (by omega))
    have h2m1 : 2 ≤ p ^ (m - 1) := hp2.trans hpm_ge
    rw [hmul2]
    nlinarith [Nat.sub_add_cancel hp1]
  have hmX_le : p ^ (m - 1) ≤ p ^ (2 * m - 2) := hmul2 ▸ Nat.le_mul_of_pos_right _ hpm1
  have hlX_Z : (lX : ℤ) = (p : ℤ) ^ (2 * m - 2) - (p : ℤ) ^ (m - 1) * ((p : ℤ) - 1) - 2 := by
    dsimp only [lX]
    zify [show p ^ (m - 1) * (p - 1) ≤ p ^ (2 * m - 2) by omega,
      show 2 ≤ p ^ (2 * m - 2) - p ^ (m - 1) * (p - 1) by omega, hp1]
  have hmX_Z : (mX : ℤ) = (p : ℤ) ^ (2 * m - 2) - (p : ℤ) ^ (m - 1) := by
    dsimp only [mX]; zify [hmX_le]
  have hkX_Z : (kX : ℤ) = (p : ℤ) ^ (2 * m - 1) - (p : ℤ) ^ (m - 1) * ((p : ℤ) - 1) - 1 := by
    dsimp only [kX]
    zify [show p ^ (m - 1) * (p - 1) ≤ p ^ (2 * m - 1) by omega,
      show 1 ≤ p ^ (2 * m - 1) - p ^ (m - 1) * (p - 1) by omega, hp1]
  have hdisc : Finset.pdsDiscriminant kX lX mX = ((p : ℤ) ^ m) ^ 2 := by
    rw [Finset.pdsDiscriminant_def, hkX_Z, hlX_Z, hmX_Z]
    have hpow1 : (p : ℤ) ^ (2 * m - 1) = (p : ℤ) ^ (m - 1) * (p : ℤ) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpow3 : (p : ℤ) ^ (2 * m - 2) = (p : ℤ) ^ (m - 1) * (p : ℤ) ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow1, hpow2, hpow3]
    ring
  have hsqrt : Real.sqrt (Finset.pdsDiscriminant kX lX mX : ℝ) = (p : ℝ) ^ m := by
    rw [hdisc]
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hpm_C : (p : ℂ) ^ m = (p : ℂ) * (p : ℂ) ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hl_m_C : ((lX : ℂ) - mX) = -((p : ℂ) - 2) * (p : ℂ) ^ (m - 1) - 2 := by
    have h1 := congrArg (Int.cast (R := ℂ)) (congrArg₂ (· - ·) hlX_Z hmX_Z)
    push_cast at h1
    rw [h1]
    ring
  rcases hval with hpos | hneg
  · left
    rw [hpos, hsqrt]
    push_cast
    rw [hl_m_C, hpm_C]
    ring
  · right
    rw [hneg, hsqrt]
    push_cast
    rw [hl_m_C, hpm_C]
    ring

/-- Character sum of `ψ ≠ 0` over `(univ.erase 0) \ X_k` equals `-1 - ψ.charSum X_k`
(`main.tex:376`). -/
theorem charSum_erase_zero_sdiff_shiftedQuadricPDS (p : ℕ) [hp : Fact p.Prime] {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p]
    [Algebra (ZMod p) F] [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) {α : E} (hα : IsPrimitiveElement α)
    (k : ℕ) {ψ : AddChar E ℂ} (hψ : ψ ≠ 0) :
    ψ.charSum ((Finset.univ.erase (0 : E)) \ shiftedQuadricPDS p F E α k) =
      -1 - ψ.charSum (shiftedQuadricPDS p F E α k) := by
  have hsub : shiftedQuadricPDS p F E α k ⊆ Finset.univ.erase (0 : E) := by
    intro x hx
    rw [shiftedQuadricPDS_eq_image p hE hα k, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero k hα.ne_zero)) (fun h0 ↦
      zero_notMem_xSet F E hE (h0 ▸ hy))
  have hunion := Finset.sdiff_union_of_subset hsub
  have hdisj : Disjoint ((Finset.univ.erase (0 : E)) \ shiftedQuadricPDS p F E α k)
      (shiftedQuadricPDS p F E α k) := disjoint_sdiff_self_left
  have hsum :
      ψ.charSum ((Finset.univ.erase (0 : E)) \ shiftedQuadricPDS p F E α k) +
        ψ.charSum (shiftedQuadricPDS p F E α k) = -1 := by
    rw [AddChar.charSum_def, AddChar.charSum_def, ← Finset.sum_union hdisj, hunion,
      ← AddChar.charSum_def]
    exact sum_addChar_erase_zero_eq_neg_one hψ
  exact eq_sub_of_add_eq hsum

/-- Paired dichotomy for nonprincipal character sums over `X_k` and `(E \ X_k) \ {0}`
(`main.tex:367-385`). -/
theorem charSum_shiftedQuadricPDS_and_compl_mem {p m : ℕ} [Fact p.Prime] {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [DecidableEq E] [CharP F p] [Algebra (ZMod p) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p) (hm : 2 ≤ m)
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) (k : ℕ) {ψ : AddChar E ℂ} (hψ : ψ ≠ 0) :
    (ψ.charSum (shiftedQuadricPDS p F E α k) = -(((p : ℂ) - 1) * (p : ℂ) ^ (m - 1) + 1) ∧
      ψ.charSum ((Finset.univ.erase (0 : E)) \ shiftedQuadricPDS p F E α k) =
        ((p : ℂ) - 1) * (p : ℂ) ^ (m - 1)) ∨
    (ψ.charSum (shiftedQuadricPDS p F E α k) = (p : ℂ) ^ (m - 1) - 1 ∧
      ψ.charSum ((Finset.univ.erase (0 : E)) \ shiftedQuadricPDS p F E α k) =
        -(p : ℂ) ^ (m - 1)) := by
  have hcomp := charSum_erase_zero_sdiff_shiftedQuadricPDS p hE hα k hψ
  rcases charSum_shiftedQuadricPDS_mem hp hm hF hE hα k hψ with hpos | hneg
  · right
    refine ⟨hpos, ?_⟩
    rw [hcomp, hpos]
    ring
  · left
    refine ⟨hneg, ?_⟩
    rw [hcomp, hneg]
    ring

end CyclotomicUnionAndShiftedPDS

end Papers.arxiv_2311_00512

end
