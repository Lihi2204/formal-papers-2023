module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palagorn Phansamdaeng and Pimpen Vejjajiva,
   "The finite sequences and the partitions whose members are finite of a set",
   arXiv:2312.01333 (v1), https://arxiv.org/abs/2312.01333v1. Original paper copyright (c) 2023
   Palagorn Phansamdaeng and Pimpen Vejjajiva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2312_01333.DedekindInfinite

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bounded-Length Sequences, Finite-Block Partitions, and Strict Cardinal Inequality in ZF

Choice-free Zermelo–Fraenkel proof that $|\mathrm{seq}_{\le n}(A)| <
|\mathrm{Part}_{\mathrm{fin}}(A)|$ for every infinite set $A$ and every natural number $n$ on
`ZFSet.{u}` (under standard Lean axioms) for Palagorn Phansamdaeng and Pimpen Vejjajiva, *"The
finite sequences and the partitions whose members are finite of a set"* (`arXiv:2312.01333v1`),
Section 2: finite closure (`IsFiniteSet.union`, `IsFiniteSet.bddSeq`) and finite grids
(`IsInfiniteSet.exists_inj_fin`); the $(n + 2) \times (n + 2)$-grid injection
$\mathrm{seq}_{\le n}(A) \hookrightarrow \mathrm{Part}_{\mathrm{fin}}(A)$
(`cardLE_bddSeq_partFinSet_of_isInfiniteSet`); least-index Dedekind extraction from
$\mathrm{Part}_{\mathrm{fin}}(A) \hookrightarrow \mathrm{seq}_{\le n}(A)$
(`isDedekindInfinite_of_cardLE_partFinSet_bddSeq`); the strict inequality
`cardLT_bddSeq_partFinSet_of_isInfiniteSet`; and finite-set sharpness checks.

## Main declarations
* `Papers.arxiv_2312_01333.IsFiniteSet.of_cardLE`, `IsFiniteSet.union`,
  `cardEq_bddSeq_zfOfNat`, `IsFiniteSet.bddSeq`, `IsInfiniteSet.exists_inj_fin`.
* `Papers.arxiv_2312_01333.cardLE_bddSeq_partFinSet_of_isInfiniteSet`,
  `isDedekindInfinite_of_cardLE_partFinSet_bddSeq`,
  `cardLT_bddSeq_partFinSet_of_isInfiniteSet`, `cardLT_bddSeq_partFinSet_omega`.
* `Papers.arxiv_2312_01333.cardLT_partFinSet_bddSeq_one`, `not_cardLT_bddSeq_partFinSet_one`,
  `cardEq_bddSeq_partFinSet_empty`.

## Source correspondence
* `main.tex`, `\label{nleq}` (lines 193–230):
  `IsFiniteSet.union`, `IsFiniteSet.bddSeq`, `IsInfiniteSet.exists_inj_fin`,
  `cardLE_bddSeq_partFinSet_of_isInfiniteSet`, `isDedekindInfinite_of_cardLE_partFinSet_bddSeq`,
  `cardLT_bddSeq_partFinSet_of_isInfiniteSet`, `cardLT_bddSeq_partFinSet_omega`,
  `cardLT_partFinSet_bddSeq_one`, `not_cardLT_bddSeq_partFinSet_one`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2312_01333

universe u

open ZFSet

/-! ### 1. Finite Unions, Finite Closure of `bddSeq`, and Finite Grids in Infinite Sets -/

private def zfEval (f x : ZFSet.{u}) : ZFSet.{u} := sUnion ((seqRange f).sep fun y ↦ pair x y ∈ f)

private lemma zfEval_eq_of_pair_mem {X Y f x y : ZFSet.{u}}
    (hf : IsFunc X Y f) (hx : x ∈ X) (hxy : pair x y ∈ f) : zfEval f x = y := by
  have hsep : (seqRange f).sep (fun w ↦ pair x w ∈ f) = {y} := ext fun w ↦ by
    rw [mem_sep, mem_seqRange_iff, mem_singleton]
    exact ⟨fun ⟨_, hxw⟩ ↦ (hf.2 x hx).unique hxw hxy, fun hEq ↦ hEq ▸ ⟨⟨x, hxy⟩, hxy⟩⟩
  rw [zfEval, hsep, sUnion_singleton]

private lemma pair_zfEval_mem {X Y f x : ZFSet.{u}} (hf : IsFunc X Y f) (hx : x ∈ X) :
    pair x (zfEval f x) ∈ f :=
  let ⟨_, hxy, _⟩ := hf.2 x hx; zfEval_eq_of_pair_mem hf hx hxy ▸ hxy

private lemma zfEval_mem {X Y f x : ZFSet.{u}} (hf : IsFunc X Y f) (hx : x ∈ X) :
    zfEval f x ∈ Y := (pair_mem_prod.mp (hf.1 (pair_zfEval_mem hf hx))).2

private lemma zfEval_inj_of_isZFInjection {X Y f x₁ x₂ : ZFSet.{u}}
    (hf : IsZFInjection X Y f) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hEq : zfEval f x₁ = zfEval f x₂) : x₁ = x₂ :=
  let ⟨hfunc, hinj⟩ := isZFInjection_iff.mp hf
  hinj x₁ hx₁ x₂ hx₂ (zfEval f x₁) (pair_zfEval_mem hfunc hx₁) (hEq ▸ pair_zfEval_mem hfunc hx₂)

private lemma isFunc_ext {X Y₁ Y₂ s₁ s₂ : ZFSet.{u}} (h₁ : IsFunc X Y₁ s₁) (h₂ : IsFunc X Y₂ s₂)
    (hEq : ∀ x ∈ X, zfEval s₁ x = zfEval s₂ x) : s₁ = s₂ :=
  ext fun p ↦ ⟨fun hp ↦ by
      obtain ⟨x, hx, _, _, rfl⟩ := mem_prod.mp (h₁.1 hp)
      rw [← zfEval_eq_of_pair_mem h₁ hx hp, hEq x hx]; exact pair_zfEval_mem h₂ hx,
    fun hp ↦ by
      obtain ⟨x, hx, _, _, rfl⟩ := mem_prod.mp (h₂.1 hp)
      rw [← zfEval_eq_of_pair_mem h₂ hx hp, ← hEq x hx]; exact pair_zfEval_mem h₁ hx⟩

private noncomputable def natOfZF (z : ZFSet.{u}) : ℕ := by
  classical exact if h : ∃ k : ℕ, zfOfNat.{u} k = z then Nat.find h else 0

@[simp] private lemma natOfZF_zfOfNat (k : ℕ) : natOfZF (zfOfNat.{u} k) = k := by
  classical
  have hex : ∃ j : ℕ, zfOfNat.{u} j = zfOfNat.{u} k := ⟨k, rfl⟩
  simp only [natOfZF, hex, ↓reduceDIte]; exact zfOfNat_inj.mp (Nat.find_spec hex)

private lemma zfOfNat_natOfZF_of_mem_zfOfNat {n : ℕ} {z : ZFSet.{u}} (hz : z ∈ zfOfNat.{u} n) :
    zfOfNat.{u} (natOfZF z) = z ∧ natOfZF z < n := by
  obtain ⟨k, hk, rfl⟩ := mem_zfOfNat_iff.mp hz; simp [hk]

private lemma zfOfNat_natOfZF_of_mem_omega {z : ZFSet.{u}} (hz : z ∈ (omega : ZFSet.{u})) :
    zfOfNat.{u} (natOfZF z) = z := by obtain ⟨k, rfl⟩ := mem_omega_iff.mp hz; simp

private def finRangeZF : ∀ m : ℕ, (Fin m → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅ | m + 1, f => insert (f (Fin.last m)) (finRangeZF m (f ∘ Fin.castSucc))

private lemma mem_finRangeZF_iff {m : ℕ} {f : Fin m → ZFSet.{u}} {y : ZFSet.{u}} :
    y ∈ finRangeZF m f ↔ ∃ i : Fin m, f i = y := by
  induction m with
  | zero => simp [finRangeZF]
  | succ m ih =>
    simp only [finRangeZF, mem_insert_iff, ih, Function.comp_apply]
    exact ⟨fun h ↦ h.elim (fun hEq ↦ ⟨Fin.last m, hEq.symm⟩) fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩,
      fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inl h.symm) (fun j h ↦ Or.inr ⟨j, h⟩) i hi⟩

/-- Every set admitting a set-theoretic injection into a finite set is itself finite. -/
theorem IsFiniteSet.of_cardLE {A B : ZFSet.{u}} (hB : IsFiniteSet B) (hAB : CardLE A B) :
    IsFiniteSet A := by
  obtain ⟨f, hf⟩ := cardLE_iff.mp hAB; obtain ⟨hfunc, hinj⟩ := isZFInjection_iff.mp hf
  have hbij : IsZFBijection A (zfImg B f A) f := isZFBijection_iff.mpr
    ⟨⟨fun p hp ↦ let ⟨a, ha, b, hb, hEq⟩ := mem_prod.mp (hfunc.1 hp)
        hEq ▸ pair_mem_prod.mpr ⟨ha, mem_zfImg_iff.mpr ⟨hb, a, ha, hEq ▸ hp⟩⟩, hfunc.2⟩,
      hinj, fun _ hb ↦ let ⟨_, a, ha, hab⟩ := mem_zfImg_iff.mp hb; ⟨a, ha, hab⟩⟩
  exact (cardEq_iff.mpr ⟨f, hbij⟩).isFiniteSet_iff.mpr (hB.of_subset zfImg_subset)

private lemma isFiniteSet_finRangeZF (m : ℕ) (f : Fin m → ZFSet.{u}) :
    IsFiniteSet (finRangeZF m f) := by
  classical
  let idx : ZFSet.{u} → ZFSet.{u} := fun z ↦
    if h : ∃ (i : ℕ) (hi : i < m), f ⟨i, hi⟩ = z then zfOfNat.{u} (Nat.find h) else ∅
  have hex : ∀ {z}, z ∈ finRangeZF m f → ∃ (i : ℕ) (hi : i < m), f ⟨i, hi⟩ = z :=
    fun hz ↦ let ⟨i, hi⟩ := mem_finRangeZF_iff.mp hz; ⟨i.1, i.2, hi⟩
  refine (isFiniteSet_zfOfNat m).of_cardLE (cardLE_of_injOn idx
    (fun _ hz ↦ by simp only [idx, hex hz, ↓reduceDIte, zfOfNat_mem_zfOfNat_iff]
                   exact (Nat.find_spec (hex hz)).1) fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_)
  simp only [idx, hex hz₁, hex hz₂, ↓reduceDIte, zfOfNat_inj] at hEq
  exact (Nat.find_spec (hex hz₁)).2.symm.trans
    ((congrArg f (Fin.ext hEq)).trans (Nat.find_spec (hex hz₂)).2)

/-- The union `A ∪ B` of two finite sets in `ZFSet.{u}` is finite, proved without Choice. -/
theorem IsFiniteSet.union {A B : ZFSet.{u}} (hA : IsFiniteSet A) (hB : IsFiniteSet B) :
    IsFiniteSet (A ∪ B) := by
  obtain ⟨m, hmEq⟩ := isFiniteSet_iff.mp hA; obtain ⟨fA, hfA⟩ := cardEq_iff.mp hmEq
  obtain ⟨n, hnEq⟩ := isFiniteSet_iff.mp hB; obtain ⟨fB, hfB⟩ := cardEq_iff.mp hnEq
  obtain ⟨hfA_f, _, hfA_s⟩ := isZFBijection_iff.mp hfA
  obtain ⟨hfB_f, _, hfB_s⟩ := isZFBijection_iff.mp hfB
  let g : Fin (m + n) → ZFSet.{u} := fun k ↦
    if k.1 < m then zfEval fA (zfOfNat.{u} k.1) else zfEval fB (zfOfNat.{u} (k.1 - m))
  refine (isFiniteSet_finRangeZF (m + n) g).of_subset fun x hx ↦ mem_finRangeZF_iff.mpr ?_
  rcases mem_union.mp hx with hxA | hxB
  · obtain ⟨u, hu, hux⟩ := hfA_s x hxA; obtain ⟨i, hi, rfl⟩ := mem_zfOfNat_iff.mp hu
    exact ⟨⟨i, hi.trans_le (Nat.le_add_right m n)⟩,
      by simp [g, hi, zfEval_eq_of_pair_mem hfA_f hu hux]⟩
  · obtain ⟨v, hv, hvx⟩ := hfB_s x hxB; obtain ⟨j, hj, rfl⟩ := mem_zfOfNat_iff.mp hv
    exact ⟨⟨m + j, Nat.add_lt_add_left hj m⟩,
      by simp [g, not_lt.mpr (Nat.le_add_right m j), zfEval_eq_of_pair_mem hfB_f hv hvx]⟩

private def finFunGraph (m k : ℕ) (φ : Fin k → Fin m) : ZFSet.{u} :=
  (prod (zfOfNat.{u} k) (zfOfNat.{u} m)).sep fun q ↦
    ∃ i : Fin k, q = pair (zfOfNat.{u} i.1) (zfOfNat.{u} (φ i).1)

private lemma finFunGraph_isFunc (m k : ℕ) (φ : Fin k → Fin m) :
    IsFunc (zfOfNat.{u} k) (zfOfNat.{u} m) (finFunGraph m k φ) := by
  refine ⟨sep_subset, fun x hx ↦ ?_⟩; obtain ⟨j, hj, rfl⟩ := mem_zfOfNat_iff.mp hx
  refine ⟨zfOfNat.{u} (φ ⟨j, hj⟩).1,
    mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx, zfOfNat_mem_zfOfNat_iff.mpr (φ ⟨j, hj⟩).2⟩, ⟨j, hj⟩, rfl⟩,
    fun w hw ↦ ?_⟩
  obtain ⟨_, i, hEq⟩ := mem_sep.mp hw
  exact (pair_injective hEq).2.trans (congrArg (fun t : Fin k ↦ zfOfNat.{u} (φ t).1)
    (Fin.ext (zfOfNat_inj.mp (pair_injective hEq).1)).symm)

/-- Explicit finite-ordinal enumeration of bounded-length sequences: `bddSeq n (zfOfNat m)` is
equinumerous to `zfOfNat (∑ k ∈ Finset.range (n + 1), m ^ k)`. -/
theorem cardEq_bddSeq_zfOfNat (n m : ℕ) :
    CardEq (bddSeq n (zfOfNat.{u} m)) (zfOfNat.{u} (∑ k ∈ Finset.range (n + 1), m ^ k)) := by
  classical
  let toZF : (Σ k : Fin (n + 1), Fin k → Fin m) →
      {s : ZFSet.{u} // s ∈ bddSeq n (zfOfNat.{u} m)} := fun p ↦
    ⟨finFunGraph m p.1.1 p.2,
      mem_bddSeq_iff.mpr ⟨p.1.1, Nat.le_of_lt_succ p.1.2, finFunGraph_isFunc m p.1.1 p.2⟩⟩
  have hAt : ∀ (k : ℕ) (φ : Fin k → Fin m) (i : Fin k),
      zfEval (finFunGraph.{u} m k φ) (zfOfNat.{u} i.1) = zfOfNat.{u} (φ i).1 := fun k φ i ↦
    zfEval_eq_of_pair_mem (finFunGraph_isFunc m k φ) (zfOfNat_mem_zfOfNat_iff.mpr i.2)
      (mem_sep.mpr ⟨pair_mem_prod.mpr ⟨zfOfNat_mem_zfOfNat_iff.mpr i.2,
        zfOfNat_mem_zfOfNat_iff.mpr (φ i).2⟩, i, rfl⟩)
  have hbij : Function.Bijective toZF := by
    refine ⟨fun ⟨k₁, φ₁⟩ ⟨k₂, φ₂⟩ hEq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · have hv : finFunGraph.{u} m k₁.1 φ₁ = finFunGraph.{u} m k₂.1 φ₂ := congrArg Subtype.val hEq
      have hk : k₁ = k₂ := Fin.ext (isFunc_zfOfNat_unique
        (finFunGraph_isFunc.{u} m k₁.1 φ₁) (hv ▸ finFunGraph_isFunc.{u} m k₂.1 φ₂))
      subst hk; refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.ext (zfOfNat_inj.mp ?_)))
      rw [← hAt k₁.1 φ₁ i, hv, hAt k₁.1 φ₂ i]
    · obtain ⟨k, hkn, hkF⟩ := mem_bddSeq_iff.mp hs
      let φ : Fin k → Fin m := fun i ↦ ⟨natOfZF (zfEval s (zfOfNat.{u} i.1)),
        (zfOfNat_natOfZF_of_mem_zfOfNat (zfEval_mem hkF (zfOfNat_mem_zfOfNat_iff.mpr i.2))).2⟩
      refine ⟨⟨⟨k, Nat.lt_succ_of_le hkn⟩, φ⟩, Subtype.ext
        (isFunc_ext (finFunGraph_isFunc m k φ) hkF fun x hx ↦ ?_)⟩
      obtain ⟨j, hj, rfl⟩ := mem_zfOfNat_iff.mp hx
      rw [hAt k φ ⟨j, hj⟩]; exact (zfOfNat_natOfZF_of_mem_zfOfNat (zfEval_mem hkF hx)).1
  have hcard : Fintype.card (Σ k : Fin (n + 1), Fin k → Fin m) =
      ∑ k ∈ Finset.range (n + 1), m ^ k := by
    rw [Fintype.card_sigma]; simp_rw [Fintype.card_fun, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ m ^ k) (n + 1)
  exact hcard ▸ cardEq_of_coe_equiv ((Equiv.ofBijective toZF hbij).symm.trans
    ((Fintype.equivFin _).trans (zfOfNatEquivFin _).symm))

/-- For any natural number `n` and any finite set `S : ZFSet.{u}`, the set `bddSeq n S` of
sequences in `S` of length at most `n` is finite. -/
theorem IsFiniteSet.bddSeq (n : ℕ) {S : ZFSet.{u}} (hS : IsFiniteSet S) :
    IsFiniteSet (bddSeq n S) :=
  let ⟨m, hm⟩ := isFiniteSet_iff.mp hS
  isFiniteSet_iff.mpr ⟨_, (cardEq_bddSeq_zfOfNat n m).symm.trans (hm.bddSeq n)⟩

/-- Every infinite set `A : ZFSet.{u}` admits `m` pairwise distinct elements for every `m : ℕ`,
constructed by finite recursion on `m` without invoking the Axiom of Choice. -/
theorem IsInfiniteSet.exists_inj_fin {A : ZFSet.{u}} (hA : IsInfiniteSet A) (m : ℕ) :
    ∃ a : Fin m → ZFSet.{u}, (∀ i, a i ∈ A) ∧ Function.Injective a := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨a, ha, hinj⟩ := ih; let S : ZFSet.{u} := finRangeZF m a
    have hSA : S ⊆ A := fun _ hy ↦ let ⟨i, hi⟩ := mem_finRangeZF_iff.mp hy; hi ▸ ha i
    rcases eq_empty_or_nonempty (A \ S) with hEmpty | ⟨x, hx⟩
    · have hAS : A = S := subset_antisymm (fun z hzA ↦ by
        by_contra hzS; exact notMem_empty z (hEmpty ▸ mem_sdiff.mpr ⟨hzA, hzS⟩)) hSA
      exact (isInfiniteSet_iff.mp hA (hAS ▸ isFiniteSet_finRangeZF m a)).elim
    · obtain ⟨hxA, hxNotS⟩ := mem_sdiff.mp hx; let a' : Fin (m + 1) → _ := Fin.lastCases x a
      refine ⟨a', fun i ↦ Fin.lastCases (by simpa [a'] using hxA)
        (fun j ↦ by simpa [a'] using ha j) i, fun i₁ i₂ ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
      · exact fun _ ↦ rfl
      · simp only [a', Fin.lastCases_last, Fin.lastCases_castSucc]
        exact fun hEq ↦ (hxNotS (mem_finRangeZF_iff.mpr ⟨j₂, hEq.symm⟩)).elim
      · simp only [a', Fin.lastCases_last, Fin.lastCases_castSucc]
        exact fun hEq ↦ (hxNotS (mem_finRangeZF_iff.mpr ⟨j₁, hEq⟩)).elim
      · simp only [a', Fin.lastCases_castSucc]; exact fun hEq ↦ congrArg Fin.castSucc (hinj hEq)

/-! ### 2. Explicit Grid Injection `bddSeq n A ↪ partFinSet A` -/

private noncomputable def seqLen (c : ZFSet.{u}) : ℕ := by
  classical exact if h : ∃ k : ℕ, IsFunc (zfOfNat.{u} k) (seqRange c) c then Nat.find h else 0

private abbrev seqAt (c : ZFSet.{u}) (m : ℕ) : ZFSet.{u} := zfEval c (zfOfNat.{u} m)

private lemma seqLen_eq_of_isFunc {k : ℕ} {A c : ZFSet.{u}} (hc : IsFunc (zfOfNat.{u} k) A c) :
    seqLen c = k := by
  classical
  have hex : ∃ m : ℕ, IsFunc (zfOfNat.{u} m) (seqRange c) c :=
    ⟨k, fun _ hp ↦ let ⟨x, hx, _, _, hEq⟩ := mem_prod.mp (hc.1 hp)
      hEq ▸ pair_mem_prod.mpr ⟨hx, mem_seqRange_iff.mpr ⟨x, hEq ▸ hp⟩⟩, hc.2⟩
  simp only [seqLen, hex, ↓reduceDIte]; exact isFunc_zfOfNat_unique (Nat.find_spec hex) hc

private lemma isFunc_seqLen_of_mem_seq {A c : ZFSet.{u}} (hc : c ∈ seq A) :
    IsFunc (zfOfNat.{u} (seqLen c)) A c :=
  let ⟨_, hk⟩ := mem_seq_iff.mp hc; (seqLen_eq_of_isFunc hk).symm ▸ hk

private lemma seqLen_le_of_mem_bddSeq {n : ℕ} {A c : ZFSet.{u}} (hc : c ∈ bddSeq n A) :
    seqLen c ≤ n := let ⟨_, hkn, hk⟩ := mem_bddSeq_iff.mp hc; seqLen_eq_of_isFunc hk ▸ hkn

private lemma isFunc_seqLen_of_mem_bddSeq {n : ℕ} {A c : ZFSet.{u}} (hc : c ∈ bddSeq n A) :
    IsFunc (zfOfNat.{u} (seqLen c)) A c := isFunc_seqLen_of_mem_seq (bddSeq_subset_seq n A hc)

private lemma seqAt_mem_of_lt {A c : ZFSet.{u}} (hc : c ∈ seq A) {m : ℕ} (hm : m < seqLen c) :
    seqAt c m ∈ A := zfEval_mem (isFunc_seqLen_of_mem_seq hc) (zfOfNat_mem_zfOfNat_iff.mpr hm)

private lemma seqAt_mem_seqRange_of_lt {A c : ZFSet.{u}} (hc : c ∈ seq A) {m : ℕ}
    (hm : m < seqLen c) : seqAt c m ∈ seqRange c :=
  mem_seqRange_iff.mpr ⟨zfOfNat.{u} m,
    pair_zfEval_mem (isFunc_seqLen_of_mem_seq hc) (zfOfNat_mem_zfOfNat_iff.mpr hm)⟩

private lemma mem_seqRange_iff_exists_lt {A c y : ZFSet.{u}} (hc : c ∈ seq A) :
    y ∈ seqRange c ↔ ∃ m < seqLen c, seqAt c m = y := by
  have hf := isFunc_seqLen_of_mem_seq hc
  refine ⟨fun hy ↦ ?_, fun ⟨m, hm, hEq⟩ ↦ hEq ▸ seqAt_mem_seqRange_of_lt hc hm⟩
  obtain ⟨x, hxy⟩ := mem_seqRange_iff.mp hy
  obtain ⟨m, hm, rfl⟩ := mem_zfOfNat_iff.mp (pair_mem_prod.mp (hf.1 hxy)).1
  exact ⟨m, hm, zfEval_eq_of_pair_mem hf (zfOfNat_mem_zfOfNat_iff.mpr hm) hxy⟩

private lemma eq_empty_of_seqLen_eq_zero {A c : ZFSet.{u}} (hc : c ∈ seq A) (hz : seqLen c = 0) :
    c = ∅ := mem_singleton.mp
  (seqOfLen_zero A ▸ mem_seqOfLen_iff.mpr (hz ▸ isFunc_seqLen_of_mem_seq hc))

section GridConstruction
variable {n : ℕ} {A : ZFSet.{u}} {a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u}}

private abbrev IsGrid (A : ZFSet.{u}) (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u}) : Prop :=
  (∀ j i, a j i ∈ A) ∧ ∀ {j₁ j₂ i₁ i₂}, a j₁ i₁ = a j₂ i₂ → j₁ = j₂ ∧ i₁ = i₂

private abbrev gridRow (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u}) (j : Fin (n + 2)) :=
  finRangeZF (n + 2) (a j)

private lemma gridElem_mem_gridRow (j i : Fin (n + 2)) : a j i ∈ gridRow a j :=
  mem_finRangeZF_iff.mpr ⟨i, rfl⟩

private lemma gridRow_subset (ha : IsGrid A a) (j : Fin (n + 2)) : gridRow a j ⊆ A :=
  fun _ hx ↦ let ⟨i, hi⟩ := mem_finRangeZF_iff.mp hx; hi ▸ ha.1 j i

private lemma gridRow_inter_eq_empty_of_ne (ha : IsGrid A a) {j₁ j₂ : Fin (n + 2)}
    (hne : j₁ ≠ j₂) : gridRow a j₁ ∩ gridRow a j₂ = ∅ :=
  (eq_empty _).mpr fun _ hx ↦ by
    obtain ⟨i₁, rfl⟩ := mem_finRangeZF_iff.mp (mem_inter.mp hx).1
    obtain ⟨i₂, hEq⟩ := mem_finRangeZF_iff.mp (mem_inter.mp hx).2; exact hne (ha.2 hEq.symm).1

private lemma exists_disjoint_gridRow (ha : IsGrid A a) {c : ZFSet.{u}} (hc : c ∈ bddSeq n A) :
    ∃ (j : ℕ) (hj : j < n + 2), seqRange c ∩ gridRow a ⟨j, hj⟩ = ∅ := by
  classical
  by_contra hAll
  have hex : ∀ j : Fin (n + 2), ∃ m : ℕ, m < seqLen c ∧ seqAt c m ∈ gridRow a j := fun j ↦ by
    rcases eq_empty_or_nonempty (seqRange c ∩ gridRow a j) with h0 | ⟨y, hy⟩
    · exact (hAll ⟨j.1, j.2, h0⟩).elim
    · obtain ⟨m, hm, rfl⟩ :=
        (mem_seqRange_iff_exists_lt (bddSeq_subset_seq n A hc)).mp (mem_inter.mp hy).1
      exact ⟨m, hm, (mem_inter.mp hy).2⟩
  let φ : Fin (n + 2) → Fin (seqLen c) := fun j ↦ ⟨Nat.find (hex j), (Nat.find_spec (hex j)).1⟩
  have hφ_inj : Function.Injective φ := fun j₁ j₂ hEq ↦ by_contra fun hne ↦
    let h₂ : seqAt c (φ j₂).1 ∈ gridRow a j₂ := (Nat.find_spec (hex j₂)).2
    notMem_empty _ (gridRow_inter_eq_empty_of_ne ha hne ▸ mem_inter.mpr
      ⟨(Nat.find_spec (hex j₁)).2, congrArg Fin.val hEq ▸ h₂⟩)
  have hcard := Fintype.card_le_of_embedding ⟨φ, hφ_inj⟩
  simp only [Fintype.card_fin] at hcard; have hkn := seqLen_le_of_mem_bddSeq hc; omega

private noncomputable def firstDisjointIdx (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u})
    (c : ZFSet.{u}) : Fin (n + 2) := by
  classical exact if h : ∃ (j : ℕ) (hj : j < n + 2), seqRange c ∩ gridRow a ⟨j, hj⟩ = ∅ then
    ⟨Nat.find h, (Nat.find_spec h).1⟩ else ⟨0, Nat.succ_pos (n + 1)⟩

private lemma seqRange_inter_firstDisjointIdx (ha : IsGrid A a) {c : ZFSet.{u}}
    (hc : c ∈ bddSeq n A) : seqRange c ∩ gridRow a (firstDisjointIdx a c) = ∅ := by
  classical
  have hex := exists_disjoint_gridRow ha hc
  simp only [firstDisjointIdx, hex, ↓reduceDIte]; exact (Nat.find_spec hex).2

private noncomputable def headBlock (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u}) (c : ZFSet.{u})
    (ι : ℕ) : ZFSet.{u} :=
  {seqAt c ι} ∪ (gridRow a (firstDisjointIdx a c)).sep fun z ↦
    ∃ m : Fin (n + 2), m.1 < seqLen c ∧ a (firstDisjointIdx a c) m = z ∧ seqAt c m.1 = seqAt c ι

private lemma mem_headBlock_iff {c z : ZFSet.{u}} {ι : ℕ} :
    z ∈ headBlock a c ι ↔ z = seqAt c ι ∨ ∃ m : Fin (n + 2),
      m.1 < seqLen c ∧ seqAt c m.1 = seqAt c ι ∧ z = a (firstDisjointIdx a c) m := by
  simp only [headBlock, mem_union, mem_singleton, mem_sep]
  exact or_congr_right ⟨fun ⟨_, m, hm, hz, hs⟩ ↦ ⟨m, hm, hs, hz.symm⟩,
    fun ⟨m, hm, hs, hz⟩ ↦ ⟨hz ▸ gridElem_mem_gridRow _ m, m, hm, hz.symm, hs⟩⟩

private noncomputable def tailBlock (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u})
    (c : ZFSet.{u}) : ZFSet.{u} := (gridRow a (firstDisjointIdx a c)).sep fun z ↦
  ∃ i : Fin (n + 2), seqLen c ≤ i.1 ∧ a (firstDisjointIdx a c) i = z

private lemma mem_tailBlock_iff {c z : ZFSet.{u}} :
    z ∈ tailBlock a c ↔ ∃ i : Fin (n + 2), seqLen c ≤ i.1 ∧ z = a (firstDisjointIdx a c) i := by
  simp only [tailBlock, mem_sep]; exact ⟨fun ⟨_, i, hi, hz⟩ ↦ ⟨i, hi, hz.symm⟩,
    fun ⟨i, hi, hz⟩ ↦ ⟨hz ▸ gridElem_mem_gridRow _ i, i, hi, hz.symm⟩⟩

private noncomputable def bddSeqPart (A : ZFSet.{u}) (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u})
    (c : ZFSet.{u}) : ZFSet.{u} :=
  (finRangeZF (seqLen c) fun ι : Fin (seqLen c) ↦ headBlock a c ι.1) ∪ {tailBlock a c} ∪
    singletons (A \ (seqRange c ∪ gridRow a (firstDisjointIdx a c)))

private lemma bddSeqPart_mem_partFinSet (ha : IsGrid A a) {c : ZFSet.{u}}
    (hc : c ∈ bddSeq n A) : bddSeqPart A a c ∈ partFinSet A := by
  have hcSeq := bddSeq_subset_seq n A hc; have hkn := seqLen_le_of_mem_bddSeq hc
  have hdisj := seqRange_inter_firstDisjointIdx ha hc; let jc := firstDisjointIdx a c
  have hnot_both : ∀ z, z ∈ seqRange c → z ∈ gridRow a jc → False := fun z h₁ h₂ ↦
    notMem_empty z (hdisj ▸ mem_inter.mpr ⟨h₁, h₂⟩)
  have hH_eq : ∀ {ι₁ ι₂}, seqAt c ι₁ = seqAt c ι₂ → headBlock a c ι₁ = headBlock a c ι₂ :=
    fun hEq ↦ ext fun z ↦ by simp only [mem_headBlock_iff, hEq]
  have hkind : ∀ {P : ZFSet.{u}}, P ∈ bddSeqPart A a c →
      (∃ ι < seqLen c, P = headBlock a c ι) ∨ P = tailBlock a c ∨
        ∃ w ∈ A \ (seqRange c ∪ gridRow a jc), P = {w} := fun hP ↦
    (mem_union.mp hP).elim (fun hHT ↦ (mem_union.mp hHT).elim
      (fun hH ↦ let ⟨ι, hEq⟩ := mem_finRangeZF_iff.mp hH; Or.inl ⟨ι.1, ι.2, hEq.symm⟩)
      fun hT ↦ Or.inr (Or.inl (mem_singleton.mp hT)))
      fun hS ↦ Or.inr (Or.inr (mem_singletons_iff.mp hS))
  have hHT_sub_u : ∀ {P}, P ∈ (finRangeZF (seqLen c) fun ι : Fin (seqLen c) ↦ headBlock a c ι.1) ∪
      {tailBlock a c} → P ⊆ seqRange c ∪ gridRow a jc := fun hHT z hz ↦ by
    rcases mem_union.mp hHT with hH | hT
    · obtain ⟨ι, rfl⟩ := mem_finRangeZF_iff.mp hH
      exact (mem_headBlock_iff.mp hz).elim
        (fun h ↦ h ▸ mem_union.mpr (Or.inl (seqAt_mem_seqRange_of_lt hcSeq ι.2)))
        fun ⟨m, _, _, h⟩ ↦ h ▸ mem_union.mpr (Or.inr (gridElem_mem_gridRow jc m))
    · exact mem_union.mpr (Or.inr (mem_sep.mp (mem_singleton.mp hT ▸ hz)).1)
  have hHT_disj : ∀ ι < seqLen c, ∀ z, z ∈ headBlock a c ι → z ∈ tailBlock a c → False :=
    fun ι hι z hzH hzT ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_tailBlock_iff.mp hzT
      rcases mem_headBlock_iff.mp hzH with hEq | ⟨m, hm, _, hEq⟩
      · exact hnot_both _ (hEq ▸ seqAt_mem_seqRange_of_lt hcSeq hι) (gridElem_mem_gridRow jc i)
      · have hmi : i = m := (ha.2 hEq).2; omega
  have hP_sub : ∀ {P}, P ∈ bddSeqPart A a c → P ⊆ A := fun hP z hz ↦ by
    rcases hkind hP with ⟨ι, hι, rfl⟩ | rfl | ⟨w, hw, rfl⟩
    · exact (mem_headBlock_iff.mp hz).elim (fun h ↦ h ▸ seqAt_mem_of_lt hcSeq hι)
        fun ⟨m, _, _, h⟩ ↦ h ▸ ha.1 jc m
    · exact gridRow_subset ha jc (mem_sep.mp hz).1
    · exact mem_singleton.mp hz ▸ (mem_sdiff.mp hw).1
  refine mem_partFinSet_iff.mpr ⟨isSetPartition_iff.mpr ⟨fun P hP ↦ ⟨?_, hP_sub hP⟩,
    ext fun x ↦ ?_, fun P₁ hP₁ P₂ hP₂ x hx₁ hx₂ ↦ ?_⟩, fun P hP ↦ ?_⟩
  · rcases hkind hP with ⟨ι, _, rfl⟩ | rfl | ⟨w, _, rfl⟩
    · exact fun h0 ↦ notMem_empty (seqAt c ι) (h0 ▸ mem_headBlock_iff.mpr (Or.inl rfl))
    · exact fun h0 ↦ notMem_empty (a jc (Fin.last (n + 1))) (h0 ▸
        mem_tailBlock_iff.mpr ⟨Fin.last (n + 1), by simp; omega, rfl⟩)
    · exact fun h0 ↦ notMem_empty w (h0 ▸ mem_singleton.mpr rfl)
  · rw [mem_sUnion]; refine ⟨fun ⟨P, hP, hxP⟩ ↦ hP_sub hP hxP, fun hxA ↦ ?_⟩
    by_cases hxR : x ∈ seqRange c
    · obtain ⟨ι, hι, rfl⟩ := (mem_seqRange_iff_exists_lt hcSeq).mp hxR
      exact ⟨headBlock a c ι, mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_finRangeZF_iff.mpr ⟨⟨ι, hι⟩, rfl⟩)))), mem_headBlock_iff.mpr (Or.inl rfl)⟩
    · by_cases hxG : x ∈ gridRow a jc
      · obtain ⟨i, rfl⟩ := mem_finRangeZF_iff.mp hxG
        rcases lt_or_ge i.1 (seqLen c) with hlt | hge
        · exact ⟨headBlock a c i.1, mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
            (mem_finRangeZF_iff.mpr ⟨⟨i.1, hlt⟩, rfl⟩)))),
            mem_headBlock_iff.mpr (Or.inr ⟨i, hlt, rfl, rfl⟩)⟩
        · exact ⟨tailBlock a c, mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
            (mem_singleton.mpr rfl)))), mem_tailBlock_iff.mpr ⟨i, hge, rfl⟩⟩
      · exact ⟨{x}, mem_union.mpr (Or.inr (mem_singletons_iff.mpr ⟨x,
          mem_sdiff.mpr ⟨hxA, fun hu ↦ (mem_union.mp hu).elim hxR hxG⟩, rfl⟩)),
          mem_singleton.mpr rfl⟩
  · rcases mem_union.mp hP₁ with hHT₁ | hS₁ <;> rcases mem_union.mp hP₂ with hHT₂ | hS₂
    · rcases mem_union.mp hHT₁ with hH₁ | hT₁ <;> rcases mem_union.mp hHT₂ with hH₂ | hT₂
      · obtain ⟨ι₁, rfl⟩ := mem_finRangeZF_iff.mp hH₁
        obtain ⟨ι₂, rfl⟩ := mem_finRangeZF_iff.mp hH₂
        rcases mem_headBlock_iff.mp hx₁ with rfl | ⟨m₁, _, hs₁, rfl⟩ <;>
        rcases mem_headBlock_iff.mp hx₂ with hEq | ⟨m₂, _, hs₂, hEq⟩
        · exact hH_eq hEq
        · exact (hnot_both _ (seqAt_mem_seqRange_of_lt hcSeq ι₁.2)
            (hEq ▸ gridElem_mem_gridRow jc m₂)).elim
        · exact (hnot_both _ (hEq ▸ seqAt_mem_seqRange_of_lt hcSeq ι₂.2)
            (gridElem_mem_gridRow jc m₁)).elim
        · exact hH_eq (hs₁.symm.trans ((ha.2 hEq).2 ▸ hs₂))
      · let ⟨ι₁, h₁⟩ := mem_finRangeZF_iff.mp hH₁
        exact (hHT_disj ι₁.1 ι₁.2 x (h₁ ▸ hx₁) (mem_singleton.mp hT₂ ▸ hx₂)).elim
      · let ⟨ι₂, h₂⟩ := mem_finRangeZF_iff.mp hH₂
        exact (hHT_disj ι₂.1 ι₂.2 x (h₂ ▸ hx₂) (mem_singleton.mp hT₁ ▸ hx₁)).elim
      · rw [mem_singleton.mp hT₁, mem_singleton.mp hT₂]
    · let ⟨_, hw₂, h₂⟩ := mem_singletons_iff.mp hS₂
      exact ((mem_sdiff.mp hw₂).2 (mem_singleton.mp (h₂ ▸ hx₂) ▸ hHT_sub_u hHT₁ hx₁)).elim
    · let ⟨_, hw₁, h₁⟩ := mem_singletons_iff.mp hS₁
      exact ((mem_sdiff.mp hw₁).2 (mem_singleton.mp (h₁ ▸ hx₁) ▸ hHT_sub_u hHT₂ hx₂)).elim
    · rcases mem_singletons_iff.mp hS₁, mem_singletons_iff.mp hS₂ with ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
      rw [← mem_singleton.mp hx₁, ← mem_singleton.mp hx₂]
  · rcases hkind hP with ⟨ι, _, rfl⟩ | rfl | ⟨w, _, rfl⟩
    · exact ((isFiniteSet_singleton _).union (isFiniteSet_finRangeZF (n + 2) (a jc))).of_subset
        fun z hz ↦ mem_union.mpr ((mem_union.mp hz).imp id fun hs ↦ (mem_sep.mp hs).1)
    · exact (isFiniteSet_finRangeZF (n + 2) (a jc)).of_subset sep_subset
    · exact isFiniteSet_singleton w

private lemma partBlock_bddSeqPart_head (ha : IsGrid A a) {c : ZFSet.{u}} (hc : c ∈ bddSeq n A)
    {m : Fin (n + 2)} (hm : m.1 < seqLen c) :
    partBlock (bddSeqPart A a c) (a (firstDisjointIdx a c) m) = headBlock a c m.1 :=
  (mem_partFinSet_iff.mp (bddSeqPart_mem_partFinSet ha hc)).1.partBlock_eq_of_mem
    (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_finRangeZF_iff.mpr ⟨⟨m.1, hm⟩, rfl⟩)))))
    (mem_headBlock_iff.mpr (Or.inr ⟨m, hm, rfl, rfl⟩))

private lemma partBlock_bddSeqPart_tail (ha : IsGrid A a) {c : ZFSet.{u}} (hc : c ∈ bddSeq n A)
    {i : Fin (n + 2)} (hi : seqLen c ≤ i.1) :
    partBlock (bddSeqPart A a c) (a (firstDisjointIdx a c) i) = tailBlock a c :=
  (mem_partFinSet_iff.mp (bddSeqPart_mem_partFinSet ha hc)).1.partBlock_eq_of_mem
    (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_singleton.mpr rfl)))))
    (mem_tailBlock_iff.mpr ⟨i, hi, rfl⟩)

private lemma partBlock_bddSeqPart_singleton (ha : IsGrid A a) {c w : ZFSet.{u}}
    (hc : c ∈ bddSeq n A) (hwA : w ∈ A) (hwR : w ∉ seqRange c)
    (hwG : w ∉ gridRow a (firstDisjointIdx a c)) : partBlock (bddSeqPart A a c) w = {w} :=
  (mem_partFinSet_iff.mp (bddSeqPart_mem_partFinSet ha hc)).1.partBlock_eq_of_mem
    (mem_union.mpr (Or.inr (mem_singletons_iff.mpr
      ⟨w, mem_sdiff.mpr ⟨hwA, fun hu ↦ (mem_union.mp hu).elim hwR hwG⟩, rfl⟩)))
    (mem_singleton.mpr rfl)

private lemma bddSeqPart_ne_of_len_lt (ha : IsGrid A a) {b c : ZFSet.{u}}
    (hb : b ∈ bddSeq n A) (hc : c ∈ bddSeq n A) (hj : firstDisjointIdx a b = firstDisjointIdx a c)
    (hlt : seqLen b < seqLen c) : bddSeqPart A a b ≠ bddSeqPart A a c := fun hEq ↦ by
  have hcSeq := bddSeq_subset_seq n A hc; have hlen_c := seqLen_le_of_mem_bddSeq hc
  let kIdx : Fin (n + 2) := ⟨seqLen b, by omega⟩
  have hck_mem : seqAt c (seqLen b) ∈ tailBlock a b := by
    rw [← partBlock_bddSeqPart_tail ha hb (i := kIdx) (le_refl _), hEq, hj,
      partBlock_bddSeqPart_head ha hc hlt]
    exact mem_headBlock_iff.mpr (Or.inl rfl)
  exact notMem_empty _ (seqRange_inter_firstDisjointIdx ha hc ▸ mem_inter.mpr
    ⟨seqAt_mem_seqRange_of_lt hcSeq hlt, hj ▸ (mem_sep.mp hck_mem).1⟩)

private lemma bddSeqPart_injOn (ha : IsGrid A a) {b c : ZFSet.{u}}
    (hb : b ∈ bddSeq n A) (hc : c ∈ bddSeq n A)
    (hEq : bddSeqPart A a b = bddSeqPart A a c) : b = c := by
  by_cases hj : firstDisjointIdx a b = firstDisjointIdx a c
  · -- Case 1 (`j_b = j_c`): check agreement below `min (seqLen b) (seqLen c)`, then equal length.
    have hval : ∀ i < min (seqLen b) (seqLen c), seqAt b i = seqAt c i := fun i hi ↦ by
      have hi_b : i < seqLen b := lt_of_lt_of_le hi (min_le_left _ _)
      have hi_c : i < seqLen c := lt_of_lt_of_le hi (min_le_right _ _)
      have hlen_b := seqLen_le_of_mem_bddSeq hb; let iIdx : Fin (n + 2) := ⟨i, by omega⟩
      have hb_in_c : seqAt b i ∈ headBlock a c i := by
        rw [← partBlock_bddSeqPart_head ha hc (m := iIdx) hi_c, ← hj, ← hEq,
          partBlock_bddSeqPart_head ha hb (m := iIdx) hi_b]
        exact mem_headBlock_iff.mpr (Or.inl rfl)
      rcases mem_headBlock_iff.mp hb_in_c with hEqVal | ⟨m, _, _, hGrid⟩
      · exact hEqVal
      · exact (notMem_empty _ (seqRange_inter_firstDisjointIdx ha hb ▸ mem_inter.mpr
          ⟨seqAt_mem_seqRange_of_lt (bddSeq_subset_seq n A hb) hi_b,
            hj.symm ▸ hGrid ▸ gridElem_mem_gridRow (a := a) (firstDisjointIdx a c) m⟩)).elim
    have hlen : seqLen b = seqLen c := by
      rcases lt_trichotomy (seqLen b) (seqLen c) with hlt | heq | hgt
      · exact (bddSeqPart_ne_of_len_lt ha hb hc hj hlt hEq).elim
      · exact heq
      · exact (bddSeqPart_ne_of_len_lt ha hc hb hj.symm hgt hEq.symm).elim
    refine isFunc_ext (isFunc_seqLen_of_mem_bddSeq hb)
      (hlen ▸ isFunc_seqLen_of_mem_bddSeq hc) fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_zfOfNat_iff.mp hx; exact hval i (lt_min hi (hlen ▸ hi))
  · -- Case 2 (`j_b ≠ j_c`): compare `[a j_b (n + 1)]_{π_b}` against `[a j_b (n + 1)]_{π_c}`.
    let jb := firstDisjointIdx a b; let jc := firstDisjointIdx a c
    let iLast : Fin (n + 2) := Fin.last (n + 1)
    let iPen : Fin (n + 2) := ⟨n, Nat.lt_succ_of_le (Nat.le_succ n)⟩
    have hbl_b : partBlock (bddSeqPart A a b) (a jb iLast) = tailBlock a b :=
      partBlock_bddSeqPart_tail ha hb (by have := seqLen_le_of_mem_bddSeq hb; simp [iLast]; omega)
    have hPen_mem : a jb iPen ∈ tailBlock a b :=
      mem_tailBlock_iff.mpr ⟨iPen, seqLen_le_of_mem_bddSeq hb, rfl⟩
    have hx_not_jc : a jb iLast ∉ gridRow a jc := fun hxG ↦ notMem_empty _
      (gridRow_inter_eq_empty_of_ne ha hj ▸ mem_inter.mpr ⟨gridElem_mem_gridRow jb iLast, hxG⟩)
    by_cases hxR : a jb iLast ∈ seqRange c
    · obtain ⟨m, hm, hmEq⟩ := (mem_seqRange_iff_exists_lt (bddSeq_subset_seq n A hc)).mp hxR
      have hkc := seqLen_le_of_mem_bddSeq hc; let mIdx : Fin (n + 2) := ⟨m, by omega⟩
      have hbl_c : partBlock (bddSeqPart A a c) (a jb iLast) = headBlock a c m :=
        (mem_partFinSet_iff.mp (bddSeqPart_mem_partFinSet ha hc)).1.partBlock_eq_of_mem
          (mem_union.mpr (Or.inl (mem_union.mpr
            (Or.inl (mem_finRangeZF_iff.mpr ⟨⟨m, hm⟩, rfl⟩)))))
          (mem_headBlock_iff.mpr (Or.inl hmEq.symm))
      have hm_in_tail : a jc mIdx ∈ tailBlock a b := by
        rw [← hbl_b, hEq, hbl_c]; exact mem_headBlock_iff.mpr (Or.inr ⟨mIdx, hm, rfl, rfl⟩)
      exact (notMem_empty _ (gridRow_inter_eq_empty_of_ne ha hj ▸
        mem_inter.mpr ⟨(mem_sep.mp hm_in_tail).1, gridElem_mem_gridRow jc mIdx⟩)).elim
    · have hbl_c := partBlock_bddSeqPart_singleton ha hc (ha.1 jb iLast) hxR hx_not_jc
      have hEqElem : a jb iPen = a jb iLast :=
        mem_singleton.mp ((hbl_b.symm.trans (hEq ▸ hbl_c)) ▸ hPen_mem)
      exact absurd (congrArg Fin.val (ha.2 hEqElem).2) (by simp [iPen, iLast])
end GridConstruction

/-- For every infinite set `A : ZFSet.{u}` and every natural number `n : ℕ`, the set `bddSeq n A`
of sequences in `A` of length at most `n` injects into `partFinSet A`, proved in Zermelo–Fraenkel
set theory without Choice via an `(n + 2) × (n + 2)` grid in `A`. -/
theorem cardLE_bddSeq_partFinSet_of_isInfiniteSet {A : ZFSet.{u}} (hA : IsInfiniteSet A)
    (n : ℕ) : CardLE (bddSeq n A) (partFinSet A) := by
  obtain ⟨a₀, ha₀_mem, ha₀_inj⟩ := hA.exists_inj_fin ((n + 2) * (n + 2))
  have ha : IsGrid A (fun j i ↦ a₀ (finProdFinEquiv (j, i))) :=
    ⟨fun _ _ ↦ ha₀_mem _, fun hEq ↦ Prod.ext_iff.mp (finProdFinEquiv.injective (ha₀_inj hEq))⟩
  exact cardLE_of_injOn (bddSeqPart A fun j i ↦ a₀ (finProdFinEquiv (j, i)))
    (fun _ hc ↦ bddSeqPart_mem_partFinSet ha hc) fun _ hb _ hc hEq ↦ bddSeqPart_injOn ha hb hc hEq

/-! ### 3. Dedekind-Infiniteness Extraction and Finite-Set Sharpness -/

section DedekindExtraction
variable {n : ℕ} {A : ZFSet.{u}} {a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u}}

private def gridBasePart (A : ZFSet.{u}) (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u}) :=
  finRangeZF (n + 2) (gridRow a) ∪ singletons (A \ sUnion (finRangeZF (n + 2) (gridRow a)))

private lemma gridBasePart_mem_partFinSet (ha : IsGrid A a) :
    gridBasePart A a ∈ partFinSet A := by
  let idx0 : Fin (n + 2) := ⟨0, Nat.succ_pos (n + 1)⟩
  have hP_sub : ∀ {P}, P ∈ gridBasePart A a → P ⊆ A := fun hP z hz ↦
    (mem_union.mp hP).elim
      (fun hG ↦ let ⟨j, hj⟩ := mem_finRangeZF_iff.mp hG; gridRow_subset ha j (hj ▸ hz))
      fun hS ↦ let ⟨_, hw, hEq⟩ := mem_singletons_iff.mp hS
        (mem_singleton.mp (hEq ▸ hz)) ▸ (mem_sdiff.mp hw).1
  refine mem_partFinSet_iff.mpr ⟨isSetPartition_iff.mpr ⟨fun P hP ↦ ⟨?_, hP_sub hP⟩,
    ext fun x ↦ ?_, fun P₁ hP₁ P₂ hP₂ x hx₁ hx₂ ↦ ?_⟩, fun P hP ↦ ?_⟩
  · rcases mem_union.mp hP with hG | hS
    · let ⟨j, hj⟩ := mem_finRangeZF_iff.mp hG
      exact fun h0 ↦ notMem_empty (a j idx0) ((hj.trans h0) ▸ gridElem_mem_gridRow j idx0)
    · let ⟨w, _, hw⟩ := mem_singletons_iff.mp hS
      exact fun h0 ↦ notMem_empty w ((hw.symm.trans h0) ▸ mem_singleton.mpr rfl)
  · rw [mem_sUnion]; refine ⟨fun ⟨P, hP, hxP⟩ ↦ hP_sub hP hxP, fun hxA ↦ ?_⟩
    by_cases hxU : x ∈ sUnion (finRangeZF (n + 2) (gridRow a))
    · obtain ⟨P, hP, hxP⟩ := mem_sUnion.mp hxU; exact ⟨P, mem_union.mpr (Or.inl hP), hxP⟩
    · exact ⟨{x}, mem_union.mpr (Or.inr (mem_singletons_iff.mpr
        ⟨x, mem_sdiff.mpr ⟨hxA, hxU⟩, rfl⟩)), mem_singleton.mpr rfl⟩
  · rcases mem_union.mp hP₁ with hG₁ | hS₁ <;> rcases mem_union.mp hP₂ with hG₂ | hS₂
    · obtain ⟨j₁, rfl⟩ := mem_finRangeZF_iff.mp hG₁; obtain ⟨j₂, rfl⟩ := mem_finRangeZF_iff.mp hG₂
      by_contra hne; exact notMem_empty x (gridRow_inter_eq_empty_of_ne ha
        (fun hj ↦ hne (congrArg (gridRow a) hj)) ▸ mem_inter.mpr ⟨hx₁, hx₂⟩)
    · obtain ⟨w₂, hw₂, rfl⟩ := mem_singletons_iff.mp hS₂
      exact ((mem_sdiff.mp hw₂).2 (mem_singleton.mp hx₂ ▸ mem_sUnion.mpr ⟨P₁, hG₁, hx₁⟩)).elim
    · obtain ⟨w₁, hw₁, rfl⟩ := mem_singletons_iff.mp hS₁
      exact ((mem_sdiff.mp hw₁).2 (mem_singleton.mp hx₁ ▸ mem_sUnion.mpr ⟨P₂, hG₂, hx₂⟩)).elim
    · rcases mem_singletons_iff.mp hS₁, mem_singletons_iff.mp hS₂ with ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
      rw [← mem_singleton.mp hx₁, ← mem_singleton.mp hx₂]
  · rcases mem_union.mp hP with hG | hS
    · obtain ⟨j, rfl⟩ := mem_finRangeZF_iff.mp hG; exact isFiniteSet_finRangeZF (n + 2) (a j)
    · obtain ⟨w, _, rfl⟩ := mem_singletons_iff.mp hS; exact isFiniteSet_singleton w

private lemma partBlock_gridBasePart_gridElem (ha : IsGrid A a) (j i : Fin (n + 2)) :
    partBlock (gridBasePart A a) (a j i) = gridRow a j :=
  (mem_partFinSet_iff.mp (gridBasePart_mem_partFinSet ha)).1.partBlock_eq_of_mem
    (mem_union.mpr (Or.inl (mem_finRangeZF_iff.mpr ⟨j, rfl⟩))) (gridElem_mem_gridRow j i)

private lemma bddSeqPart_ne_gridBasePart (ha : IsGrid A a) {c : ZFSet.{u}}
    (hc : c ∈ bddSeq n A) : bddSeqPart A a c ≠ gridBasePart A a := fun hEq ↦ by
  let jc := firstDisjointIdx a c; let idx0 : Fin (n + 2) := ⟨0, Nat.succ_pos (n + 1)⟩
  let idx1 : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩
  rcases Nat.eq_zero_or_pos (seqLen c) with hk0 | hkpos
  · have hR0 : seqRange c = ∅ :=
      eq_empty_of_seqLen_eq_zero (bddSeq_subset_seq n A hc) hk0 ▸ seqRange_empty
    let j : Fin (n + 2) := if jc = idx0 then idx1 else idx0
    have hj_ne : j ≠ jc := by
      dsimp only [j]; split_ifs with h <;> [rw [h]; exact Ne.symm h]
      exact fun heq ↦ absurd (congrArg Fin.val heq) (by simp [idx0, idx1])
    have hnotG : a j idx0 ∉ gridRow a jc := fun hxG ↦ notMem_empty _
      (gridRow_inter_eq_empty_of_ne ha hj_ne ▸ mem_inter.mpr ⟨gridElem_mem_gridRow j idx0, hxG⟩)
    have hbl_c := partBlock_bddSeqPart_singleton ha hc (ha.1 j idx0) (hR0 ▸ notMem_empty _) hnotG
    have h1_mem : a j idx1 ∈ ({a j idx0} : ZFSet.{u}) := by
      rw [← hbl_c, hEq, partBlock_gridBasePart_gridElem ha j idx0]
      exact gridElem_mem_gridRow j idx1
    exact absurd (congrArg Fin.val (ha.2 (mem_singleton.mp h1_mem)).2) (by simp [idx0, idx1])
  · have hc0_grid : seqAt c 0 ∈ gridRow a jc := by
      rw [← partBlock_gridBasePart_gridElem ha jc idx0, ← hEq,
        partBlock_bddSeqPart_head ha hc (m := idx0) hkpos]
      exact mem_headBlock_iff.mpr (Or.inl rfl)
    exact notMem_empty _ (seqRange_inter_firstDisjointIdx ha hc ▸ mem_inter.mpr
      ⟨seqAt_mem_seqRange_of_lt (bddSeq_subset_seq n A hc) hkpos, hc0_grid⟩)

private noncomputable def iterSeq (A : ZFSet.{u}) (a : Fin (n + 2) → Fin (n + 2) → ZFSet.{u})
    (g : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => zfEval g (gridBasePart A a) | k + 1 => zfEval g (bddSeqPart A a (iterSeq A a g k))

private lemma iterSeq_mem (ha : IsGrid A a) {g : ZFSet.{u}}
    (hg : IsZFInjection (partFinSet A) (bddSeq n A) g) : ∀ k : ℕ, iterSeq A a g k ∈ bddSeq n A
  | 0 => zfEval_mem (isZFInjection_iff.mp hg).1 (gridBasePart_mem_partFinSet ha)
  | k + 1 => zfEval_mem (isZFInjection_iff.mp hg).1
      (bddSeqPart_mem_partFinSet ha (iterSeq_mem ha hg k))

private lemma iterSeq_injective (ha : IsGrid A a) {g : ZFSet.{u}}
    (hg : IsZFInjection (partFinSet A) (bddSeq n A) g) : Function.Injective (iterSeq A a g) := by
  have hlt_ne : ∀ k₁ k₂ : ℕ, k₁ < k₂ → iterSeq A a g k₁ ≠ iterSeq A a g k₂ := by
    intro k₁; induction k₁ with
    | zero =>
      rintro (_ | m) hlt hEq; · omega
      exact bddSeqPart_ne_gridBasePart ha (iterSeq_mem ha hg m) (zfEval_inj_of_isZFInjection hg
        (gridBasePart_mem_partFinSet ha) (bddSeqPart_mem_partFinSet ha (iterSeq_mem ha hg m))
        hEq).symm
    | succ k₁ ih =>
      rintro (_ | m) hlt hEq; · omega
      exact ih m (Nat.lt_of_succ_lt_succ hlt) (bddSeqPart_injOn ha
        (iterSeq_mem ha hg k₁) (iterSeq_mem ha hg m) (zfEval_inj_of_isZFInjection hg
          (bddSeqPart_mem_partFinSet ha (iterSeq_mem ha hg k₁))
          (bddSeqPart_mem_partFinSet ha (iterSeq_mem ha hg m)) hEq))
  intro k₁ k₂ hEq; rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact (hlt_ne k₁ k₂ hlt hEq).elim
  · exact heq
  · exact (hlt_ne k₂ k₁ hgt hEq.symm).elim

private lemma exists_seqRange_sdiff_ne_empty {prev : ZFSet.{u}} {s : ℕ → ZFSet.{u}}
    (hs_mem : ∀ l, s l ∈ bddSeq n A) (hs_inj : Function.Injective s)
    (hprev : IsFiniteSet prev) : ∃ l : ℕ, seqRange (s l) \ prev ≠ ∅ := by
  by_contra hAll
  have hs_prev : ∀ l : ℕ, s l ∈ bddSeq n prev := fun l ↦ by
    obtain ⟨k, hkn, hk⟩ := mem_bddSeq_iff.mp (hs_mem l)
    refine mem_bddSeq_iff.mpr ⟨k, hkn, ⟨fun p hp ↦ ?_, hk.2⟩⟩
    obtain ⟨x, hx, y, _, rfl⟩ := mem_prod.mp (hk.1 hp)
    refine pair_mem_prod.mpr ⟨hx, by_contra fun hnot ↦ notMem_empty y ?_⟩
    exact Classical.not_not.mp (fun hne ↦ hAll ⟨l, hne⟩) ▸
      mem_sdiff.mpr ⟨mem_seqRange_iff.mpr ⟨x, hp⟩, hnot⟩
  exact isInfiniteSet_iff.mp (isDedekindInfinite_iff.mpr (cardLE_of_injOn (fun z ↦ s (natOfZF z))
    (fun _ _ ↦ hs_prev _) fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      rw [← zfOfNat_natOfZF_of_mem_omega hz₁, hs_inj hEq,
        zfOfNat_natOfZF_of_mem_omega hz₂])).isInfiniteSet (hprev.bddSeq n)

private noncomputable def freshSeqIdx (s : ℕ → ZFSet.{u}) (prev : ZFSet.{u}) : ℕ := by
  classical exact if h : ∃ l : ℕ, seqRange (s l) \ prev ≠ ∅ then Nat.find h else 0

private noncomputable def freshPosIdx (c prev : ZFSet.{u}) : ℕ := by
  classical exact if h : ∃ p : ℕ, p < seqLen c ∧ seqAt c p ∉ prev then Nat.find h else 0

private noncomputable abbrev nextFreshElem (s : ℕ → ZFSet.{u}) (prev : ZFSet.{u}) : ZFSet.{u} :=
  seqAt (s (freshSeqIdx s prev)) (freshPosIdx (s (freshSeqIdx s prev)) prev)

@[simp] private lemma freshPosIdx_empty (c : ZFSet.{u}) : freshPosIdx c ∅ = 0 := by
  classical
  by_cases h : ∃ p : ℕ, p < seqLen c ∧ seqAt c p ∉ (∅ : ZFSet.{u})
  · simp only [freshPosIdx, h, ↓reduceDIte, Nat.find_eq_zero]
    obtain ⟨p, hp, _⟩ := h; exact ⟨Nat.zero_lt_of_lt hp, notMem_empty _⟩
  · simp only [freshPosIdx, h, ↓reduceDIte]

private lemma nextFreshElem_spec {prev : ZFSet.{u}} {s : ℕ → ZFSet.{u}}
    (hs_mem : ∀ l, s l ∈ bddSeq n A) (hs_inj : Function.Injective s)
    (hprev : IsFiniteSet prev) : nextFreshElem s prev ∈ A ∧ nextFreshElem s prev ∉ prev := by
  classical
  have hex₁ := exists_seqRange_sdiff_ne_empty hs_mem hs_inj hprev
  let i := freshSeqIdx s prev; have hsi_ne : seqRange (s i) \ prev ≠ ∅ := by
    rw [show i = Nat.find hex₁ by simp [i, freshSeqIdx, hex₁]]; exact Nat.find_spec hex₁
  have hex₂ : ∃ p : ℕ, p < seqLen (s i) ∧ seqAt (s i) p ∉ prev := by
    rcases eq_empty_or_nonempty (seqRange (s i) \ prev) with h0 | ⟨y, hy⟩
    · exact (hsi_ne h0).elim
    · obtain ⟨p, hp, rfl⟩ := (mem_seqRange_iff_exists_lt
        (bddSeq_subset_seq n A (hs_mem i))).mp (mem_sdiff.mp hy).1
      exact ⟨p, hp, (mem_sdiff.mp hy).2⟩
  have hj_spec : freshPosIdx (s i) prev < seqLen (s i) ∧
      seqAt (s i) (freshPosIdx (s i) prev) ∉ prev := by
    rw [show freshPosIdx (s i) prev = Nat.find hex₂ by simp [freshPosIdx, hex₂]]
    exact Nat.find_spec hex₂
  exact ⟨seqAt_mem_of_lt (bddSeq_subset_seq n A (hs_mem i)) hj_spec.1, hj_spec.2⟩

private noncomputable def extractedSeq (s : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u} :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
    nextFreshElem s (finRangeZF k fun m : Fin k ↦ rec m.1 m.2)

private lemma extractedSeq_zero {s : ℕ → ZFSet.{u}}
    (hs_mem : ∀ l, s l ∈ bddSeq n A) (hs_inj : Function.Injective s) :
    extractedSeq s 0 =
      @ite _ (s 0 = ∅) (Classical.propDecidable _) (seqAt (s 1) 0) (seqAt (s 0) 0) := by
  classical
  have hne : ∀ {c}, c ∈ seq A → c ≠ ∅ → seqRange c \ ∅ ≠ ∅ := fun hc hne h0 ↦
    notMem_empty _ (h0 ▸ mem_sdiff.mpr ⟨seqAt_mem_seqRange_of_lt hc
      (Nat.pos_of_ne_zero fun hz ↦ hne (eq_empty_of_seqLen_eq_zero hc hz)), notMem_empty _⟩)
  rw [extractedSeq, WellFounded.fix_eq]
  change nextFreshElem s ∅ = if s 0 = ∅ then seqAt (s 1) 0 else seqAt (s 0) 0
  by_cases hs0 : s 0 = ∅
  · have hR1 := hne (bddSeq_subset_seq n A (hs_mem 1))
      fun h1 ↦ absurd (hs_inj (hs0.trans h1.symm)) (by decide)
    have hex₁ : ∃ l : ℕ, seqRange (s l) \ ∅ ≠ ∅ := ⟨1, hR1⟩
    have hi1 : freshSeqIdx s ∅ = 1 := by
      simp only [freshSeqIdx, hex₁, ↓reduceDIte]
      refine le_antisymm (Nat.find_min' hex₁ hR1) (Nat.pos_of_ne_zero fun hf0 ↦ ?_)
      have hsp := Nat.find_spec hex₁; rw [hf0, hs0, seqRange_empty] at hsp
      exact hsp ((eq_empty _).mpr fun _ hz ↦ notMem_empty _ (mem_sdiff.mp hz).1)
    simp [nextFreshElem, hi1, hs0]
  · have hR0 := hne (bddSeq_subset_seq n A (hs_mem 0)) hs0
    have hex₁ : ∃ l : ℕ, seqRange (s l) \ ∅ ≠ ∅ := ⟨0, hR0⟩
    have hi0 : freshSeqIdx s ∅ = 0 := by
      simp only [freshSeqIdx, hex₁, ↓reduceDIte, Nat.find_eq_zero]; exact hR0
    simp [nextFreshElem, hi0, hs0]

private lemma extractedSeq_mem_and_injective {s : ℕ → ZFSet.{u}}
    (hs_mem : ∀ l, s l ∈ bddSeq n A) (hs_inj : Function.Injective s) :
    (∀ k, extractedSeq s k ∈ A) ∧ Function.Injective (extractedSeq s) := by
  classical
  have hpos_mem : ∀ {c}, c ∈ bddSeq n A → c ≠ ∅ → seqAt c 0 ∈ A := fun hc hne ↦
    seqAt_mem_of_lt (bddSeq_subset_seq n A hc) (Nat.pos_of_ne_zero fun hz ↦
      hne (eq_empty_of_seqLen_eq_zero (bddSeq_subset_seq n A hc) hz))
  have hspec : ∀ k : ℕ, extractedSeq s k ∈ A ∧
      extractedSeq s k ∉ finRangeZF k (fun m : Fin k ↦ extractedSeq s m.1) := fun k ↦ by
    rcases k with _ | k
    · refine ⟨?_, notMem_empty _⟩; rw [extractedSeq_zero hs_mem hs_inj]; split_ifs with hs0
      · exact hpos_mem (hs_mem 1) fun h1 ↦ absurd (hs_inj (hs0.trans h1.symm)) (by decide)
      · exact hpos_mem (hs_mem 0) hs0
    · rw [extractedSeq, WellFounded.fix_eq]
      exact nextFreshElem_spec hs_mem hs_inj (isFiniteSet_finRangeZF _ _)
  refine ⟨fun k ↦ (hspec k).1, fun k₁ k₂ hEq ↦ ?_⟩
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact ((hspec k₂).2 (hEq ▸ mem_finRangeZF_iff.mpr ⟨⟨k₁, hlt⟩, rfl⟩)).elim
  · exact heq
  · exact ((hspec k₁).2 (hEq.symm ▸ mem_finRangeZF_iff.mpr ⟨⟨k₂, hgt⟩, rfl⟩)).elim

end DedekindExtraction

/-- If `A : ZFSet.{u}` is infinite and `partFinSet A` injects into `bddSeq n A` for some `n : ℕ`,
then `A` is Dedekind-infinite (`CardLE omega A`), proved in Zermelo–Fraenkel set theory without
Choice by iterating `g ∘ f` from the grid partition `Π_*` and extracting least fresh entries. -/
theorem isDedekindInfinite_of_cardLE_partFinSet_bddSeq {A : ZFSet.{u}} (hA : IsInfiniteSet A)
    {n : ℕ} (hg : CardLE (partFinSet A) (bddSeq n A)) : IsDedekindInfinite A := by
  obtain ⟨g, hgInj⟩ := cardLE_iff.mp hg
  obtain ⟨a₀, ha₀_mem, ha₀_inj⟩ := hA.exists_inj_fin ((n + 2) * (n + 2))
  have ha : IsGrid A (fun j i ↦ a₀ (finProdFinEquiv (j, i))) :=
    ⟨fun _ _ ↦ ha₀_mem _, fun hEq ↦ Prod.ext_iff.mp (finProdFinEquiv.injective (ha₀_inj hEq))⟩
  obtain ⟨haSeq_mem, haSeq_inj⟩ := extractedSeq_mem_and_injective
    (iterSeq_mem ha hgInj) (iterSeq_injective ha hgInj)
  exact isDedekindInfinite_iff.mpr (cardLE_of_injOn
    (fun z ↦ extractedSeq (iterSeq A (fun j i ↦ a₀ (finProdFinEquiv (j, i))) g) (natOfZF z))
    (fun _ _ ↦ haSeq_mem _) fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      rw [← zfOfNat_natOfZF_of_mem_omega hz₁, haSeq_inj hEq, zfOfNat_natOfZF_of_mem_omega hz₂])

/-- For every infinite set `A : ZFSet.{u}` and every natural number `n : ℕ`, `bddSeq n A` has
strictly smaller cardinality than `partFinSet A`
(`|\mathrm{seq}_{\le n}(A)| < |\mathrm{Part}_{\mathrm{fin}}(A)|`). -/
theorem cardLT_bddSeq_partFinSet_of_isInfiniteSet {A : ZFSet.{u}} (hA : IsInfiniteSet A) (n : ℕ) :
    CardLT (bddSeq n A) (partFinSet A) := by
  rw [cardLT_iff_cardLE_and_not_cardLE]
  refine ⟨cardLE_bddSeq_partFinSet_of_isInfiniteSet hA n, fun hg ↦ ?_⟩
  have hDed : IsDedekindInfinite A := isDedekindInfinite_of_cardLE_partFinSet_bddSeq hA hg
  exact (cardLT_seq_partFinSet_of_isDedekindInfinite hDed).not_cardLE
    (hg.trans (CardLE.of_subset (bddSeq_subset_seq n A)))

/-- Concrete witness on `omega`: for every `n : ℕ`, `CardLT (bddSeq n omega) (partFinSet omega)`. -/
theorem cardLT_bddSeq_partFinSet_omega (n : ℕ) :
    CardLT (bddSeq n (omega : ZFSet.{u})) (partFinSet omega) :=
  cardLT_bddSeq_partFinSet_of_isInfiniteSet isDedekindInfinite_omega.isInfiniteSet n

/-- Finite-set sharpness on `zfOfNat 1`: `partFinSet (zfOfNat 1)` has cardinality `1` whereas
`bddSeq 1 (zfOfNat 1)` has cardinality `2` (`∅` and `⟨0⟩`), so `CardLT (partFinSet (zfOfNat 1))
(bddSeq 1 (zfOfNat 1))`. -/
theorem cardLT_partFinSet_bddSeq_one :
    CardLT (partFinSet (zfOfNat.{u} 1)) (bddSeq 1 (zfOfNat.{u} 1)) := by
  rw [partFinSet_eq_partSet_of_isFiniteSet (isFiniteSet_zfOfNat 1)]
  have hp : CardEq (partSet (zfOfNat.{u} 1)) (zfOfNat.{u} 1) := by
    simpa using cardEq_partSet_zfOfNat.{u} 1
  have hb : CardEq (bddSeq 1 (zfOfNat.{u} 1)) (zfOfNat.{u} 2) := by
    simpa using cardEq_bddSeq_zfOfNat.{u} 1 1
  exact (hp.cardLT_congr hb).mpr (cardLT_zfOfNat_of_lt (by decide : 1 < 2))

/-- Consequence of finite-set sharpness: `bddSeq 1 (zfOfNat 1)` does not have strictly smaller
cardinality than `partFinSet (zfOfNat 1)`, showing `IsInfiniteSet A` cannot be omitted. -/
theorem not_cardLT_bddSeq_partFinSet_one :
    ¬ CardLT (bddSeq 1 (zfOfNat.{u} 1)) (partFinSet (zfOfNat.{u} 1)) :=
  cardLT_partFinSet_bddSeq_one.asymm

/-- Empty-set sharpness: for every `n : ℕ`, `bddSeq n ∅` and `partFinSet ∅` both equal `{∅}` and
are therefore equinumerous. -/
theorem cardEq_bddSeq_partFinSet_empty (n : ℕ) :
    CardEq (bddSeq n (∅ : ZFSet.{u})) (partFinSet (∅ : ZFSet.{u})) := by
  have hb : bddSeq n (∅ : ZFSet.{u}) = {∅} := subset_antisymm
    (fun s hs ↦ seq_empty ▸ bddSeq_subset_seq n ∅ hs) fun s hs ↦ by
      rw [mem_singleton.mp hs]
      exact bddSeq_mono (Nat.zero_le n) ∅ (bddSeq_zero ∅ ▸ mem_singleton.mpr rfl)
  rw [hb, partFinSet_empty]

end Papers.arxiv_2312_01333
