module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Some classes of
   subsemimodule spaces", arXiv:2303.00267, https://arxiv.org/abs/2303.00267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2303_00267.Locus

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexamples on Genuine Carriers for Source Discrepancies (Part I)

This module formalizes genuine-carrier counterexamples demonstrating the exact boundary conditions
where four claims in `sass.tex` (`arXiv:2303.00267v1`) require
additional hypotheses:

1. **Compactness and empty-locus condition for finitely generated semimodules** (equation
   `\label{scc}` and Theorem `\label{comp}`): over the Boolean ring `ℕ → ZMod 2` as a cyclic
   module over itself, the distinguished class `fgSubmodules` of proper finitely generated
   submodules has an empty locus `vLocus` for the direct-sum submodule of coordinate singletons,
   and `SubsemimoduleSpace (fgSubmodules (ℕ → ZMod 2) (ℕ → ZMod 2))` fails to be compact
   (`exists_vLocus_eq_empty_ne_top_fgSubmodules`, `finite_and_not_compactSpace_fgSubmodules`).
2. **$T_1$ separation without containment in maximal subsemimodules** (Theorem `\label{t1}`): over
   `ZMod 2` and `Fin 3 → ZMod 2`, the minimal prime space
   `SubsemimoduleSpace (minimalPrimeSubmodules (ZMod 2) (Fin 3 → ZMod 2))` is $T_1$ yet not
   contained in `maximalSubmodules (ZMod 2) (Fin 3 → ZMod 2)`
   (`t1Space_and_not_subset_maximalSubmodules_minimalPrime`).
3. **Noetherian discrete maximal space failing the Artinian property** (Corollary following
   Theorem `\label{t1}`): for the local Noetherian domain `ℤ_{(2)}` viewed as a module over itself,
   `maximalSubmodules` forms a nonempty singleton discrete space, yet `ℤ_{(2)}` is not Artinian
   (`isNoetherian_discreteTopology_and_not_isArtinian_localization_two`).
4. **Minimal prime subsemimodule space failing sobriety** (Corollary 3.11, the first corollary
   following Theorem `\label{sob}`): over `ℚ` and `ℚ × ℚ`,
   `SubsemimoduleSpace (minimalPrimeSubmodules ℚ (ℚ × ℚ))` is an infinite cofinite irreducible
   space with closed singletons, so it is not quasi-sober
   (`not_quasiSober_minimalPrimeSubmodules_rat_prod`).

## Main declarations

- `exists_vLocus_eq_empty_ne_top_fgSubmodules`, `finite_and_not_compactSpace_fgSubmodules`
- `t1Space_and_not_subset_maximalSubmodules_minimalPrime`
- `isNoetherian_discreteTopology_and_not_isArtinian_localization_two`
- `not_quasiSober_minimalPrimeSubmodules_rat_prod`

## Source correspondence

- `sass.tex` (`arXiv:2303.00267v1`):
  - Counterexamples to equation `\label{scc}`, Theorem `\label{comp}`, Theorem `\label{t1}` and
    its corollary, and Corollary 3.11 (the first corollary following Theorem `\label{sob}`).

All results are proved in Lean with standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00267

open PaperLib

private lemma TopologicalSpace.compactSpace_iff_closedSubbasis {X : Type*}
    [t : _root_.TopologicalSpace X] {𝒮 : Set (Set X)}
    (ht : t = PaperLib.TopologicalSpace.closedSubbasisTopology 𝒮) :
    CompactSpace X ↔
      ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → ⋂₀ ℱ = ∅ →
        ∃ 𝒢 : Set (Set X), 𝒢 ⊆ ℱ ∧ 𝒢.Finite ∧ ⋂₀ 𝒢 = ∅ := by
  constructor
  · intro _ ℱ hℱsub hℱemp
    have hopen : ∀ S ∈ ℱ, IsOpen Sᶜ := fun S hS ↦
      PaperLib.TopologicalSpace.isOpen_compl_of_mem_closedSubbasis ht (hℱsub hS)
    have hcover : Set.univ ⊆ ⋃ S ∈ ℱ, Sᶜ := by
      intro x _
      by_contra hx
      have hmem : x ∈ ⋂₀ ℱ := fun S hS ↦ by
        by_contra hxS
        exact hx (Set.mem_biUnion hS hxS)
      rw [hℱemp] at hmem
      exact hmem
    obtain ⟨𝒢, h𝒢sub, h𝒢fin, h𝒢cover⟩ :=
      isCompact_univ.elim_finite_subcover_image (fun S hS ↦ hopen S hS) hcover
    refine ⟨𝒢, h𝒢sub, h𝒢fin, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    obtain ⟨S, hS𝒢, hxSc⟩ := Set.mem_iUnion₂.mp (h𝒢cover (Set.mem_univ x))
    exact hxSc (hx S hS𝒢)
  · intro h
    refine compactSpace_generateFrom
      (ht.trans (PaperLib.TopologicalSpace.closedSubbasisTopology_def 𝒮))
      fun P hPsub hPuniv ↦ ?_
    let ℱ : Set (Set X) := {S ∈ 𝒮 | Sᶜ ∈ P}
    have hℱemp : ⋂₀ ℱ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp (hPuniv.symm ▸ Set.mem_univ x)
      obtain ⟨S, hS𝒮, rfl⟩ := hPsub hUP
      exact hxU (hx S ⟨hS𝒮, hUP⟩)
    obtain ⟨𝒢, h𝒢sub, h𝒢fin, h𝒢emp⟩ := h ℱ (fun _ hS ↦ hS.1) hℱemp
    refine ⟨Set.compl '' 𝒢, fun _ ⟨S, hS𝒢, hEq⟩ ↦ hEq ▸ (h𝒢sub hS𝒢).2, h𝒢fin.image _, ?_⟩
    rw [Set.eq_univ_iff_forall]
    intro x
    by_contra hx
    have hmem : x ∈ ⋂₀ 𝒢 := fun S hS𝒢 ↦ by
      by_contra hxS
      exact hx ⟨Sᶜ, ⟨S, hS𝒢, rfl⟩, hxS⟩
    rw [h𝒢emp] at hmem
    exact hmem

/-! ### Counterexample 1: Non-compact finitely generated submodule space -/

section CounterexampleOne

private lemma boolFun_mul_self (a : ℕ → ZMod 2) : a * a = a := by
  ext n
  have hz : ∀ x : ZMod 2, x * x = x := by decide
  exact hz (a n)

private lemma exists_absorbing_of_subset
    (L : Submodule (ℕ → ZMod 2) (ℕ → ZMod 2))
    (s : Finset (ℕ → ZMod 2)) (hs : (s : Set (ℕ → ZMod 2)) ⊆ L) :
    ∃ g ∈ L, ∀ a ∈ s, a * g = a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, L.zero_mem, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | @insert a s has ih =>
    have haL : a ∈ L := hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    have hsL : (s : Set (ℕ → ZMod 2)) ⊆ L := fun x hx ↦
      hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    obtain ⟨g₀, hg₀L, hg₀⟩ := ih hsL
    let g : ℕ → ZMod 2 := g₀ + (1 - g₀) • a
    have hgL : g ∈ L := L.add_mem hg₀L (L.smul_mem (1 - g₀) haL)
    refine ⟨g, hgL, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · change b * (g₀ + (1 - g₀) * b) = b
      calc b * (g₀ + (1 - g₀) * b)
        _ = b * g₀ + (1 - g₀) * (b * b) := by ring
        _ = b * g₀ + (1 - g₀) * b := by rw [boolFun_mul_self b]
        _ = b := by ring
    · have hbg₀ : b * g₀ = b := hg₀ b hbs
      change b * (g₀ + (1 - g₀) * a) = b
      calc b * (g₀ + (1 - g₀) * a)
        _ = b * g₀ + (b - b * g₀) * a := by ring
        _ = b := by rw [hbg₀]; ring

private lemma iInter_vLocus_fgSubmodules_boolFun_eq_empty :
    (⋂ n : ℕ,
      vLocus (fgSubmodules (ℕ → ZMod 2) (ℕ → ZMod 2))
        (Submodule.span (ℕ → ZMod 2) {Pi.single n (1 : ZMod 2)})) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun L hL ↦ ?_
  have hmem := mem_fgSubmodules_iff.mp L.mem
  obtain ⟨s, hs⟩ := hmem.2
  have hsL : (s : Set (ℕ → ZMod 2)) ⊆ L.toSubmodule := by
    intro a ha
    rw [← hs]
    exact Submodule.subset_span ha
  obtain ⟨g, hgL, hg⟩ := exists_absorbing_of_subset L.toSubmodule s hsL
  have habsorb : ∀ x ∈ L.toSubmodule, x * g = x := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hg y hy
    | zero => exact zero_mul g
    | add x y _ _ ihx ihy => rw [add_mul, ihx, ihy]
    | smul r x _ ihx => rw [smul_eq_mul, mul_assoc, ihx]
  have hg_one : g = 1 := by
    ext n
    have hLn : Submodule.span (ℕ → ZMod 2) {Pi.single n (1 : ZMod 2)} ≤ L.toSubmodule :=
      mem_vLocus_iff.mp (Set.mem_iInter.mp hL n)
    have hen : Pi.single n (1 : ZMod 2) ∈ L.toSubmodule :=
      hLn (Submodule.mem_span_singleton_self _)
    have heq := congrFun (habsorb (Pi.single n (1 : ZMod 2)) hen) n
    simpa [Pi.single_eq_same] using heq
  have h1L : (1 : ℕ → ZMod 2) ∈ L.toSubmodule := hg_one ▸ hgL
  have htop : L.toSubmodule = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦ by
    simpa [smul_eq_mul] using L.toSubmodule.smul_mem x h1L
  exact hmem.1 htop

/-- Over `ℕ → ZMod 2`, the direct sum of the single-coordinate submodules is proper (`≠ ⊤`), yet
its locus in `fgSubmodules (ℕ → ZMod 2) (ℕ → ZMod 2)` is empty. -/
theorem exists_vLocus_eq_empty_ne_top_fgSubmodules :
    ∃ N : Submodule (ℕ → ZMod 2) (ℕ → ZMod 2),
      vLocus (fgSubmodules (ℕ → ZMod 2) (ℕ → ZMod 2)) N = ∅ ∧ N ≠ ⊤ := by
  let R := ℕ → ZMod 2
  let N : Submodule R R := ⨆ n : ℕ, Submodule.span R {Pi.single n (1 : ZMod 2)}
  refine ⟨N, ?_, ?_⟩
  · rw [← iInter_vLocus_eq_vLocus_iSup]
    exact iInter_vLocus_fgSubmodules_boolFun_eq_empty
  · let finSupp : Submodule R R :=
      { carrier := {f : R | ({n : ℕ | f n ≠ 0} : Set ℕ).Finite}
        zero_mem' := by
          change ({n : ℕ | (0 : ℕ → ZMod 2) n ≠ 0} : Set ℕ).Finite
          simp
        add_mem' := fun {f g} hf hg ↦ by
          change ({n : ℕ | (f + g) n ≠ 0} : Set ℕ).Finite
          refine (hf.union hg).subset fun n hn ↦ ?_
          by_contra hfg
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hfg
          apply hn
          change f n + g n = 0
          rw [hfg.1, hfg.2, add_zero]
        smul_mem' := fun r {f} hf ↦ by
          change ({n : ℕ | (r • f) n ≠ 0} : Set ℕ).Finite
          refine hf.subset fun n hn ↦ ?_
          intro hf0
          apply hn
          change r n * f n = 0
          rw [hf0, mul_zero] }
    have hNle : N ≤ finSupp := by
      refine iSup_le fun n ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change ({k : ℕ | (Pi.single n (1 : ZMod 2) : ℕ → ZMod 2) k ≠ 0} : Set ℕ).Finite
      refine (Set.finite_singleton n).subset fun k hk ↦ ?_
      by_contra hkn
      apply hk
      exact Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2) hkn (1 : ZMod 2)
    intro htop
    have h1fin : (1 : R) ∈ finSupp := hNle (htop.symm ▸ Submodule.mem_top)
    change ({n : ℕ | (1 : ℕ → ZMod 2) n ≠ 0} : Set ℕ).Finite at h1fin
    have huniv : ({n : ℕ | (1 : ℕ → ZMod 2) n ≠ 0} : Set ℕ) = Set.univ := by
      ext n
      simp
    rw [huniv] at h1fin
    exact Set.infinite_univ h1fin

/-- Over `ℕ → ZMod 2`, the rank-1 free module is finitely generated, yet the closed-subbasis space
of its proper finitely generated submodules is not compact. -/
theorem finite_and_not_compactSpace_fgSubmodules :
    Module.Finite (ℕ → ZMod 2) (ℕ → ZMod 2) ∧
      ¬ CompactSpace (SubsemimoduleSpace (fgSubmodules (ℕ → ZMod 2) (ℕ → ZMod 2))) := by
  classical
  refine ⟨Module.Finite.self _, fun hcomp ↦ ?_⟩
  let R := ℕ → ZMod 2
  let D := fgSubmodules R R
  let V : ℕ → Set (SubsemimoduleSpace D) := fun n ↦ vLocus D (Submodule.span R {Pi.single n 1})
  let ℱ : Set (Set (SubsemimoduleSpace D)) := Set.range V
  have hℱsub : ℱ ⊆ subsemimoduleClosedSubbasis D := by
    rintro S ⟨n, rfl⟩
    exact mem_subsemimoduleClosedSubbasis_iff.mpr ⟨Submodule.span R {Pi.single n 1}, rfl⟩
  have hℱemp : ⋂₀ ℱ = ∅ := by
    rw [Set.sInter_range]
    exact iInter_vLocus_fgSubmodules_boolFun_eq_empty
  obtain ⟨𝒢, h𝒢sub, h𝒢fin, h𝒢emp⟩ :=
    (TopologicalSpace.compactSpace_iff_closedSubbasis
      (topology_eq_closedSubbasisTopology D)).mp hcomp ℱ hℱsub hℱemp
  have hfin_idx : ∀ ℋ : Set (Set (SubsemimoduleSpace D)),
      ℋ.Finite → ℋ ⊆ ℱ → ∃ t : Finset ℕ, ∀ S ∈ ℋ, ∃ n ∈ t, V n = S := by
    intro ℋ hℋfin
    induction ℋ, hℋfin using Set.Finite.induction_on with
    | empty =>
      intro _
      exact ⟨∅, fun _ hS ↦ False.elim hS⟩
    | insert _ _ ih =>
      intro hsub
      obtain ⟨n, hn⟩ := hsub (Set.mem_insert _ _)
      obtain ⟨t, ht⟩ := ih (fun _ h ↦ hsub (Set.mem_insert_of_mem _ h))
      refine ⟨insert n t, fun T hT ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hT with rfl | hT'
      · exact ⟨n, Finset.mem_insert_self n t, hn⟩
      · obtain ⟨m, hm, hmT⟩ := ht T hT'
        exact ⟨m, Finset.mem_insert_of_mem hm, hmT⟩
  obtain ⟨t, ht⟩ := hfin_idx 𝒢 h𝒢fin h𝒢sub
  let ind : R := fun n ↦ if n ∈ t then (1 : ZMod 2) else 0
  let Lt : Submodule R R := Submodule.span R {ind}
  have hLt_fg : Lt.FG := Submodule.fg_span (Set.finite_singleton ind)
  have hLt_ne : Lt ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Lt := htop.symm ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h1
    let m : ℕ := t.sup id + 1
    have hm_not : m ∉ t := by
      intro hm
      have hle : m ≤ t.sup id := Finset.le_sup (f := id) hm
      omega
    have heval := congrFun hr m
    change r m * ind m = 1 at heval
    have hindm : ind m = 0 := ite_eq_right_iff.mpr fun hm ↦ False.elim (hm_not hm)
    rw [hindm, mul_zero] at heval
    exact one_ne_zero heval.symm
  let x : SubsemimoduleSpace D := ⟨Lt, mem_fgSubmodules_iff.mpr ⟨hLt_ne, hLt_fg⟩⟩
  have hx_mem : x ∈ ⋂₀ 𝒢 := by
    intro S hS
    obtain ⟨n, hn, rfl⟩ := ht S hS
    refine mem_vLocus_iff.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    have hsingle : (Pi.single n (1 : ZMod 2) : R) = (Pi.single n (1 : ZMod 2) : R) • ind := by
      ext k
      by_cases hkn : k = n
      · subst hkn
        simp [ind, hn, Pi.single_eq_same]
      · simp [ind, Pi.single_eq_of_ne hkn]
    rw [hsingle]
    exact Lt.smul_mem _ (Submodule.mem_span_singleton_self ind)
  rw [h𝒢emp] at hx_mem
  exact hx_mem

end CounterexampleOne

/-! ### Counterexample 2: $T_1$ space not contained in maximal subsemimodules -/

section CounterexampleTwo

private lemma zmod2_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_submodule_isPrime {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {P : Submodule (ZMod 2) V} (hP : P ≠ ⊤) : P.IsPrime := by
  rw [Submodule.isPrime_iff]
  refine ⟨hP, fun {r x} hrx ↦ ?_⟩
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · exact Or.inr (Submodule.mem_colon_univ_iff.mpr fun y ↦ by
      rw [zero_smul]
      exact P.zero_mem)
  · exact Or.inl (by simpa using hrx)

/-- Over `ZMod 2` and `Fin 3 → ZMod 2`, the minimal prime subsemimodule space is `T1Space`, yet
it is not contained in `maximalSubmodules (ZMod 2) (Fin 3 → ZMod 2)`. -/
theorem t1Space_and_not_subset_maximalSubmodules_minimalPrime :
    T1Space (SubsemimoduleSpace (minimalPrimeSubmodules (ZMod 2) (Fin 3 → ZMod 2))) ∧
      ¬ minimalPrimeSubmodules (ZMod 2) (Fin 3 → ZMod 2) ⊆
          maximalSubmodules (ZMod 2) (Fin 3 → ZMod 2) := by
  let D := minimalPrimeSubmodules (ZMod 2) (Fin 3 → ZMod 2)
  refine ⟨?_, ?_⟩
  · rw [TopologicalSpace.t1Space_iff_of_closedSubbasis (topology_eq_closedSubbasisTopology D)]
    intro x y hxy
    have hx_mem : vLocus D x.toSubmodule ∈ subsemimoduleClosedSubbasis D :=
      mem_subsemimoduleClosedSubbasis_iff.mpr ⟨x.toSubmodule, rfl⟩
    have hy_in : y ∈ vLocus D x.toSubmodule :=
      hxy (vLocus D x.toSubmodule) hx_mem (mem_vLocus_iff.mpr le_rfl)
    have hle : x.toSubmodule ≤ y.toSubmodule := mem_vLocus_iff.mp hy_in
    have hx_atom : IsAtom x.toSubmodule := (mem_minimalPrimeSubmodules_iff.mp x.mem).1
    have hy_atom : IsAtom y.toSubmodule := (mem_minimalPrimeSubmodules_iff.mp y.mem).1
    exact SubsemimoduleSpace.ext ((hy_atom.le_iff_eq hx_atom.ne_bot).mp hle)
  · intro hsub
    let e0 : Fin 3 → ZMod 2 := Pi.single 0 1
    let e1 : Fin 3 → ZMod 2 := Pi.single 1 1
    let e2 : Fin 3 → ZMod 2 := Pi.single 2 1
    let P : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e0}
    let Q : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {e0, e1}
    have he1_not_P : e1 ∉ P := by
      intro he1
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp he1
      have h1 := congrFun hr 1
      have h10 : (0 : ZMod 2) = 1 := by simp [e0, e1] at h1
      exact one_ne_zero h10.symm
    have hP_ne_top : P ≠ ⊤ := fun htop ↦ he1_not_P (htop.symm ▸ Submodule.mem_top)
    have hP_atom : IsAtom P := by
      refine ⟨fun hbot ↦ ?_, fun K hKP ↦ ?_⟩
      · have he0 : e0 ∈ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
          hbot ▸ Submodule.mem_span_singleton_self e0
        have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).mp he0) 0
        have h10 : (1 : ZMod 2) = 0 := by simp [e0] at h0
        exact one_ne_zero h10
      · by_contra hKbot
        have hne : ∃ v ∈ K, v ≠ 0 := by
          by_contra hv
          push Not at hv
          exact hKbot (eq_bot_iff.mpr fun v hvK ↦ (Submodule.mem_bot (ZMod 2)).mpr (hv v hvK))
        obtain ⟨v, hvK, hv0⟩ := hne
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hKP.le hvK)
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · exact hv0 (by simpa using hr.symm)
        · rw [one_smul] at hr
          have he0K : e0 ∈ K := hr ▸ hvK
          exact hKP.ne (le_antisymm hKP.le
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0K)))
    have hP_mem : P ∈ D := mem_minimalPrimeSubmodules_iff.mpr
      ⟨hP_atom, zmod2_submodule_isPrime hP_ne_top⟩
    have hP_coat : IsCoatom P := mem_maximalSubmodules_iff.mp (hsub hP_mem)
    have hPQ : P < Q := by
      refine lt_of_le_of_ne (Submodule.span_mono (by simp)) fun hEq ↦ ?_
      exact he1_not_P (hEq ▸ Submodule.subset_span (by simp))
    have hQ_top : Q = ⊤ := hP_coat.2 Q hPQ
    have he2Q : e2 ∈ Q := hQ_top.symm ▸ Submodule.mem_top
    have hcoord2 : ∀ v ∈ Q, v 2 = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · simp [e0]
        · simp [e1]
      | zero => rfl
      | add x y _ _ ihx ihy => simp [ihx, ihy]
      | smul r x _ ihx => simp [ihx]
    have h20 : e2 2 = 0 := hcoord2 e2 he2Q
    have h10 : (1 : ZMod 2) = 0 := by simp [e2] at h20
    exact one_ne_zero h10

end CounterexampleTwo

/-! ### Counterexample 3: Noetherian discrete maximal space that is not Artinian -/

section CounterexampleThree

/-- The principal ideal `(2) ⊆ ℤ` is prime. -/
theorem isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)

/-- The localization `ℤ_{(2)}` is a Noetherian ring whose maximal submodule space is nonempty and
discrete, yet `ℤ_{(2)}` is not Artinian. -/
theorem isNoetherian_discreteTopology_and_not_isArtinian_localization_two :
    let R := @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int
    IsNoetherian R R ∧
      DiscreteTopology (SubsemimoduleSpace (maximalSubmodules R R)) ∧
      (maximalSubmodules R R).Nonempty ∧
      ¬ IsArtinian R R := by
  intro R
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : P.IsPrime := isPrime_span_two_int
  have hNoeth : IsNoetherian R R :=
    IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have hSub : Subsingleton (SubsemimoduleSpace (maximalSubmodules R R)) := by
    refine ⟨fun L₁ L₂ ↦ SubsemimoduleSpace.ext ?_⟩
    have h₁ : Ideal.IsMaximal (L₁.toSubmodule : Ideal R) :=
      Ideal.isMaximal_def.mpr (mem_maximalSubmodules_iff.mp L₁.mem)
    have h₂ : Ideal.IsMaximal (L₂.toSubmodule : Ideal R) :=
      Ideal.isMaximal_def.mpr (mem_maximalSubmodules_iff.mp L₂.mem)
    rw [IsLocalRing.eq_maximalIdeal h₁, IsLocalRing.eq_maximalIdeal h₂]
  have hDisc : DiscreteTopology (SubsemimoduleSpace (maximalSubmodules R R)) :=
    @Subsingleton.discreteTopology _ _ hSub
  have hNe : (maximalSubmodules R R).Nonempty :=
    ⟨IsLocalRing.maximalIdeal R,
      mem_maximalSubmodules_iff.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal R))⟩
  refine ⟨hNoeth, hDisc, hNe, fun hArt ↦ ?_⟩
  let π : R := algebraMap ℤ R 2
  let f : ℕ → Submodule R R := fun n ↦ Ideal.span {π ^ n}
  have hf_anti : ∀ n : ℕ, f (n + 1) ≤ f n := by
    intro n
    change Ideal.span {π ^ (n + 1)} ≤ Ideal.span {π ^ n}
    rw [Ideal.span_le, Set.singleton_subset_iff, pow_succ']
    exact Ideal.mul_mem_left _ π (Ideal.subset_span rfl)
  have hf_strict : ∀ n : ℕ, ¬ f n ≤ f (n + 1) := by
    intro n hle
    have hmem : π ^ n ∈ Ideal.span {π ^ (n + 1)} := hle (Ideal.subset_span rfl)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl u
    have hmul := congrArg (algebraMap ℤ R (s : ℤ) * ·) hu
    have hspec : algebraMap ℤ R (s : ℤ) * IsLocalization.mk' R a s = algebraMap ℤ R a :=
      IsLocalization.mk'_spec' R a s
    have hlhs : algebraMap ℤ R (s : ℤ) * π ^ n = algebraMap ℤ R ((s : ℤ) * 2 ^ n) := by
      simp [π, map_mul, map_pow]
    have hrhs : algebraMap ℤ R (s : ℤ) * (π ^ (n + 1) * IsLocalization.mk' R a s) =
        algebraMap ℤ R (2 ^ (n + 1) * a) := by
      calc algebraMap ℤ R (s : ℤ) * (π ^ (n + 1) * IsLocalization.mk' R a s)
        _ = π ^ (n + 1) * (algebraMap ℤ R (s : ℤ) * IsLocalization.mk' R a s) := by ring
        _ = π ^ (n + 1) * algebraMap ℤ R a := by rw [hspec]
        _ = algebraMap ℤ R (2 ^ (n + 1) * a) := by simp [π, map_mul, map_pow]
    rw [hlhs, hrhs] at hmul
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
    have hint : (s : ℤ) * 2 ^ n = 2 ^ (n + 1) * a := hinj hmul
    have h2pow : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
    have hs_eq : (s : ℤ) = 2 * a := by
      apply mul_right_cancel₀ h2pow
      calc (s : ℤ) * 2 ^ n = 2 ^ (n + 1) * a := hint
        _ = (2 * a) * 2 ^ n := by rw [pow_succ']; ring
    have hsP : (s : ℤ) ∈ P := Ideal.mem_span_singleton.mpr ⟨a, hs_eq⟩
    exact s.2 hsP
  have hf_antitone : Antitone f := antitone_nat_of_succ_le hf_anti
  let g : ℕ →o (Submodule R R)ᵒᵈ :=
    { toFun := fun n ↦ OrderDual.toDual (f n)
      monotone' := fun _ _ hmn ↦ hf_antitone hmn }
  obtain ⟨n, hn⟩ := @IsArtinian.monotone_stabilizes R R _ _ _ hArt g
  have heq : f n = f (n + 1) := OrderDual.ofDual.injective (hn (n + 1) (Nat.le_succ n))
  exact hf_strict n (le_of_eq heq)

end CounterexampleThree

/-! ### Counterexample 4: Minimal prime subsemimodule space failing sobriety -/

section CounterexampleFour

/-- Every proper submodule of a vector space over a field is prime. -/
theorem field_submodule_isPrime {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Submodule K V} (hP : P ≠ ⊤) : P.IsPrime := by
  rw [Submodule.isPrime_iff]
  refine ⟨hP, fun {r x} hrx ↦ ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inr (Submodule.mem_colon_univ_iff.mpr fun y ↦ by
      rw [hr0, zero_smul]
      exact P.zero_mem)
  · have hmem : r⁻¹ • (r • x) ∈ P := P.smul_mem r⁻¹ hrx
    rw [inv_smul_smul₀ hr0] at hmem
    exact Or.inl hmem

/-- The submodule spanned by a nonzero vector over a field is an atom in the submodule
lattice. -/
theorem isAtom_span_singleton_field {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : IsAtom (Submodule.span K {v}) := by
  refine ⟨fun hbot ↦ hv ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_span_singleton_self v)),
    fun L hL ↦ ?_⟩
  by_contra hLbot
  have hne : ∃ w ∈ L, w ≠ 0 := by
    by_contra hw
    push Not at hw
    exact hLbot (eq_bot_iff.mpr fun w hwL ↦ (Submodule.mem_bot K).mpr (hw w hwL))
  obtain ⟨w, hwL, hw0⟩ := hne
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL.le hwL)
  have hc0 : c ≠ 0 := fun h0 ↦ hw0 (by simpa [h0] using hc.symm)
  have hvL : v ∈ L := by
    have hmem : c⁻¹ • w ∈ L := L.smul_mem c⁻¹ hwL
    rwa [← hc, inv_smul_smul₀ hc0] at hmem
  exact hL.ne (le_antisymm hL.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)))

/-- Every line `ℚ ∙ (1, a)` in `ℚ × ℚ` belongs to `minimalPrimeSubmodules ℚ (ℚ × ℚ)`. -/
theorem ratProd_line_mem_minimalPrime (a : ℚ) :
    Submodule.span ℚ {((1 : ℚ), a)} ∈ minimalPrimeSubmodules ℚ (ℚ × ℚ) := by
  have hv : ((1 : ℚ), a) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hne : Submodule.span ℚ {((1 : ℚ), a)} ≠ ⊤ := by
    intro htop
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ {((1 : ℚ), a)} :=
      htop.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h01
    have hfst : c = 0 := by simpa using congrArg Prod.fst hc
    have hsnd : c * a = 1 := by simpa using congrArg Prod.snd hc
    rw [hfst, zero_mul] at hsnd
    exact zero_ne_one hsnd
  exact mem_minimalPrimeSubmodules_iff.mpr
    ⟨isAtom_span_singleton_field hv, field_submodule_isPrime hne⟩

private lemma infinite_minimalPrime_ratProd :
    Infinite (SubsemimoduleSpace (minimalPrimeSubmodules ℚ (ℚ × ℚ))) := by
  let f : ℚ → SubsemimoduleSpace (minimalPrimeSubmodules ℚ (ℚ × ℚ)) :=
    fun a ↦ ⟨Submodule.span ℚ {((1 : ℚ), a)}, ratProd_line_mem_minimalPrime a⟩
  refine Infinite.of_injective f fun a b hab ↦ ?_
  have hsub : (f a).toSubmodule = (f b).toSubmodule :=
    congrArg SubsemimoduleSpace.toSubmodule hab
  dsimp only [f] at hsub
  have hmem : ((1 : ℚ), a) ∈ Submodule.span ℚ {((1 : ℚ), b)} := by
    rw [← hsub]
    exact Submodule.mem_span_singleton_self ((1 : ℚ), a)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hfst : c = 1 := by simpa using congrArg Prod.fst hc
  have hsnd : c * b = a := by simpa using congrArg Prod.snd hc
  simpa [hfst] using hsnd.symm

private lemma vLocus_minimalPrime_ratProd_eq_univ_or_finite (N : Submodule ℚ (ℚ × ℚ)) :
    vLocus (minimalPrimeSubmodules ℚ (ℚ × ℚ)) N = Set.univ ∨
      (vLocus (minimalPrimeSubmodules ℚ (ℚ × ℚ)) N).Finite := by
  by_cases hN : N = ⊥
  · left
    rw [hN, vLocus_bot]
  · right
    have hne : ∃ v ∈ N, v ≠ 0 := by
      by_contra hv
      push Not at hv
      exact hN (eq_bot_iff.mpr fun v hvN ↦ (Submodule.mem_bot ℚ).mpr (hv v hvN))
    obtain ⟨v, hvN, hv0⟩ := hne
    have hspan_ne : Submodule.span ℚ {v} ≠ ⊥ := fun hbot ↦
      hv0 ((Submodule.mem_bot ℚ).mp (hbot ▸ Submodule.mem_span_singleton_self v))
    have hspan_le : Submodule.span ℚ {v} ≤ N :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvN)
    refine Set.Subsingleton.finite fun L₁ hL₁ L₂ hL₂ ↦ ?_
    have h₁ : L₁.toSubmodule = Submodule.span ℚ {v} :=
      ((mem_minimalPrimeSubmodules_iff.mp L₁.mem).1.le_iff_eq hspan_ne).mp
        (hspan_le.trans (mem_vLocus_iff.mp hL₁)) |>.symm
    have h₂ : L₂.toSubmodule = Submodule.span ℚ {v} :=
      ((mem_minimalPrimeSubmodules_iff.mp L₂.mem).1.le_iff_eq hspan_ne).mp
        (hspan_le.trans (mem_vLocus_iff.mp hL₂)) |>.symm
    exact SubsemimoduleSpace.ext (h₁.trans h₂.symm)

/-- Over `ℚ` and `ℚ × ℚ`, the space of minimal prime subsemimodules is not quasi-sober. -/
theorem not_quasiSober_minimalPrimeSubmodules_rat_prod :
    ¬ QuasiSober (SubsemimoduleSpace (minimalPrimeSubmodules ℚ (ℚ × ℚ))) := by
  classical
  let D := minimalPrimeSubmodules ℚ (ℚ × ℚ)
  let _ : Infinite (SubsemimoduleSpace D) := infinite_minimalPrime_ratProd
  have hbasis_fin :
      ∀ W ∈ TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D),
        W = Set.univ ∨ W.Finite := by
    intro W hW
    obtain ⟨ℱ, hℱsub, hℱfin, rfl⟩ := TopologicalSpace.mem_closedBasisOfSubbasis_iff.mp hW
    by_cases huniv : (Set.univ : Set (SubsemimoduleSpace D)) ∈ ℱ
    · left
      exact Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem huniv)
    · right
      refine hℱfin.sUnion fun S hS ↦ ?_
      obtain ⟨N, hN⟩ := mem_subsemimoduleClosedSubbasis_iff.mp (hℱsub hS)
      subst hN
      rcases vLocus_minimalPrime_ratProd_eq_univ_or_finite N with hEq | hFin
      · exact False.elim (huniv (hEq ▸ hS))
      · exact hFin
  have hclosed_fin :
      ∀ C : Set (SubsemimoduleSpace D), IsClosed C → C ≠ Set.univ → C.Finite := by
    intro C hC hCne
    have hEq := TopologicalSpace.isClosed_eq_sInter_closedBasisOfSubbasis
      (topology_eq_closedSubbasisTopology D) hC
    have hex : ∃ W ∈ TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D),
        C ⊆ W ∧ W ≠ Set.univ := by
      by_contra hno
      push Not at hno
      apply hCne
      rw [hEq]
      exact Set.eq_univ_of_forall fun x W hW ↦ (hno W hW.1 hW.2) ▸ Set.mem_univ x
    obtain ⟨W, hW, hCW, hWne⟩ := hex
    exact ((hbasis_fin W hW).resolve_left hWne).subset hCW
  have hirr : IsIrreducible (Set.univ : Set (SubsemimoduleSpace D)) := by
    refine ⟨⟨⟨Submodule.span ℚ {((1 : ℚ), (0 : ℚ))}, ratProd_line_mem_minimalPrime 0⟩,
        trivial⟩,
      isPreirreducible_iff_isClosed_union_isClosed.mpr fun C₁ C₂ hC₁ hC₂ huniv ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have h1ne : C₁ ≠ Set.univ := fun h ↦ hnot.1 (h ▸ Set.Subset.rfl)
    have h2ne : C₂ ≠ Set.univ := fun h ↦ hnot.2 (h ▸ Set.Subset.rfl)
    have hfin : (Set.univ : Set (SubsemimoduleSpace D)).Finite :=
      ((hclosed_fin C₁ hC₁ h1ne).union (hclosed_fin C₂ hC₂ h2ne)).subset huniv
    exact Set.infinite_univ hfin
  intro hqs
  obtain ⟨x, hx⟩ := hqs.sober hirr isClosed_univ
  have hvloc : vLocus D x.toSubmodule = ({x} : Set (SubsemimoduleSpace D)) := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hle : x.toSubmodule ≤ y.toSubmodule := mem_vLocus_iff.mp hy
      have hx_atom : IsAtom x.toSubmodule := (mem_minimalPrimeSubmodules_iff.mp x.mem).1
      have hy_atom : IsAtom y.toSubmodule := (mem_minimalPrimeSubmodules_iff.mp y.mem).1
      exact Set.mem_singleton_iff.mpr
        (SubsemimoduleSpace.ext ((hy_atom.le_iff_eq hx_atom.ne_bot).mp hle)).symm
    · rw [Set.mem_singleton_iff.mp hy]
      exact mem_vLocus_iff.mpr le_rfl
  have hsing_closed : IsClosed ({x} : Set (SubsemimoduleSpace D)) := by
    rw [← hvloc]
    exact isClosed_vLocus D x.toSubmodule
  have hcl : closure ({x} : Set (SubsemimoduleSpace D)) = Set.univ :=
    isGenericPoint_def.mp hx
  rw [hsing_closed.closure_eq] at hcl
  have hfin_univ : (Set.univ : Set (SubsemimoduleSpace D)).Finite := by
    rw [← hcl]
    exact Set.finite_singleton x
  exact Set.infinite_univ hfin_univ

end CounterexampleFour

end Papers.arxiv_2303_00267
