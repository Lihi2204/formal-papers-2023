module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2307_09500.FockInner

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Site-Flavor Exchange, `SU(N)` Generators, and Heisenberg Bond Operators (Eq. (17))

This module defines the site-flavor permutation operator `siteFlavorSwapOp` (`P_{ij} n_i n_j`),
orthonormal traceless Hermitian `SU(N)` generators `SUNGenerators` (`gellMannGenerators`), proves
the completeness identity
`∑_r [λ^{(r)}]_{ab} [λ^{(r)}]_{cd} = (1/2)(δ_{ad}δ_{bc} - (1/N)δ_{ab}δ_{cd})`,
establishes the exact `SU(N)` Heisenberg exchange identity
`J_{ij}(λ_i · λ_j - ((N-1)/(2N)) n_i n_j) = (J_{ij}/2)(P_{ij} - 1) n_i n_j` on the
no-double-occupancy subspace (Eq. (17)), and computes the exact off-diagonal matrix elements
`⟨σ | J_{ij} | τ⟩ = -J_{ij}/2` on signed permutation states.

## Main declarations

* `swapSiteModes`, `siteFlavorOpt`, `siteFlavorSwapOp`, `siteFlavorSwapOp_fockBasis`,
  `fockInner_siteFlavorSwapOp`, `siteFlavorSwapOp_signedPermState`: site-flavor permutation.
* `SUNGenerators`, `gellMannGenerators`, `sunGenerators_completeness`: orthonormal `SU(N)`
  generators and completeness relation.
* `sunGenReOp`, `sunGenImOp`, `heisenbergDotOp`, `heisenbergBondOp`,
  `heisenbergBondOp_eq_sun_generators`, `fockInner_heisenbergBondOp_signedPermState`: `SU(N)`
  Heisenberg bond operator and Eq. (17).

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (16)–(17)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

/-! ### 1. Site-flavor permutation operator `P_{ij} n_i n_j` -/

section SiteFlavorSwap

variable {V : Type*} {N : ℕ}

/-- Replace mode `(i, a)` by `(i, b)` and `(j, b)` by `(j, a)` in an occupation configuration
`S`. -/
@[expose] def swapSiteModes [DecidableEq V] (i j : V) (a b : Fin N) (S : Finset (V ×ₗ Fin N)) :
    Finset (V ×ₗ Fin N) :=
  insert (modeIdx i b) (insert (modeIdx j a) ((S.erase (modeIdx i a)).erase (modeIdx j b)))

/-- Definitional expansion of `swapSiteModes`. -/
theorem swapSiteModes_def [DecidableEq V] (i j : V) (a b : Fin N) (S : Finset (V ×ₗ Fin N)) :
    swapSiteModes i j a b S =
      insert (modeIdx i b) (insert (modeIdx j a) ((S.erase (modeIdx i a)).erase (modeIdx j b))) :=
  rfl

private lemma ofLex_modeIdx_fst (i : V) (a : Fin N) : (ofLex (modeIdx i a)).1 = i := rfl

private lemma ofLex_modeIdx_snd (i : V) (a : Fin N) : (ofLex (modeIdx i a)).2 = a := rfl

/-- Unique flavor at site `i` in `S` if `(S.filter (site = i)).card = 1`, else `none`. -/
noncomputable def siteFlavorOpt [DecidableEq V] (S : Finset (V ×ₗ Fin N)) (i : V) :
    Option (Fin N) := by
  classical
  exact if h : (S.filter (fun p ↦ (ofLex p).1 = i)).card = 1 then
    some (ofLex (Finset.card_eq_one.mp h).choose).2
  else none

private lemma siteFlavorOpt_eq_some_iff_aux [DecidableEq V] (S : Finset (V ×ₗ Fin N)) (i : V)
    (a : Fin N) :
    siteFlavorOpt S i = some a ↔ S.filter (fun p ↦ (ofLex p).1 = i) = {modeIdx i a} := by
  classical
  dsimp only [siteFlavorOpt]
  split_ifs with hcard
  · simp only [Option.some.injEq]
    set p₀ := (Finset.card_eq_one.mp hcard).choose
    have hspec : S.filter (fun p ↦ (ofLex p).1 = i) = {p₀} :=
      (Finset.card_eq_one.mp hcard).choose_spec
    refine ⟨fun ha ↦ ?_, fun hsing ↦ ?_⟩
    · rw [hspec, Finset.singleton_inj]
      have hmem : p₀ ∈ S.filter (fun p ↦ (ofLex p).1 = i) := by
        rw [hspec]; exact Finset.mem_singleton_self _
      exact ofLex_inj.mp (Prod.ext (Finset.mem_filter.mp hmem).2 ha)
    · rw [hsing] at hspec
      exact (congr_arg (fun p ↦ (ofLex p).2) (Finset.singleton_inj.mp hspec)).symm
  · exact ⟨fun h ↦ (by cases h), fun hsing ↦ absurd (by rw [hsing, Finset.card_singleton]) hcard⟩

/-- Characterization of `siteFlavorOpt S i = some a`: site `i` has unique mode `(i, a)` in `S`. -/
theorem siteFlavorOpt_eq_some_iff [DecidableEq V] (S : Finset (V ×ₗ Fin N)) (i : V)
    (a : Fin N) :
    siteFlavorOpt S i = some a ↔ S.filter (fun p ↦ (ofLex p).1 = i) = {modeIdx i a} :=
  siteFlavorOpt_eq_some_iff_aux S i a

/-- On a single-occupancy configuration `S`, `siteFlavorOpt S i = none` means site `i` is empty. -/
theorem siteFlavorOpt_eq_none_of_isSingleOccupancy [DecidableEq V]
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) {i : V} (h : siteFlavorOpt S i = none) :
    ∀ a : Fin N, modeIdx i a ∉ S := by
  classical
  dsimp only [siteFlavorOpt] at h
  split_ifs at h with hcard
  intro a hm
  have hle : (S.filter (fun p ↦ (ofLex p).1 = i)).card ≤ 1 := hS i
  have hpos : 0 < (S.filter (fun p ↦ (ofLex p).1 = i)).card :=
    Finset.card_pos.mpr ⟨modeIdx i a, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  omega

/-- If `siteFlavorOpt S i = some a`, then `modeIdx i a ∈ S`. -/
theorem mem_of_siteFlavorOpt_eq_some [DecidableEq V] {S : Finset (V ×ₗ Fin N)} {i : V}
    {a : Fin N} (h : siteFlavorOpt S i = some a) : modeIdx i a ∈ S := by
  have hmem : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) := by
    rw [(siteFlavorOpt_eq_some_iff S i a).mp h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp hmem).1

/-- If `modeIdx i a ∈ S` under `IsSingleOccupancy S`, then `siteFlavorOpt S i = some a`. -/
theorem siteFlavorOpt_of_isSingleOccupancy [DecidableEq V] {S : Finset (V ×ₗ Fin N)}
    (hS : IsSingleOccupancy S) {i : V} {a : Fin N} (hm : modeIdx i a ∈ S) :
    siteFlavorOpt S i = some a := by
  rw [siteFlavorOpt_eq_some_iff]
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hm, rfl⟩, fun p hp ↦ ?_⟩
  exact Finset.card_le_one.mp (hS i) _ hp _ (Finset.mem_filter.mpr ⟨hm, rfl⟩)

private lemma siteFlavorOpt_toModeSet [Fintype V] [LinearOrder V] (c : SingleHoleState V N)
    (i : V) : siteFlavorOpt c.toModeSet i = c.occ i := by
  cases hocc : c.occ i with
  | none =>
    dsimp only [siteFlavorOpt]
    split_ifs with hcard
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
      have hm : p ∈ c.toModeSet.filter (fun q ↦ (ofLex q).1 = i) := by
        rw [hp]; exact Finset.mem_singleton_self _
      simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet] at hm
      rw [hm.2, hocc] at hm; cases hm.1
    · rfl
  | some a =>
    exact siteFlavorOpt_of_isSingleOccupancy c.isSingleHoleConfig_toModeSet.1
      (by simp [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd, hocc])

private lemma filter_swapSiteModes [DecidableEq V] {i j : V} (hij : i ≠ j) (a b : Fin N)
    {S : Finset (V ×ₗ Fin N)} (hi : siteFlavorOpt S i = some a)
    (hj : siteFlavorOpt S j = some b) (k : V) :
    (swapSiteModes i j a b S).filter (fun p ↦ (ofLex p).1 = k) =
      if k = i then {modeIdx i b}
      else if k = j then {modeIdx j a}
      else S.filter (fun p ↦ (ofLex p).1 = k) := by
  have hfi := (siteFlavorOpt_eq_some_iff S i a).mp hi
  have hfj := (siteFlavorOpt_eq_some_iff S j b).mp hj
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl]; ext p
    simp only [swapSiteModes, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    refine ⟨?_, fun hp ↦ ⟨Or.inl hp, by simp [hp, ofLex_modeIdx_fst]⟩⟩
    rintro ⟨rfl | rfl | ⟨_, _, hpS⟩, hpk⟩
    · rfl
    · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) hij.symm
    · have hmem : p ∈ S.filter (fun q ↦ (ofLex q).1 = k) := Finset.mem_filter.mpr ⟨hpS, hpk⟩
      rw [hfi, Finset.mem_singleton] at hmem; exact absurd hmem ‹p ≠ modeIdx k a›
  · rw [ite_eq_right hki]
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl]; ext p
      simp only [swapSiteModes, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      refine ⟨?_, fun hp ↦ ⟨Or.inr (Or.inl hp), by simp [hp, ofLex_modeIdx_fst]⟩⟩
      rintro ⟨rfl | rfl | ⟨hpj, _, hpS⟩, hpk⟩
      · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) hij
      · rfl
      · have hmem : p ∈ S.filter (fun q ↦ (ofLex q).1 = k) := Finset.mem_filter.mpr ⟨hpS, hpk⟩
        rw [hfj, Finset.mem_singleton] at hmem; exact absurd hmem hpj
    · rw [ite_eq_right hkj]; ext p
      simp only [swapSiteModes, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨?_, fun ⟨hpS, hpk⟩ ↦ ⟨Or.inr (Or.inr ⟨?_, ?_, hpS⟩), hpk⟩⟩
      · rintro ⟨rfl | rfl | ⟨_, _, hpS⟩, hpk⟩
        · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) (Ne.symm hki)
        · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) (Ne.symm hkj)
        · exact ⟨hpS, hpk⟩
      · rintro rfl; exact hkj (by simpa [ofLex_modeIdx_fst] using hpk.symm)
      · rintro rfl; exact hki (by simpa [ofLex_modeIdx_fst] using hpk.symm)

private lemma swapSiteModes_involutive [DecidableEq V] {i j : V} (a b : Fin N)
    {S : Finset (V ×ₗ Fin N)} (hi : siteFlavorOpt S i = some a)
    (hj : siteFlavorOpt S j = some b) :
    swapSiteModes i j b a (swapSiteModes i j a b S) = S := by
  have hmi := mem_of_siteFlavorOpt_eq_some hi
  have hmj := mem_of_siteFlavorOpt_eq_some hj
  have hfi := (siteFlavorOpt_eq_some_iff S i a).mp hi
  have hfj := (siteFlavorOpt_eq_some_iff S j b).mp hj
  ext p
  simp only [swapSiteModes, Finset.mem_insert, Finset.mem_erase]
  refine ⟨?_, fun hpS ↦ ?_⟩
  · rintro (rfl | rfl | ⟨_, _, rfl | rfl | ⟨_, _, hpS⟩⟩)
    · exact hmi
    · exact hmj
    · contradiction
    · contradiction
    · exact hpS
  · by_cases hpi : p = modeIdx i a
    · exact Or.inl hpi
    · by_cases hpj : p = modeIdx j b
      · exact Or.inr (Or.inl hpj)
      · refine Or.inr (Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨hpj, hpi, hpS⟩)⟩)
        · rintro rfl
          have hm : modeIdx j a ∈ S.filter (fun q ↦ (ofLex q).1 = j) :=
            Finset.mem_filter.mpr ⟨hpS, rfl⟩
          rw [hfj, Finset.mem_singleton] at hm; exact hpj hm
        · rintro rfl
          have hm : modeIdx i b ∈ S.filter (fun q ↦ (ofLex q).1 = i) :=
            Finset.mem_filter.mpr ⟨hpS, rfl⟩
          rw [hfi, Finset.mem_singleton] at hm; exact hpi hm

/-- The site-flavor permutation operator `P_{ij} n_i n_j` on `FockSpace V N`: for `i ≠ j`, swaps
the flavors at `i` and `j` when both sites are singly occupied, and vanishes otherwise. -/
@[expose] noncomputable def siteFlavorSwapOp [Fintype V] [LinearOrder V] (i j : V) :
    Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ fun S ↦
    if i = j then 0
    else match siteFlavorOpt S i, siteFlavorOpt S j with
    | some a, some b => fockBasis (swapSiteModes i j a b S)
    | _, _ => 0

/-- Definitional expansion of `siteFlavorSwapOp`. -/
theorem siteFlavorSwapOp_def [Fintype V] [LinearOrder V] (i j : V) :
    siteFlavorSwapOp (V := V) (N := N) i j =
      fockBasis.constr ℝ fun S ↦
        if i = j then 0
        else match siteFlavorOpt S i, siteFlavorOpt S j with
        | some a, some b => fockBasis (swapSiteModes i j a b S)
        | _, _ => 0 := rfl

/-- Action of `siteFlavorSwapOp i j` on a Fock basis vector `fockBasis S`. -/
theorem siteFlavorSwapOp_fockBasis [Fintype V] [LinearOrder V] (i j : V)
    (S : Finset (V ×ₗ Fin N)) :
    siteFlavorSwapOp i j (fockBasis S) =
      if i = j then 0
      else match siteFlavorOpt S i, siteFlavorOpt S j with
      | some a, some b => fockBasis (swapSiteModes i j a b S)
      | _, _ => 0 := by
  dsimp only [siteFlavorSwapOp]; simp only [Module.Basis.constr_basis]

private lemma ne_swapSiteModes_of_none [DecidableEq V] {i j : V} (hij : i ≠ j)
    {S T : Finset (V ×ₗ Fin N)} (hnone : siteFlavorOpt S i = none ∨ siteFlavorOpt S j = none)
    {b' a' : Fin N} (hTi' : siteFlavorOpt T i = some b') (hTj' : siteFlavorOpt T j = some a') :
    S ≠ swapSiteModes i j b' a' T := by
  intro heq
  rcases hnone with hSi | hSj
  · have hSi' : siteFlavorOpt (swapSiteModes i j b' a' T) i = some a' := by
      rw [siteFlavorOpt_eq_some_iff, filter_swapSiteModes hij b' a' hTi' hTj', ite_eq_left rfl]
    rw [← heq, hSi] at hSi'; cases hSi'
  · have hSj' : siteFlavorOpt (swapSiteModes i j b' a' T) j = some b' := by
      rw [siteFlavorOpt_eq_some_iff, filter_swapSiteModes hij b' a' hTi' hTj',
        ite_eq_right (Ne.symm hij), ite_eq_left rfl]
    rw [← heq, hSj] at hSj'; cases hSj'

/-- Self-adjointness of `siteFlavorSwapOp i j` under `fockInner`. -/
theorem fockInner_siteFlavorSwapOp [Fintype V] [LinearOrder V] (i j : V)
    (ψ φ : FockSpace V N) :
    fockInner (siteFlavorSwapOp i j ψ) φ = fockInner ψ (siteFlavorSwapOp i j φ) := by
  classical
  refine fockInner_linearMap_eq_of_basis _ _ (fun S T ↦ ?_) ψ φ
  rw [siteFlavorSwapOp_fockBasis, siteFlavorSwapOp_fockBasis]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    cases hSi : siteFlavorOpt S i with
    | none =>
      simp only [fockInner_zero_left]
      cases hTi' : siteFlavorOpt T i with
      | none => simp [fockInner_zero_right]
      | some b' =>
        cases hTj' : siteFlavorOpt T j with
        | none => simp [fockInner_zero_right]
        | some a' =>
          simp [fockInner_fockBasis, ne_swapSiteModes_of_none hij (Or.inl hSi) hTi' hTj']
    | some a =>
      cases hSj : siteFlavorOpt S j with
      | none =>
        simp only [fockInner_zero_left]
        cases hTi' : siteFlavorOpt T i with
        | none => simp [fockInner_zero_right]
        | some b' =>
          cases hTj' : siteFlavorOpt T j with
          | none => simp [fockInner_zero_right]
          | some a' =>
            simp [fockInner_fockBasis, ne_swapSiteModes_of_none hij (Or.inr hSj) hTi' hTj']
      | some b =>
        have hTi : siteFlavorOpt (swapSiteModes i j a b S) i = some b := by
          rw [siteFlavorOpt_eq_some_iff, filter_swapSiteModes hij a b hSi hSj, ite_eq_left rfl]
        have hTj : siteFlavorOpt (swapSiteModes i j a b S) j = some a := by
          rw [siteFlavorOpt_eq_some_iff, filter_swapSiteModes hij a b hSi hSj,
            ite_eq_right (Ne.symm hij), ite_eq_left rfl]
        by_cases hST : swapSiteModes i j a b S = T
        · subst hST
          simp [hTi, hTj, swapSiteModes_involutive a b hSi hSj, fockInner_fockBasis]
        · have hTS : ∀ b' a', siteFlavorOpt T i = some b' → siteFlavorOpt T j = some a' →
              S ≠ swapSiteModes i j b' a' T := by
            intro b' a' hTi' hTj' heq
            have hSa' : siteFlavorOpt (swapSiteModes i j b' a' T) i = some a' := by
              rw [siteFlavorOpt_eq_some_iff, filter_swapSiteModes hij b' a' hTi' hTj',
                ite_eq_left rfl]
            have hSb' : siteFlavorOpt (swapSiteModes i j b' a' T) j = some b' := by
              rw [siteFlavorOpt_eq_some_iff, filter_swapSiteModes hij b' a' hTi' hTj',
                ite_eq_right (Ne.symm hij), ite_eq_left rfl]
            rw [← heq, hSi] at hSa'; rw [← heq, hSj] at hSb'
            have ha : a = a' := Option.some.inj hSa'
            have hb : b = b' := Option.some.inj hSb'
            subst ha hb
            exact hST (heq ▸ swapSiteModes_involutive b a hTi' hTj')
          simp only [fockInner_fockBasis, hST, ↓reduceIte]
          cases hTi' : siteFlavorOpt T i with
          | none => simp [fockInner_zero_right]
          | some b' =>
            cases hTj' : siteFlavorOpt T j with
            | none => simp [fockInner_zero_right]
            | some a' => simp [fockInner_fockBasis, hTS b' a' hTi' hTj']

/-- Action of `siteFlavorSwapOp (e i₀) (e j₀)` on `signedPermState e flavor τ`: when `i₀ ≠ j₀`
and both `e i₀` and `e j₀` are occupied (`τ i₀ ≠ 0`, `τ j₀ ≠ 0`), swaps their flavors and flips
the permutation sign to give `- signedPermState e flavor (τ * Equiv.swap i₀ j₀)`. -/
theorem siteFlavorSwapOp_signedPermState [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N) (τ : Equiv.Perm (Fin (M + 1)))
    {i₀ j₀ : Fin (M + 1)} (hij : i₀ ≠ j₀) (hi : τ i₀ ≠ 0) (hj : τ j₀ ≠ 0) :
    siteFlavorSwapOp (e i₀) (e j₀) (signedPermState e flavor τ) =
      - signedPermState e flavor (τ * Equiv.swap i₀ j₀) := by
  have heij : e i₀ ≠ e j₀ := fun h ↦ hij (e.injective h)
  obtain ⟨m₁, hm₁⟩ := Fin.exists_succ_eq.mpr hi
  obtain ⟨m₂, hm₂⟩ := Fin.exists_succ_eq.mpr hj
  set c := permSingleHoleState e flavor τ
  have hocci : siteFlavorOpt c.toModeSet (e i₀) = some (flavor m₁) := by
    rw [siteFlavorOpt_toModeSet, permSingleHoleState_occ_apply, ← hm₁]; rfl
  have hoccj : siteFlavorOpt c.toModeSet (e j₀) = some (flavor m₂) := by
    rw [siteFlavorOpt_toModeSet, permSingleHoleState_occ_apply, ← hm₂]; rfl
  have hset : swapSiteModes (e i₀) (e j₀) (flavor m₁) (flavor m₂) c.toModeSet =
      (permSingleHoleState e flavor (τ * Equiv.swap i₀ j₀)).toModeSet := by
    ext p
    have hfilt := filter_swapSiteModes heij (flavor m₁) (flavor m₂) hocci hoccj (ofLex p).1
    have hp_iff : p ∈ swapSiteModes (e i₀) (e j₀) (flavor m₁) (flavor m₂) c.toModeSet ↔
        p ∈ (swapSiteModes (e i₀) (e j₀) (flavor m₁) (flavor m₂) c.toModeSet).filter
          (fun q ↦ (ofLex q).1 = (ofLex p).1) :=
      ⟨fun h ↦ Finset.mem_filter.mpr ⟨h, rfl⟩, fun h ↦ (Finset.mem_filter.mp h).1⟩
    rw [hp_iff, hfilt]
    by_cases hpi : (ofLex p).1 = e i₀
    · simp only [hpi, ↓reduceIte, Finset.mem_singleton, SingleHoleState.mem_toModeSet]
      have hocc_rhs : (permSingleHoleState e flavor (τ * Equiv.swap i₀ j₀)).occ (e i₀) =
          some (flavor m₂) := by
        rw [permSingleHoleState_occ_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, ← hm₂]; rfl
      rw [hocc_rhs]
      exact ⟨fun hp ↦ by rw [hp]; rfl,
        fun hocc ↦ ofLex_inj.mp (Prod.ext hpi (Option.some.inj hocc.symm))⟩
    · simp only [hpi, ↓reduceIte]
      by_cases hpj : (ofLex p).1 = e j₀
      · simp only [hpj, ↓reduceIte, Finset.mem_singleton, SingleHoleState.mem_toModeSet]
        have hocc_rhs : (permSingleHoleState e flavor (τ * Equiv.swap i₀ j₀)).occ (e j₀) =
            some (flavor m₁) := by
          rw [permSingleHoleState_occ_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            ← hm₁]; rfl
        rw [hocc_rhs]
        exact ⟨fun hp ↦ by rw [hp]; rfl,
          fun hocc ↦ ofLex_inj.mp (Prod.ext hpj (Option.some.inj hocc.symm))⟩
      · simp only [hpj, ↓reduceIte, Finset.mem_filter, SingleHoleState.mem_toModeSet,
          permSingleHoleState_occ]
        have h1 : e.symm (ofLex p).1 ≠ i₀ := fun h ↦ hpi (e.symm.injective (by simpa using h))
        have h2 : e.symm (ofLex p).1 ≠ j₀ := fun h ↦ hpj (e.symm.injective (by simpa using h))
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨fun h ↦ by simpa [c, permSingleHoleState_occ] using h.1,
          fun h ↦ ⟨by simpa [c, permSingleHoleState_occ] using h, trivial⟩⟩
  have hsign : permSignFactor (τ * Equiv.swap i₀ j₀) = - permSignFactor τ := by
    have h0 : (τ * Equiv.swap i₀ j₀).symm 0 = τ.symm 0 := by
      rw [Equiv.symm_apply_eq]
      have hne1 : τ.symm 0 ≠ i₀ := fun h ↦ hi (by rw [← h, τ.apply_symm_apply])
      have hne2 : τ.symm 0 ≠ j₀ := fun h ↦ hj (by rw [← h, τ.apply_symm_apply])
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [permSignFactor_def, permSignFactor_def, h0, map_mul, Equiv.Perm.sign_swap hij,
      mul_neg_one, Units.val_neg, Int.cast_neg]
    ring
  rw [signedPermState_def, signedPermState_def, map_smul, siteFlavorSwapOp_fockBasis,
    ite_eq_right heij]
  change permSignFactor τ •
    (match siteFlavorOpt c.toModeSet (e i₀), siteFlavorOpt c.toModeSet (e j₀) with
    | some a, some b => fockBasis (swapSiteModes (e i₀) (e j₀) a b c.toModeSet)
    | _, _ => 0) = _
  rw [hocci, hoccj]; dsimp only; rw [hset, hsign, neg_smul, neg_neg]

end SiteFlavorSwap

/-! ### 2. Fundamental `SU(N)` generators, completeness, and Heisenberg exchange (Eq. (17)) -/

section SUNHeisenberg

variable {V : Type*} {N : ℕ}

/-- Orthonormal basis `{λ^{(r)}}_{r=1}^{N^2-1}` of traceless Hermitian `N × N` matrices normalized
by `Tr(λ^{(r)} λ^{(r')}) = (1/2) δ_{r,r'}` (Section IV, Eq. (17)). -/
@[ext]
structure SUNGenerators (N : ℕ) where
  /-- Matrix entries `[λ^{(r)}]_{a,b}` for `r : Fin (N^2 - 1)`. -/
  mat : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ
  /-- Each generator `λ^{(r)}` is Hermitian. -/
  isHermitian : ∀ r, (mat r).IsHermitian
  /-- Each generator `λ^{(r)}` is traceless. -/
  trace_zero : ∀ r, (mat r).trace = 0
  /-- Orthonormality `Tr(λ^{(r)} λ^{(r')}) = (1/2) δ_{r,r'}`. -/
  orthonormal : ∀ r r', (mat r * mat r').trace = if r = r' then (1 / 2 : ℂ) else 0

private lemma card_strict_pairs (N : ℕ) :
    Fintype.card {p : Fin N × Fin N // p.1 < p.2} = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have heq : Fintype.card {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} =
        Fintype.card ({p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n) := by
      refine Fintype.card_congr
        { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦ by
            have hlt : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
            exact if hb : (b : ℕ) = n then Sum.inr ⟨(a : ℕ), by omega⟩
            else Sum.inl ⟨(⟨(a : ℕ), by omega⟩, ⟨(b : ℕ), by omega⟩), hlt⟩
          invFun := fun
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => ⟨(a.castSucc, b.castSucc), hab⟩
            | Sum.inr a => ⟨(a.castSucc, Fin.last n), a.isLt⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
            dsimp only; split_ifs with hb
            · ext <;> simp [hb]
            · ext <;> rfl
          right_inv := fun
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => by simp [ne_of_lt b.isLt]
            | Sum.inr a => by simp }
    rw [heq, Fintype.card_sum, ih, Fintype.card_fin]
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with | zero => simp | succ n => simp; ring
    rw [Nat.add_sub_cancel n 1, hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private noncomputable def gellMannIndexEquiv (N : ℕ) :
    ({p : Fin N × Fin N // p.1 < p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) ⊕ Fin (N - 1) ≃
      Fin (N ^ 2 - 1) :=
  let e1 := Fintype.equivFinOfCardEq (card_strict_pairs N)
  (((e1.sumCongr e1).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by
      cases N with
      | zero => rfl
      | succ n =>
        have h : (n + 1) * n = 2 * ((n + 1) * n / 2) :=
          (Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd).symm
        have h1 : (n + 1) * n / 2 + (n + 1) * n / 2 + n = (n + 1) * n + n := by omega
        have h2 : (n + 1) * n + n = (n + 1) ^ 2 - 1 := by
          zify [show 1 ≤ (n + 1) ^ 2 by nlinarith]; ring
        exact h1.trans h2)))

private noncomputable def gellMannDiagVec (N : ℕ) (m : Fin (N - 1)) (i : Fin N) : ℂ :=
  let k : ℕ := (m : ℕ) + 1
  let c : ℂ := ((1 / Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
  if (i : ℕ) < k then c else if (i : ℕ) = k then -(k : ℂ) * c else 0

private noncomputable def gellMannSym {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (Matrix.single a b 1 + Matrix.single b a 1)

private noncomputable def gellMannAsym {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  (Complex.I / 2) • (Matrix.single b a 1 - Matrix.single a b 1)

private noncomputable def gellMannDiag (N : ℕ) (m : Fin (N - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (gellMannDiagVec N m)

private noncomputable def gellMannMat (N : ℕ) :
    ({p : Fin N × Fin N // p.1 < p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) ⊕ Fin (N - 1) →
      Matrix (Fin N) (Fin N) ℂ
  | Sum.inl (Sum.inl p) => gellMannSym p.1.1 p.1.2
  | Sum.inl (Sum.inr p) => gellMannAsym p.1.1 p.1.2
  | Sum.inr m => gellMannDiag N m

private lemma single_diag_eq_zero {n : Type*} [DecidableEq n] {a b : n} (hab : a ≠ b) (c : ℂ)
    (i : n) : Matrix.single a b c i i = 0 := by
  simp only [Matrix.single_apply, ite_eq_right_iff, and_imp]; rintro rfl rfl; exact absurd rfl hab

private lemma not_pair_cross {N : ℕ} {a b a' b' : Fin N} (hab : a < b) (hab' : a' < b') :
    ¬ (a = b' ∧ a' = b) := by
  intro h; have := (hab : (a : ℕ) < b); have := (hab' : (a' : ℕ) < b')
  have := congr_arg Fin.val h.1; have := congr_arg Fin.val h.2; omega

private lemma trace_single_mul_single {n : Type*} [Fintype n] [DecidableEq n] (i j k l : n)
    (a b : ℂ) :
    (Matrix.single i j a * Matrix.single k l b).trace =
      if j = k ∧ l = i then a * b else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  by_cases hjk : j = k
  · subst hjk; by_cases hli : l = i
    · subst hli; rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single l]
      · simp
      · intro r _ hrl; simp [Ne.symm hrl]
      · intro h; exact absurd (Finset.mem_univ l) h
    · rw [ite_eq_right (fun h ↦ hli h.2)]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrl : r = l <;> simp_all [Ne.symm]
  · rw [ite_eq_right (fun h ↦ hjk h.1)]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsj : s = j <;> simp_all [Ne.symm]

private lemma sum_gellMannDiagVec_mul (N : ℕ) (m : Fin (N - 1)) (f : Fin N → ℂ) :
    ∑ i : Fin N, gellMannDiagVec N m i * f i =
      let k : ℕ := (m : ℕ) + 1
      let c : ℂ := ((1 / Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
      c * ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), f i) -
        (k : ℂ) * f ⟨k, by omega⟩) := by
  dsimp only [gellMannDiagVec]
  set k : ℕ := (m : ℕ) + 1
  set c : ℂ := ((1 / Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
  have hkN : k < N := by omega
  have hsplit : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k) ∪
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) = k) ∪
       Finset.univ.filter (fun i : Fin N ↦ k < (i : ℕ))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k))
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) = k) ∪
       Finset.univ.filter (fun i : Fin N ↦ k < (i : ℕ))) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
  have hd2 : Disjoint (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) = k))
      (Finset.univ.filter (fun i : Fin N ↦ k < (i : ℕ))) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
  have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
      (if (i : ℕ) < k then c else if (i : ℕ) = k then -(k : ℂ) * c else 0) * f i =
      c * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), f i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) = k),
      (if (i : ℕ) < k then c else if (i : ℕ) = k then -(k : ℂ) * c else 0) * f i =
      c * (-(k : ℂ) * f ⟨k, hkN⟩) := by
    have hset : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) = k) = {⟨k, hkN⟩} := by
      ext i; simp [Fin.ext_iff]
    rw [hset, Finset.sum_singleton]; simp; ring
  have hs3 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k < (i : ℕ)),
      (if (i : ℕ) < k then c else if (i : ℕ) = k then -(k : ℂ) * c else 0) * f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hgt := (Finset.mem_filter.mp hi).2; simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hd1, Finset.sum_union hd2, hs1, hs2, hs3]; ring

private lemma card_fin_lt (N k : ℕ) (hk : k < N) :
    (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k)).card = k := by
  refine (Finset.card_bij (fun (i : Fin N) _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, Nat.lt_trans (Finset.mem_range.mp hn) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)).trans
    (Finset.card_range k)

private lemma trace_single_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n] (i j : n)
    (a : ℂ) (d : n → ℂ) (hij : i ≠ j) :
    (Matrix.single i j a * Matrix.diagonal d).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single,
    Matrix.diagonal_apply]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hi : i = r <;> by_cases hj : j = s <;> by_cases hrs : r = s <;> simp_all [Ne.symm]

private lemma trace_diagonal_mul_single {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (i j : n) (a : ℂ) (hij : i ≠ j) :
    (Matrix.diagonal d * Matrix.single i j a).trace = 0 := by
  rw [Matrix.trace_mul_comm]; exact trace_single_mul_diagonal i j a d hij

private lemma trace_gellMannSym_mul_sym {N : ℕ} {a b a' b' : Fin N} (hab : a < b) (hab' : a' < b') :
    (gellMannSym a b * gellMannSym a' b').trace =
      if (a, b) = (a', b') then (1 / 2 : ℂ) else 0 := by
  simp only [gellMannSym, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, add_mul, mul_add, Matrix.trace_add, trace_single_mul_single]
  by_cases hp : (a, b) = (a', b')
  · cases hp; simp [ne_of_lt hab, ne_of_gt hab]; norm_num
  · have h1 : ¬ (b = a' ∧ b' = a) := fun h ↦ not_pair_cross hab' hab ⟨h.1.symm, h.2.symm⟩
    have h2 : ¬ (b = b' ∧ a' = a) := fun h ↦ hp (Prod.ext h.2.symm h.1)
    have h3 : ¬ (a = a' ∧ b' = b) := fun h ↦ hp (Prod.ext h.1 h.2.symm)
    simp [hp, h1, h2, h3, not_pair_cross hab hab']

private lemma trace_gellMannAsym_mul_asym {N : ℕ} {a b a' b' : Fin N} (hab : a < b)
    (hab' : a' < b') :
    (gellMannAsym a b * gellMannAsym a' b').trace =
      if (a, b) = (a', b') then (1 / 2 : ℂ) else 0 := by
  simp only [gellMannAsym, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, sub_mul, mul_sub, Matrix.trace_sub, trace_single_mul_single]
  by_cases hp : (a, b) = (a', b')
  · cases hp; simp only [↓reduceIte, ne_of_lt hab, ne_of_gt hab, and_false, true_and]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq; linear_combination (-1 / 2 : ℂ) * hI
  · have h1 : ¬ (b = a' ∧ b' = a) := fun h ↦ not_pair_cross hab' hab ⟨h.1.symm, h.2.symm⟩
    have h2 : ¬ (b = b' ∧ a' = a) := fun h ↦ hp (Prod.ext h.2.symm h.1)
    have h3 : ¬ (a = a' ∧ b' = b) := fun h ↦ hp (Prod.ext h.1 h.2.symm)
    simp [hp, h1, h2, h3, not_pair_cross hab hab']

private lemma trace_gellMannSym_mul_asym {N : ℕ} {a b a' b' : Fin N} (hab : a < b)
    (hab' : a' < b') :
    (gellMannSym a b * gellMannAsym a' b').trace = 0 := by
  simp only [gellMannSym, gellMannAsym, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul, add_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub,
    trace_single_mul_single]
  by_cases hp : (a, b) = (a', b')
  · cases hp; simp [ne_of_lt hab, ne_of_gt hab]
  · have h1 : ¬ (b = a' ∧ b' = a) := fun h ↦ not_pair_cross hab' hab ⟨h.1.symm, h.2.symm⟩
    have h2 : ¬ (b = b' ∧ a' = a) := fun h ↦ hp (Prod.ext h.2.symm h.1)
    have h3 : ¬ (a = a' ∧ b' = b) := fun h ↦ hp (Prod.ext h.1 h.2.symm)
    simp [h1, h2, h3, not_pair_cross hab hab']

private lemma trace_gellMannDiag_mul_diag (N : ℕ) (m m' : Fin (N - 1)) :
    (gellMannDiag N m * gellMannDiag N m').trace = if m = m' then (1 / 2 : ℂ) else 0 := by
  dsimp only [gellMannDiag]; rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  by_cases hmm : m = m'
  · subst hmm; rw [ite_eq_left rfl, sum_gellMannDiagVec_mul]
    set k : ℕ := (m : ℕ) + 1; set c : ℂ := ((1 / Real.sqrt (2 * (k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        gellMannDiagVec N m i = (k : ℂ) * c := by
      have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), gellMannDiagVec N m i =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), c :=
        Finset.sum_congr rfl fun i hi ↦ by
          change (if (i : ℕ) < k then c else if (i : ℕ) = k then -(k : ℂ) * c else 0) = c
          exact ite_eq_left (Finset.mem_filter.mp hi).2
      rw [hc, Finset.sum_const, card_fin_lt N k (by omega), nsmul_eq_mul]
    have hdiag_k : gellMannDiagVec N m ⟨k, by omega⟩ = -(k : ℂ) * c := by
      change (if k < k then c else if k = k then -(k : ℂ) * c else 0) = -(k : ℂ) * c
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    have hpos : (0 : ℝ) < 2 * (k : ℝ) * ((k : ℝ) + 1) := by positivity
    have hsq : c * c = (1 / (2 * (k : ℂ) * ((k : ℂ) + 1))) := by
      dsimp only [c]; rw [← Complex.ofReal_mul, one_div_mul_one_div,
        Real.mul_self_sqrt (le_of_lt hpos)]; push_cast; ring
    have hne0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    change c * (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
      gellMannDiagVec N m i - (k : ℂ) * gellMannDiagVec N m ⟨k, by omega⟩) = 1 / 2
    rw [hcongr, hdiag_k]
    calc c * ((k : ℂ) * c - (k : ℂ) * (-(k : ℂ) * c))
        = ((k : ℂ) * ((k : ℂ) + 1)) * (c * c) := by ring
      _ = ((k : ℂ) * ((k : ℂ) + 1)) * (1 / (2 * (k : ℂ) * ((k : ℂ) + 1))) := by rw [hsq]
      _ = 1 / 2 := by field_simp [hne0, hne1]
  · rw [ite_eq_right hmm]
    suffices hpair : ∀ (x y : Fin (N - 1)), (x : ℕ) + 1 < (y : ℕ) + 1 →
        ∑ i : Fin N, gellMannDiagVec N x i * gellMannDiagVec N y i = 0 by
      have hne : (m : ℕ) + 1 ≠ (m' : ℕ) + 1 := fun h ↦ hmm (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair m m' hlt
      · rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]; exact hpair m' m hgt
    intro x y hxy; rw [sum_gellMannDiagVec_mul]
    set kx : ℕ := (x : ℕ) + 1; set ky : ℕ := (y : ℕ) + 1
    set cy : ℂ := ((1 / Real.sqrt (2 * (ky : ℝ) * ((ky : ℝ) + 1)) : ℝ) : ℂ)
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < kx),
        gellMannDiagVec N y i = (kx : ℂ) * cy := by
      have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < kx), gellMannDiagVec N y i =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < kx), cy :=
        Finset.sum_congr rfl fun i hi ↦ by
          change (if (i : ℕ) < ky then cy else if (i : ℕ) = ky then -(ky : ℂ) * cy else 0) = cy
          exact ite_eq_left (lt_trans (Finset.mem_filter.mp hi).2 hxy)
      rw [hc, Finset.sum_const, card_fin_lt N kx (by omega), nsmul_eq_mul]
    have hval_k : gellMannDiagVec N y ⟨kx, by omega⟩ = cy := by
      change (if kx < ky then cy else if kx = ky then -(ky : ℂ) * cy else 0) = cy
      exact ite_eq_left hxy
    change ((1 / Real.sqrt (2 * (kx : ℝ) * ((kx : ℝ) + 1)) : ℝ) : ℂ) *
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < kx), gellMannDiagVec N y i -
        (kx : ℂ) * gellMannDiagVec N y ⟨kx, by omega⟩) = 0
    rw [hcongr, hval_k]; ring

/-- Explicit generalized Gell-Mann generators of `SU(N)` for every `N`. -/
noncomputable def gellMannGenerators (N : ℕ) : SUNGenerators N where
  mat r := gellMannMat N ((gellMannIndexEquiv N).symm r)
  isHermitian r := by
    generalize (gellMannIndexEquiv N).symm r = idx
    rcases idx with (⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩) | m
    · ext i j; simp only [gellMannMat, gellMannSym, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.single_apply, RCLike.star_def, smul_eq_mul]
      by_cases hai : a = i <;> by_cases hbi : b = i <;> by_cases haj : a = j <;>
        by_cases hbj : b = j <;> simp_all [map_ofNat]
    · ext i j; simp only [gellMannMat, gellMannAsym, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.single_apply, RCLike.star_def, smul_eq_mul]
      by_cases hai : a = i <;> by_cases hbi : b = i <;> by_cases haj : a = j <;>
        by_cases hbj : b = j <;> simp_all [map_ofNat, neg_div]
    · ext i j; simp only [gellMannMat, gellMannDiag, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, RCLike.star_def, gellMannDiagVec]; split_ifs <;> simp
      · simp [hij, Ne.symm hij]
  trace_zero r := by
    generalize (gellMannIndexEquiv N).symm r = idx
    rcases idx with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | m
    · simp [gellMannMat, gellMannSym, Matrix.trace, single_diag_eq_zero (ne_of_lt hab),
        single_diag_eq_zero (ne_of_gt hab)]
    · simp [gellMannMat, gellMannAsym, Matrix.trace, single_diag_eq_zero (ne_of_lt hab),
        single_diag_eq_zero (ne_of_gt hab)]
    · dsimp only [gellMannMat, gellMannDiag]; rw [Matrix.trace_diagonal]
      have h1 := sum_gellMannDiagVec_mul N m (fun _ ↦ 1)
      simp only [mul_one, Finset.sum_const, card_fin_lt N ((m : ℕ) + 1) (by omega),
        nsmul_eq_mul] at h1
      exact h1.trans (by ring)
  orthonormal r r' := by
    have heq_iff : (gellMannIndexEquiv N).symm r = (gellMannIndexEquiv N).symm r' ↔ r = r' :=
      (gellMannIndexEquiv N).symm.injective.eq_iff
    by_cases hrr : r = r'
    · subst hrr; rw [ite_eq_left rfl]; generalize (gellMannIndexEquiv N).symm r = idx
      rcases idx with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | m
      · simpa [gellMannMat] using trace_gellMannSym_mul_sym hab hab
      · simpa [gellMannMat] using trace_gellMannAsym_mul_asym hab hab
      · simpa [gellMannMat] using trace_gellMannDiag_mul_diag N m m
    · rw [ite_eq_right hrr]
      have hne_idx : (gellMannIndexEquiv N).symm r ≠ (gellMannIndexEquiv N).symm r' :=
        fun h ↦ hrr (heq_iff.mp h)
      generalize (gellMannIndexEquiv N).symm r = idx at hne_idx
      generalize (gellMannIndexEquiv N).symm r' = idx' at hne_idx
      rcases idx with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | m <;>
        rcases idx' with (⟨⟨a', b'⟩, hab'⟩ | ⟨⟨a', b'⟩, hab'⟩) | m'
      · have hne_p : (a, b) ≠ (a', b') := fun h ↦ hne_idx (by cases h; rfl)
        simpa [gellMannMat, hne_p] using trace_gellMannSym_mul_sym hab hab'
      · simp [gellMannMat, trace_gellMannSym_mul_asym hab hab']
      · simp [gellMannMat, gellMannSym, gellMannDiag, add_mul,
          trace_single_mul_diagonal _ _ _ _ (ne_of_lt hab),
          trace_single_mul_diagonal _ _ _ _ (ne_of_gt hab)]
      · rw [Matrix.trace_mul_comm]; simp [gellMannMat, trace_gellMannSym_mul_asym hab' hab]
      · have hne_p : (a, b) ≠ (a', b') := fun h ↦ hne_idx (by cases h; rfl)
        simpa [gellMannMat, hne_p] using trace_gellMannAsym_mul_asym hab hab'
      · simp [gellMannMat, gellMannAsym, gellMannDiag, Algebra.smul_mul_assoc, sub_mul,
          trace_single_mul_diagonal _ _ _ _ (ne_of_gt hab),
          trace_single_mul_diagonal _ _ _ _ (ne_of_lt hab)]
      · simp [gellMannMat, gellMannSym, gellMannDiag, mul_add,
          trace_diagonal_mul_single _ _ _ _ (ne_of_lt hab'),
          trace_diagonal_mul_single _ _ _ _ (ne_of_gt hab')]
      · simp [gellMannMat, gellMannAsym, gellMannDiag, Algebra.mul_smul_comm, mul_sub,
          trace_diagonal_mul_single _ _ _ _ (ne_of_gt hab'),
          trace_diagonal_mul_single _ _ _ _ (ne_of_lt hab')]
      · have hmm : m ≠ m' := fun h ↦ hne_idx (congr_arg Sum.inr h)
        simpa [gellMannMat, hmm] using trace_gellMannDiag_mul_diag N m m'

private lemma trace_mul_single {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (d c : Fin N) :
    (A * Matrix.single d c (1 : ℂ)).trace = A c d := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single c]
  · simp
  · intro i _ hic; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [Ne.symm hic]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- Completeness relation for any orthonormal basis `gen` of traceless Hermitian `N × N`
matrices normalized by `Tr(λ^{(r)} λ^{(r')}) = (1/2) δ_{r,r'}`:
`∑_r [λ^{(r)}]_{ab} [λ^{(r)}]_{cd} = (1/2)(δ_{ad}δ_{bc} - (1/N)δ_{ab}δ_{cd})`. -/
theorem sunGenerators_completeness {N : ℕ} (gen : SUNGenerators N) (a b c d : Fin N) :
    ∑ r : Fin (N ^ 2 - 1), gen.mat r a b * gen.mat r c d =
      (1 / 2 : ℂ) * ((if a = d ∧ b = c then 1 else 0) -
        (1 / (N : ℂ)) * (if a = b ∧ c = d then 1 else 0)) := by
  have hNpos : 0 < N := Fin.pos a
  set sN : ℂ := ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)
  set s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let elem : Option (Fin (N ^ 2 - 1)) → Matrix (Fin N) (Fin N) ℂ
    | none => sN • (1 : Matrix (Fin N) (Fin N) ℂ)
    | some r => s2 • gen.mat r
  have hsN_sq : sN * sN = 1 / (N : ℂ) := by
    dsimp only [sN]; rw [← Complex.ofReal_mul, one_div_mul_one_div,
      Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hs2_sq : s2 * s2 = 2 := by
    dsimp only [s2]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hherm : ∀ x, (elem x)ᴴ = elem x := fun
    | none => by
      simp only [elem, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def, sN,
        Complex.conj_ofReal]
    | some r => by
      simp only [elem, Matrix.conjTranspose_smul, RCLike.star_def, s2, Complex.conj_ofReal,
        (gen.isHermitian r).eq]
  have hinner : ∀ x y, ((elem x)ᴴ * elem y).trace = if x = y then 1 else 0 := by
    intro x y; rw [hherm x]
    rcases x with _ | r <;> rcases y with _ | r'
    · simp only [elem, ↓reduceIte, Algebra.mul_smul_comm,
        Matrix.trace_smul, smul_eq_mul, mul_one, Matrix.trace_one, Fintype.card_fin]
      rw [← mul_assoc, hsN_sq]
      have hne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
      field_simp
    · simp [elem, gen.trace_zero]
    · simp [elem, gen.trace_zero]
    · simp only [elem, Option.some.injEq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Matrix.trace_smul, smul_eq_mul, gen.orthonormal]
      rw [← mul_assoc, hs2_sq]; split_ifs <;> ring
  have hli : LinearIndependent ℂ elem := by
    rw [Fintype.linearIndependent_iff]; intro g hg x
    have htr : ((elem x)ᴴ * ∑ y, g y • elem y).trace = 0 := by
      rw [hg, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_sum] at htr
    simp only [Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hinner,
      mul_ite, mul_one, mul_zero] at htr
    simpa using htr
  have hcard : Fintype.card (Option (Fin (N ^ 2 - 1))) =
      Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) := by
    rw [Fintype.card_option, Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one]
    have hge : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hNpos
    zify [hge]; ring
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ y, B y = elem y := fun y ↦ by simp [B]
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.single d c (1 : ℂ)
  have hrepr : ∀ x, B.repr M x = ((elem x)ᴴ * M).trace := by
    intro x; have hsum : ∑ y, B.repr M y • elem y = M := by simpa [hB] using B.sum_repr M
    have htr := congr_arg Matrix.trace (congr_arg ((elem x)ᴴ * ·) hsum)
    rw [Matrix.mul_sum] at htr
    simp only [Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hinner,
      mul_ite, mul_one, mul_zero] at htr
    simpa using htr
  have hM : M = ∑ x, ((elem x)ᴴ * M).trace • elem x := by
    conv_lhs => rw [← B.sum_repr M]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hrepr x, hB x]
  have hstarN : star sN = sN := Complex.conj_ofReal _
  have hstar2 : star s2 = s2 := Complex.conj_ofReal _
  have hab := congr_fun (congr_fun hM a) b
  rw [Fintype.sum_option] at hab
  simp only [M, elem, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, (gen.isHermitian _).eq,
    hstarN, hstar2, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul,
    Matrix.single_apply, Matrix.one_apply, trace_mul_single] at hab
  have htrM : (Matrix.single d c (1 : ℂ)).trace = if c = d then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
    by_cases hcd : c = d
    · subst hcd; simp
    · have hemp : (Finset.univ.filter fun x : Fin N ↦ d = x ∧ c = x) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        rintro rfl h; exact hcd h
      simp [hcd, hemp]
  rw [htrM] at hab
  have h1 : (if d = a ∧ c = b then (1 : ℂ) else 0) = if a = d ∧ b = c then 1 else 0 := by
    simp [eq_comm]
  have h2 : (sN * if c = d then (1 : ℂ) else 0) * (sN * if a = b then 1 else 0) =
      (1 / (N : ℂ)) * (if a = b ∧ c = d then 1 else 0) := by
    calc (sN * if c = d then (1 : ℂ) else 0) * (sN * if a = b then 1 else 0)
        = (sN * sN) * ((if a = b then 1 else 0) * (if c = d then 1 else 0)) := by ring
      _ = (1 / (N : ℂ)) * (if a = b ∧ c = d then 1 else 0) := by
        rw [hsN_sq]; by_cases ha : a = b <;> by_cases hc : c = d <;> simp [ha, hc]
  have h3 : ∑ r : Fin (N ^ 2 - 1), s2 * gen.mat r c d * (s2 * gen.mat r a b) =
      2 * ∑ r : Fin (N ^ 2 - 1), gen.mat r a b * gen.mat r c d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc s2 * gen.mat r c d * (s2 * gen.mat r a b)
        = (s2 * s2) * (gen.mat r a b * gen.mat r c d) := by ring
      _ = 2 * (gen.mat r a b * gen.mat r c d) := by rw [hs2_sq]
  rw [h1, h2, h3] at hab
  calc ∑ r : Fin (N ^ 2 - 1), gen.mat r a b * gen.mat r c d
      = (1 / 2 : ℂ) * ((1 / (N : ℂ)) * (if a = b ∧ c = d then 1 else 0) +
          2 * ∑ r : Fin (N ^ 2 - 1), gen.mat r a b * gen.mat r c d -
          (1 / (N : ℂ)) * (if a = b ∧ c = d then 1 else 0)) := by ring
    _ = (1 / 2 : ℂ) * ((if a = d ∧ b = c then 1 else 0) -
          (1 / (N : ℂ)) * (if a = b ∧ c = d then 1 else 0)) := by
        rw [← hab]

/-- Real part `∑_{a,b} Re([λ^{(r)}]_{ab}) c†_{i,a} c_{i,b}` of the local `SU(N)` generator
`λ_i^{(r)}` on `FockSpace V N`. -/
@[expose] noncomputable def sunGenReOp [DecidableEq V] (gen : SUNGenerators N)
    (r : Fin (N ^ 2 - 1)) (i : V) : Module.End ℝ (FockSpace V N) :=
  ∑ a : Fin N, ∑ b : Fin N, (gen.mat r a b).re • (createOp i a ∘ₗ annihilateOp i b)

/-- Definitional expansion of `sunGenReOp`. -/
theorem sunGenReOp_def [DecidableEq V] (gen : SUNGenerators N) (r : Fin (N ^ 2 - 1)) (i : V) :
    sunGenReOp (V := V) gen r i =
      ∑ a : Fin N, ∑ b : Fin N, (gen.mat r a b).re • (createOp i a ∘ₗ annihilateOp i b) := rfl

/-- Imaginary part `∑_{a,b} Im([λ^{(r)}]_{ab}) c†_{i,a} c_{i,b}` of the local `SU(N)` generator
`λ_i^{(r)}` on `FockSpace V N`. -/
@[expose] noncomputable def sunGenImOp [DecidableEq V] (gen : SUNGenerators N)
    (r : Fin (N ^ 2 - 1)) (i : V) : Module.End ℝ (FockSpace V N) :=
  ∑ a : Fin N, ∑ b : Fin N, (gen.mat r a b).im • (createOp i a ∘ₗ annihilateOp i b)

/-- Definitional expansion of `sunGenImOp`. -/
theorem sunGenImOp_def [DecidableEq V] (gen : SUNGenerators N) (r : Fin (N ^ 2 - 1)) (i : V) :
    sunGenImOp (V := V) gen r i =
      ∑ a : Fin N, ∑ b : Fin N, (gen.mat r a b).im • (createOp i a ∘ₗ annihilateOp i b) := rfl

/-- Bilinear `SU(N)` generator contraction `λ_i · λ_j = ∑_{r=1}^{N^2-1} λ_i^{(r)} λ_j^{(r)}`
on `FockSpace V N`, decomposed into Hermitian real and skew-Hermitian imaginary parts. -/
@[expose] noncomputable def heisenbergDotOp [DecidableEq V] (gen : SUNGenerators N) (i j : V) :
    Module.End ℝ (FockSpace V N) :=
  ∑ r : Fin (N ^ 2 - 1),
    (sunGenReOp gen r i ∘ₗ sunGenReOp gen r j - sunGenImOp gen r i ∘ₗ sunGenImOp gen r j)

/-- Definitional expansion of `heisenbergDotOp`. -/
theorem heisenbergDotOp_def [DecidableEq V] (gen : SUNGenerators N) (i j : V) :
    heisenbergDotOp (V := V) gen i j =
      ∑ r : Fin (N ^ 2 - 1),
        (sunGenReOp gen r i ∘ₗ sunGenReOp gen r j - sunGenImOp gen r i ∘ₗ sunGenImOp gen r j) := rfl

/-- The two-site `SU(N)` Heisenberg exchange operator
`J_{ij} = (J / 2)(P_{ij} - 1) n_i n_j` on `FockSpace V N` (Section IV, Eq. (17)). -/
@[expose] noncomputable def heisenbergBondOp [Fintype V] [LinearOrder V] (J : ℝ) (i j : V) :
    Module.End ℝ (FockSpace V N) :=
  ((1 / 2 : ℝ) * J) • ((siteFlavorSwapOp i j - LinearMap.id) ∘ₗ (siteNumOp i ∘ₗ siteNumOp j))

/-- Definitional expansion of `heisenbergBondOp`. -/
theorem heisenbergBondOp_def [Fintype V] [LinearOrder V] (J : ℝ) (i j : V) :
    heisenbergBondOp (V := V) (N := N) J i j =
      ((1 / 2 : ℝ) * J) • ((siteFlavorSwapOp i j - LinearMap.id) ∘ₗ (siteNumOp i ∘ₗ siteNumOp j)) :=
  rfl

private lemma create_annihilate_sameSite_fockBasis [Fintype V] [LinearOrder V]
    {S : Finset (V ×ₗ Fin N)} {i : V} {a₀ : Fin N}
    (hi : siteFlavorOpt S i = some a₀) (b : Fin N) :
    createOp i b (annihilateOp i a₀ (fockBasis S)) =
      fockBasis (insert (modeIdx i b) (S.erase (modeIdx i a₀))) := by
  have hm : modeIdx i a₀ ∈ S := mem_of_siteFlavorOpt_eq_some hi
  have hfi := (siteFlavorOpt_eq_some_iff S i a₀).mp hi
  rw [annihilateOp_fockBasis, ite_eq_left hm, map_smul, createOp_fockBasis]
  have hnot : modeIdx i b ∉ S.erase (modeIdx i a₀) := by
    intro hmem
    have h2 := Finset.mem_of_mem_erase hmem
    have hfilt : modeIdx i b ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
      Finset.mem_filter.mpr ⟨h2, rfl⟩
    rw [hfi, Finset.mem_singleton] at hfilt
    exact (Finset.ne_of_mem_erase hmem) hfilt
  rw [ite_eq_right hnot, smul_smul, ← pow_add]
  have hfilt_eq : (S.erase (modeIdx i a₀)).filter (· < modeIdx i b) =
      S.filter (· < modeIdx i a₀) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨⟨hne, hpS⟩, hlt⟩ ↦ ⟨hpS, ?_⟩, fun ⟨hpS, hlt⟩ ↦ ⟨⟨?_, hpS⟩, ?_⟩⟩
    · have hsite : (ofLex p).1 ≠ i := fun hs ↦ by
        have hf : p ∈ S.filter (fun q ↦ (ofLex q).1 = i) := Finset.mem_filter.mpr ⟨hpS, hs⟩
        rw [hfi, Finset.mem_singleton] at hf; exact hne hf
      exact Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_ne
        ((Prod.Lex.lt_iff.mp hlt).elim le_of_lt (fun h ↦ le_of_eq h.1)) hsite))
    · rintro rfl; exact lt_irrefl _ hlt
    · have hsite : (ofLex p).1 ≠ i := fun hs ↦ by
        have hf : p ∈ S.filter (fun q ↦ (ofLex q).1 = i) := Finset.mem_filter.mpr ⟨hpS, hs⟩
        rw [hfi, Finset.mem_singleton] at hf; exact lt_irrefl _ (hf ▸ hlt)
      exact Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_ne
        ((Prod.Lex.lt_iff.mp hlt).elim le_of_lt (fun h ↦ le_of_eq h.1)) hsite))
  rw [hfilt_eq, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul]

/-- Exact `SU(N)` Heisenberg exchange identity (Section IV, Eq. (17)) on single-occupancy
configurations: `J_{ij}(λ_i · λ_j - ((N-1)/(2N)) n_i n_j) = (J_{ij}/2)(P_{ij} - 1) n_i n_j`. -/
theorem heisenbergBondOp_eq_sun_generators [Fintype V] [LinearOrder V]
    (gen : SUNGenerators N) (J : ℝ) {i j : V} (hij : i ≠ j) {S : Finset (V ×ₗ Fin N)}
    (hS : IsSingleOccupancy S) :
    J • ((heisenbergDotOp gen i j -
      (((N : ℝ) - 1) / (2 * (N : ℝ))) • (siteNumOp i ∘ₗ siteNumOp j) :
        Module.End ℝ (FockSpace V N)) (fockBasis S)) =
    heisenbergBondOp J i j (fockBasis S) := by
  have hdot : heisenbergDotOp gen i j (fockBasis S) =
      (1 / 2 : ℝ) • (∑ a : Fin N, ∑ b : Fin N,
        createOp i a (annihilateOp i b (createOp j b (annihilateOp j a (fockBasis S))))) -
      (1 / (2 * (N : ℝ))) • siteNumOp i (siteNumOp j (fockBasis S)) := by
    have hcomp : ∀ a b c d : Fin N,
        ∑ r : Fin (N ^ 2 - 1),
          ((gen.mat r a b).re * (gen.mat r c d).re - (gen.mat r a b).im * (gen.mat r c d).im) =
        (1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
          (1 / (N : ℝ)) * (if a = b ∧ c = d then 1 else 0)) := by
      intro a b c d
      have hsum_re : (∑ r : Fin (N ^ 2 - 1), gen.mat r a b * gen.mat r c d).re =
          ∑ r : Fin (N ^ 2 - 1),
            ((gen.mat r a b).re * (gen.mat r c d).re -
              (gen.mat r a b).im * (gen.mat r c d).im) := by
        simp only [Complex.re_sum, Complex.mul_re]
      have hhalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := by
        intro z
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
      have hscale : ∀ z : ℂ, ((1 / (N : ℂ)) * z).re = (1 / (N : ℝ)) * z.re := by
        intro z
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
          Complex.re_ofReal_mul]
      rw [← hsum_re, sunGenerators_completeness gen a b c d, hhalf, Complex.sub_re, hscale]
      have hite1 : ((if a = d ∧ b = c then (1 : ℂ) else 0).re) =
          if a = d ∧ b = c then 1 else 0 := by
        by_cases h : a = d ∧ b = c <;> simp [h]
      have hite2 : ((if a = b ∧ c = d then (1 : ℂ) else 0).re) =
          if a = b ∧ c = d then 1 else 0 := by
        by_cases h : a = b ∧ c = d <;> simp [h]
      rw [hite1, hite2]
    have hdot_expand : heisenbergDotOp gen i j (fockBasis S) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          ((1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
            (1 / (N : ℝ)) * (if a = b ∧ c = d then 1 else 0))) •
          createOp i a (annihilateOp i b (createOp j c (annihilateOp j d (fockBasis S)))) := by
      have hterm_re : ∀ r : Fin (N ^ 2 - 1),
          sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) =
            ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
              ((gen.mat r a b).re * (gen.mat r c d).re) •
                createOp i a
                  (annihilateOp i b (createOp j c (annihilateOp j d (fockBasis S)))) := by
        intro r
        dsimp only [sunGenReOp]
        rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, map_sum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [LinearMap.sum_apply, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul, smul_smul]
      have hterm_im : ∀ r : Fin (N ^ 2 - 1),
          sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)) =
            ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
              ((gen.mat r a b).im * (gen.mat r c d).im) •
                createOp i a
                  (annihilateOp i b (createOp j c (annihilateOp j d (fockBasis S)))) := by
        intro r
        dsimp only [sunGenImOp]
        rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, map_sum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [LinearMap.sum_apply, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul, smul_smul]
      have hsub_in : ∀ r : Fin (N ^ 2 - 1),
          sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
            sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)) =
          ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            ((gen.mat r a b).re * (gen.mat r c d).re -
             (gen.mat r a b).im * (gen.mat r c d).im) •
              createOp i a (annihilateOp i b (createOp j c (annihilateOp j d (fockBasis S)))) := by
        intro r
        rw [hterm_re r, hterm_im r, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [sub_smul]
      dsimp only [heisenbergDotOp]
      simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [Finset.sum_congr rfl fun r _ ↦ hsub_in r]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_smul, hcomp a b c d]
    rw [hdot_expand]
    have hsplit_term : ∀ a b c d : Fin N,
        ((1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
          (1 / (N : ℝ)) * (if a = b ∧ c = d then 1 else 0))) •
          createOp i a (annihilateOp i b (createOp j c (annihilateOp j d (fockBasis S)))) =
        (1 / 2 : ℝ) • ((if a = d ∧ b = c then (1 : ℝ) else 0) •
          createOp i a (annihilateOp i b (createOp j c (annihilateOp j d (fockBasis S))))) -
        (1 / (2 * (N : ℝ))) • ((if a = b ∧ c = d then (1 : ℝ) else 0) •
          createOp i a (annihilateOp i b (createOp j c (annihilateOp j d (fockBasis S))))) := by
      intro a b c d
      rw [mul_sub, sub_smul, ← smul_smul, ← mul_assoc, ← smul_smul,
        show (1 / 2 : ℝ) * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ)) by ring]
    simp_rw [hsplit_term, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda; simp [Ne.symm hda]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hcb
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        simp [Ne.symm hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · congr 1
      simp only [siteNumOp_apply, numOp_apply, map_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; simp [Ne.symm hdc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro b _ hba
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  have hswap_eq : (∑ a : Fin N, ∑ b : Fin N,
      createOp i a (annihilateOp i b (createOp j b (annihilateOp j a (fockBasis S))))) =
      siteFlavorSwapOp i j (siteNumOp i (siteNumOp j (fockBasis S))) := by
    cases hSi : siteFlavorOpt S i with
    | none =>
      have hno_i := siteFlavorOpt_eq_none_of_isSingleOccupancy hS hSi
      have hcomm_ab : ∀ b a : Fin N,
          annihilateOp i b (annihilateOp j a (fockBasis S)) = 0 := fun b a ↦ by
        have hcomm := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm i j b a)
          (fockBasis S)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hcomm
        rw [eq_neg_of_add_eq_zero_left hcomm, annihilateOp_fockBasis, ite_eq_right (hno_i b),
          map_zero, neg_zero]
      have hnum : siteNumOp i (siteNumOp j (fockBasis S)) = 0 := by
        simp only [siteNumOp_apply, numOp_apply, map_sum]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have h1 := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm i j b a)
          (annihilateOp j a (fockBasis S))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
          Prod.mk.injEq, hij, false_and, ↓reduceIte] at h1
        rw [eq_neg_of_add_eq_zero_left h1, hcomm_ab b a, map_zero, neg_zero, map_zero]
      rw [hnum, map_zero]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have h1 := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm i j b b)
        (annihilateOp j a (fockBasis S))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Prod.mk.injEq,
        hij, false_and, ↓reduceIte] at h1
      rw [eq_neg_of_add_eq_zero_left h1, hcomm_ab b a, map_zero, neg_zero, map_zero]
    | some a₀ =>
      cases hSj : siteFlavorOpt S j with
      | none =>
        have hno_j := siteFlavorOpt_eq_none_of_isSingleOccupancy hS hSj
        have hnum : siteNumOp j (fockBasis S) = 0 := by
          simp only [siteNumOp_apply, numOp_apply, annihilateOp_fockBasis, ite_eq_right (hno_j _),
            map_zero, Finset.sum_const_zero]
        rw [hnum, map_zero, map_zero]
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        simp only [annihilateOp_fockBasis, ite_eq_right (hno_j a), map_zero]
      | some b₀ =>
        have hfi := (siteFlavorOpt_eq_some_iff S i a₀).mp hSi
        have hfj := (siteFlavorOpt_eq_some_iff S j b₀).mp hSj
        have hnumj : siteNumOp j (fockBasis S) = fockBasis S := by
          simp only [siteNumOp_apply, numOp_apply]
          rw [Finset.sum_eq_single b₀]
          · have h1 := create_annihilate_sameSite_fockBasis hSj b₀
            rwa [Finset.insert_erase (mem_of_siteFlavorOpt_eq_some hSj)] at h1
          · intro b _ hbb; simp only [annihilateOp_fockBasis]
            rw [ite_eq_right, map_zero]
            intro hm; have hf : modeIdx j b ∈ S.filter (fun p ↦ (ofLex p).1 = j) :=
              Finset.mem_filter.mpr ⟨hm, rfl⟩
            rw [hfj, Finset.mem_singleton] at hf; exact hbb (Prod.ext_iff.mp (ofLex_inj.mp hf)).2
          · intro hb; exact absurd (Finset.mem_univ b₀) hb
        have hnumi : siteNumOp i (fockBasis S) = fockBasis S := by
          simp only [siteNumOp_apply, numOp_apply]
          rw [Finset.sum_eq_single a₀]
          · have h1 := create_annihilate_sameSite_fockBasis hSi a₀
            rwa [Finset.insert_erase (mem_of_siteFlavorOpt_eq_some hSi)] at h1
          · intro a _ haa; simp only [annihilateOp_fockBasis]
            rw [ite_eq_right, map_zero]
            intro hm; have hf : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
              Finset.mem_filter.mpr ⟨hm, rfl⟩
            rw [hfi, Finset.mem_singleton] at hf; exact haa (Prod.ext_iff.mp (ofLex_inj.mp hf)).2
          · intro ha; exact absurd (Finset.mem_univ a₀) ha
        rw [hnumj, hnumi, siteFlavorSwapOp_fockBasis, ite_eq_right hij, hSi, hSj]
        rw [Finset.sum_eq_single b₀]
        · rw [Finset.sum_eq_single a₀]
          · rw [create_annihilate_sameSite_fockBasis hSj a₀]
            set S' := insert (modeIdx j a₀) (S.erase (modeIdx j b₀))
            have hS' : IsSingleOccupancy S' := by
              intro k
              by_cases hki : k = i
              · subst hki; have h1 : S'.filter (fun p ↦ (ofLex p).1 = k) = {modeIdx k a₀} := by
                  ext p; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
                    Finset.mem_singleton]
                  refine ⟨?_, fun hp ↦ ⟨Or.inr ⟨fun h ↦ hij
                    (congr_arg (fun q ↦ (ofLex q).1) (hp.symm.trans h)),
                    hp ▸ mem_of_siteFlavorOpt_eq_some hSi⟩, by simp [hp, ofLex_modeIdx_fst]⟩⟩
                  rintro ⟨rfl | ⟨_, hpS⟩, hpk⟩
                  · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) hij.symm
                  · have hf : p ∈ S.filter (fun q ↦ (ofLex q).1 = k) :=
                      Finset.mem_filter.mpr ⟨hpS, hpk⟩
                    rwa [hfi, Finset.mem_singleton] at hf
                rw [h1]; exact le_of_eq (Finset.card_singleton _)
              · by_cases hkj : k = j
                · subst hkj; have h1 : S'.filter (fun p ↦ (ofLex p).1 = k) = {modeIdx k a₀} := by
                    ext p; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
                      Finset.mem_singleton]
                    refine ⟨?_, fun hp ↦ ⟨Or.inl hp, by simp [hp, ofLex_modeIdx_fst]⟩⟩
                    rintro ⟨rfl | ⟨hneq, hpS⟩, hpk⟩
                    · rfl
                    · have hf : p ∈ S.filter (fun q ↦ (ofLex q).1 = k) :=
                        Finset.mem_filter.mpr ⟨hpS, hpk⟩
                      rw [hfj, Finset.mem_singleton] at hf; exact absurd hf hneq
                  rw [h1]; exact le_of_eq (Finset.card_singleton _)
                · have h1 : S'.filter (fun p ↦ (ofLex p).1 = k) =
                      S.filter (fun p ↦ (ofLex p).1 = k) := by
                    ext p; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                    refine ⟨?_, fun ⟨hpS, hpk⟩ ↦ ⟨Or.inr ⟨?_, hpS⟩, hpk⟩⟩
                    · rintro ⟨rfl | ⟨_, hpS⟩, hpk⟩
                      · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) (Ne.symm hkj)
                      · exact ⟨hpS, hpk⟩
                    · rintro rfl; exact hkj (by simpa [ofLex_modeIdx_fst] using hpk.symm)
                  rw [h1]; exact hS k
            have hSi' : siteFlavorOpt S' i = some a₀ := by
              refine siteFlavorOpt_of_isSingleOccupancy hS' ?_
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h ↦ hij (Prod.ext_iff.mp (ofLex_inj.mp h)).1,
                  mem_of_siteFlavorOpt_eq_some hSi⟩)
            rw [create_annihilate_sameSite_fockBasis hSi' b₀]
            have hne_ji : modeIdx j a₀ ≠ modeIdx i a₀ :=
              fun h ↦ hij (Prod.ext_iff.mp (ofLex_inj.mp h)).1.symm
            congr 1; ext p
            simp only [S', swapSiteModes, Finset.mem_insert, Finset.mem_erase]
            by_cases h1 : p = modeIdx i b₀ <;> by_cases h2 : p = modeIdx j a₀ <;>
              by_cases h3 : p = modeIdx i a₀ <;> by_cases h4 : p = modeIdx j b₀ <;>
              simp_all [hne_ji.symm]
          · intro b _ hba₀
            have h1 := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm i j b b)
              (annihilateOp j b₀ (fockBasis S))
            simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
              Prod.mk.injEq, hij, false_and, ↓reduceIte] at h1
            have hnotb : modeIdx i b ∉ S := by
              intro hm; have hf : modeIdx i b ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
                Finset.mem_filter.mpr ⟨hm, rfl⟩
              rw [hfi, Finset.mem_singleton] at hf
              exact hba₀ (Prod.ext_iff.mp (ofLex_inj.mp hf)).2
            have h2 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm i j b b₀)
              (fockBasis S)
            simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h2
            have hb0 : annihilateOp i b (annihilateOp j b₀ (fockBasis S)) = 0 := by
              rw [eq_neg_of_add_eq_zero_left h2, annihilateOp_fockBasis, ite_eq_right hnotb,
                map_zero, neg_zero]
            rw [eq_neg_of_add_eq_zero_left h1, hb0, map_zero, neg_zero, map_zero]
          · intro ha₀; exact absurd (Finset.mem_univ a₀) ha₀
        · intro a _ hab₀
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp only [annihilateOp_fockBasis]
          rw [ite_eq_right, map_zero, map_zero, map_zero]
          intro hm; have hf : modeIdx j a ∈ S.filter (fun p ↦ (ofLex p).1 = j) :=
            Finset.mem_filter.mpr ⟨hm, rfl⟩
          rw [hfj, Finset.mem_singleton] at hf; exact hab₀ (Prod.ext_iff.mp (ofLex_inj.mp hf)).2
        · intro hb₀; exact absurd (Finset.mem_univ b₀) hb₀
  simp only [heisenbergBondOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply]
  rw [hdot, hswap_eq]
  cases N with
  | zero =>
    have h0 : siteNumOp i (siteNumOp j (fockBasis S)) = 0 := by simp [siteNumOp_apply]
    rw [h0]; simp only [map_zero, sub_zero, smul_zero]
  | succ n =>
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [smul_sub, smul_smul, sub_sub, ← add_smul]
    congr 1
    · congr 1; ring
    · congr 1; field_simp; ring

private lemma toModeSet_eq_iff_of_injective_flavor [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) {flavor : Fin M → Fin N} (hflav : Function.Injective flavor)
    (σ τ : Equiv.Perm (Fin (M + 1))) :
    (permSingleHoleState e flavor σ).toModeSet =
      (permSingleHoleState e flavor τ).toModeSet ↔ σ = τ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hc := SingleHoleState.toModeSet_injective heq
  ext k
  have hk := congr_arg (fun s ↦ s.occ (e k)) hc
  simp only [permSingleHoleState_occ_apply] at hk
  cases h1 : σ k using Fin.cases with
  | zero =>
    rw [h1] at hk
    cases h2 : τ k using Fin.cases with
    | zero => rfl
    | succ m => rw [h2] at hk; simp at hk
  | succ m₁ =>
    rw [h1] at hk
    cases h2 : τ k using Fin.cases with
    | zero => rw [h2] at hk; simp at hk
    | succ m₂ =>
      rw [h2] at hk
      simp only [Fin.cases_succ, Option.some.injEq] at hk
      exact congr_arg (fun m : Fin M ↦ (m.succ : ℕ)) (hflav hk)

private lemma fockInner_signedPermState_eq [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) {flavor : Fin M → Fin N} (hflav : Function.Injective flavor)
    (σ τ : Equiv.Perm (Fin (M + 1))) :
    fockInner (signedPermState e flavor σ) (signedPermState e flavor τ) =
      if σ = τ then 1 else 0 := by
  rw [signedPermState_def, signedPermState_def, fockInner_smul_left, fockInner_smul_right,
    fockInner_fockBasis]
  by_cases hστ : σ = τ
  · subst hστ; rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsign : permSignFactor σ * permSignFactor σ = 1 := by
      rw [permSignFactor_def]
      set k := (σ.symm 0 : ℕ)
      set u := Equiv.Perm.sign σ
      have hz : (u : ℤ) * (u : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self]; rfl
      have hu1 : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
        exact_mod_cast hz
      calc (((-1 : ℝ) ^ k) * (u : ℝ)) * (((-1 : ℝ) ^ k) * (u : ℝ))
          = (((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k)) * ((u : ℝ) * (u : ℝ)) := by ring
        _ = ((-1 : ℝ) ^ (2 * k)) * 1 := by rw [← pow_add, ← two_mul, hu1]
        _ = 1 := by rw [Even.neg_one_pow (even_two_mul k), one_mul]
    rw [mul_one, hsign]
  · have hset : (permSingleHoleState e flavor σ).toModeSet ≠
        (permSingleHoleState e flavor τ).toModeSet :=
      fun h ↦ hστ ((toModeSet_eq_iff_of_injective_flavor e hflav σ τ).mp h)
    rw [ite_eq_right hστ, ite_eq_right hset, mul_zero, mul_zero]

/-- Exact off-diagonal matrix element of `heisenbergBondOp J (e i₀) (e j₀)` on signed
permutation states (Section IV, Eq. (17)): for `i₀ ≠ j₀` and `σ ≠ τ`,
`⟨σ | J_{e i₀, e j₀} | τ⟩ = -J / 2` when `τ i₀ ≠ 0`, `τ j₀ ≠ 0`, and `σ = τ * swap i₀ j₀`,
and `0` otherwise. -/
theorem fockInner_heisenbergBondOp_signedPermState [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) {flavor : Fin M → Fin N} (hflav : Function.Injective flavor)
    (J : ℝ) {i₀ j₀ : Fin (M + 1)} (hij : i₀ ≠ j₀) {σ τ : Equiv.Perm (Fin (M + 1))}
    (hne : σ ≠ τ) :
    fockInner (signedPermState e flavor σ)
      (heisenbergBondOp J (e i₀) (e j₀) (signedPermState e flavor τ)) =
      if τ i₀ ≠ 0 ∧ τ j₀ ≠ 0 ∧ σ = τ * Equiv.swap i₀ j₀ then -J / 2 else 0 := by
  set c := permSingleHoleState e flavor τ
  have hnum_site : ∀ k₀ : Fin (M + 1),
      siteNumOp (e k₀) (fockBasis c.toModeSet) = if τ k₀ ≠ 0 then fockBasis c.toModeSet else 0 := by
    intro k₀
    by_cases hk : τ k₀ ≠ 0
    · rw [ite_eq_left hk]
      obtain ⟨m, hm⟩ := Fin.exists_succ_eq.mpr hk
      have hocc : siteFlavorOpt c.toModeSet (e k₀) = some (flavor m) := by
        rw [siteFlavorOpt_toModeSet, permSingleHoleState_occ_apply, ← hm]; rfl
      simp only [siteNumOp_apply, numOp_apply]
      rw [Finset.sum_eq_single (flavor m)]
      · have h1 := create_annihilate_sameSite_fockBasis hocc (flavor m)
        rwa [Finset.insert_erase (mem_of_siteFlavorOpt_eq_some hocc)] at h1
      · intro b _ hbm; simp only [annihilateOp_fockBasis]
        rw [ite_eq_right, map_zero]
        intro hm'; have hf := (siteFlavorOpt_eq_some_iff _ _ _).mp hocc
        have hm'' : modeIdx (e k₀) b ∈ c.toModeSet.filter (fun p ↦ (ofLex p).1 = e k₀) :=
          Finset.mem_filter.mpr ⟨hm', rfl⟩
        rw [hf, Finset.mem_singleton] at hm''
        exact hbm (Prod.ext_iff.mp (ofLex_inj.mp hm'')).2
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · push Not at hk; rw [ite_eq_right (not_not.mpr hk)]
      simp only [siteNumOp_apply, numOp_apply, annihilateOp_fockBasis]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [ite_eq_right, map_zero]
      intro hm
      simp only [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd] at hm
      dsimp only [c] at hm
      rw [permSingleHoleState_occ_apply] at hm
      simp [hk] at hm
  by_cases hocc : τ i₀ ≠ 0 ∧ τ j₀ ≠ 0
  · obtain ⟨hi, hj⟩ := hocc
    have hnum_both : (siteNumOp (e i₀) ∘ₗ siteNumOp (e j₀)) (signedPermState e flavor τ) =
        signedPermState e flavor τ := by
      rw [signedPermState_def, LinearMap.comp_apply, map_smul, map_smul, hnum_site j₀,
        ite_eq_left hj, hnum_site i₀, ite_eq_left hi]
    dsimp only [heisenbergBondOp, LinearMap.smul_apply]
    rw [LinearMap.comp_apply, hnum_both, LinearMap.sub_apply, LinearMap.id_apply,
      siteFlavorSwapOp_signedPermState e flavor τ hij hi hj, sub_eq_add_neg,
      ← neg_one_smul ℝ (signedPermState e flavor τ), fockInner_smul_right, fockInner_add_right,
      fockInner_smul_right,
      show fockInner (signedPermState e flavor σ)
          (-signedPermState e flavor (τ * Equiv.swap i₀ j₀)) =
          -fockInner (signedPermState e flavor σ)
            (signedPermState e flavor (τ * Equiv.swap i₀ j₀)) from by
        rw [← neg_one_smul ℝ (signedPermState e flavor (τ * Equiv.swap i₀ j₀)),
          fockInner_smul_right]; ring,
      fockInner_signedPermState_eq e hflav, fockInner_signedPermState_eq e hflav, ite_eq_right hne]
    simp only [hi, hj, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> ring
  · rw [ite_eq_right (fun h ↦ hocc ⟨h.1, h.2.1⟩)]
    have hzero : (siteNumOp (e i₀) ∘ₗ siteNumOp (e j₀)) (signedPermState e flavor τ) = 0 := by
      rw [signedPermState_def, LinearMap.comp_apply, map_smul, map_smul, hnum_site j₀]
      by_cases hj : τ j₀ ≠ 0
      · have hi : ¬ τ i₀ ≠ 0 := fun hi ↦ hocc ⟨hi, hj⟩
        rw [ite_eq_left hj, hnum_site i₀, ite_eq_right hi, smul_zero]
      · rw [ite_eq_right hj, map_zero, smul_zero]
    dsimp only [heisenbergBondOp, LinearMap.smul_apply]
    rw [LinearMap.comp_apply, hzero]
    simp

end SUNHeisenberg

end Papers.arxiv_2307_09500
