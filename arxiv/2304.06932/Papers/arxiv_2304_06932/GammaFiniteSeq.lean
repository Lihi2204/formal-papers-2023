module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v1),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.Single
public import TauCeti.Algebra.DirectSum.Internal
public import Papers.arxiv_2304_06932.BDFModuleCat
public import Papers.arxiv_2304_06932.GradedTensorExterior
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.DirectSum.FiniteSupport

/-!
# `Γ`-Finite Sequences, Graded Direct Sums, and Tensor Double Complexes

This file formalizes Section 7 (Definition 11), Section 8.2 (Lemma 13 and Corollary 4), and
Section 11.2 (Lemma 25) of Nathaniel Gallup, *The Grothendieck Ring of Certain Non-Noetherian
Group-Graded Algebras via $K$-Series* (`arXiv:2304.06932v1`), proved under standard Lean axioms:

* `IsGammaFiniteSeq` and `IsGammaFiniteComplex`: `Γ`-finite sequences and chain complexes in
  `BDFModuleCat 𝒜` (Definition 11), uniform vanishing on finite sets and cone downward closures,
  and closure under strictly monotone subsequences, submodules, quotients, products, and
  eventually zero sequences.
* `directSumPieces`, `isBDFGraded_submodule_directSumPieces`, and
  `gammaFiniteSubmoduleDirectSumObj`: internal `Γ`-grading on direct sums `⨁ i : I, M i` and BDF
  closure for `⨁_{n ∈ U} Q_n`, `⨁_{n ∈ U} M_n`, and `⨁_{n ∈ U} (M_n ⧸ Q_n)` (Lemma 25).
* `IsDoubleGammaFinitePieces`, `isDoubleGammaFinitePieces_tensor`, and
  `isGammaFiniteComplex_tensorRightChainComplex`: double `Γ`-finiteness of `M_• ⊗_R N_•` for
  `Γ`-finite sequences (Lemma 13) and `Γ`-finiteness of `C ⊗_R N` (Corollary 4), together with
  counterexamples on PDCF algebras and `CoxPolyRing k (fun j ↦ j + 1)` without `Γ`-finiteness.
-/

public section

namespace Papers.arxiv_2304_06932

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Pointwise TensorProduct

/-! ### `Γ`-Finite Sequences and Chain Complexes of BDF Modules (Section 7, Definition 11) -/

section GammaFiniteSeq
universe v v' w uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- A sequence `M : ℕ → BDFModuleCat 𝒜` of BDF `Γ`-graded `R`-modules is `Γ`-finite if
`⋃ n, Supp_Γ(M n)` is finitely bounded below and downward finite with respect to `imageMonoid 𝒜`,
and for every `g ∈ Γ`, `(M n)_g = ⊥` for all sufficiently large `n`. -/
structure IsGammaFiniteSeq (M : ℕ → BDFModuleCat.{v} 𝒜) : Prop where
  /-- The union of the graded supports of `M n` is finitely bounded below with respect to `Q`. -/
  finitelyBoundedBelow_iUnion :
    IsConeFinitelyBoundedBelow (imageMonoid 𝒜) (⋃ n : ℕ, gradedSupport (M n).piece)
  /-- The union of the graded supports of `M n` is downward finite with respect to `Q`. -/
  downwardFinite_iUnion :
    IsConeDownwardFinite (imageMonoid 𝒜) (⋃ n : ℕ, gradedSupport (M n).piece)
  /-- Every fixed degree piece `(M n)_g` vanishes for all sufficiently large indices `n`. -/
  eventually_piece_eq_bot : ∀ g : Γ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (M n).piece g = ⊥

/-- Explicit logical characterization of `IsGammaFiniteSeq`. -/
theorem isGammaFiniteSeq_iff {M : ℕ → BDFModuleCat.{v} 𝒜} :
    IsGammaFiniteSeq M ↔
      IsConeFinitelyBoundedBelow (imageMonoid 𝒜) (⋃ n : ℕ, gradedSupport (M n).piece) ∧
        IsConeDownwardFinite (imageMonoid 𝒜) (⋃ n : ℕ, gradedSupport (M n).piece) ∧
        ∀ g : Γ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (M n).piece g = ⊥ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A chain complex `⋯ → C_2 → C_1 → C_0 → 0` in `BDFModuleCat 𝒜` is `Γ`-finite if its underlying
sequence of objects `C.X` is `Γ`-finite. -/
abbrev IsGammaFiniteComplex (C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ) : Prop :=
  IsGammaFiniteSeq C.X
@[simp] theorem isGammaFiniteComplex_iff (C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ) :
    IsGammaFiniteComplex C ↔ IsGammaFiniteSeq C.X := Iff.rfl

/-- For a `Γ`-finite sequence `M` and degree `g : Γ`, `{n : ℕ | (M n).piece g ≠ ⊥}` is finite. -/
theorem IsGammaFiniteSeq.finite_not_bot {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (g : Γ) : {n : ℕ | (M n).piece g ≠ ⊥}.Finite := by
  obtain ⟨N, hN⟩ := hM.eventually_piece_eq_bot g
  refine (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ Finset.mem_range.mpr ?_
  by_contra hnot; exact hn (hN n (Nat.le_of_not_lt hnot))

/-- Uniform eventual vanishing of `(M n).piece g` across any finite set `W : Finset Γ`. -/
theorem IsGammaFiniteSeq.eventually_finset_piece_eq_bot {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (W : Finset Γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g ∈ W, (M n).piece g = ⊥ := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ hg ↦ False.elim (Finset.notMem_empty _ hg)⟩
  | insert a s _ ih =>
    obtain ⟨N₁, hN₁⟩ := hM.eventually_piece_eq_bot a; obtain ⟨N₂, hN₂⟩ := ih
    refine ⟨max N₁ N₂, fun n hn g hg ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hgs
    · exact hN₁ n ((le_max_left N₁ N₂).trans hn)
    · exact hN₂ n ((le_max_right N₁ N₂).trans hn) g hgs

/-- Finiteness of `(⋃ n, Supp_Γ(M n)) ∩ {g : Γ | ∃ u ∈ U, g ≤_Q u}` for any `U : Finset Γ`. -/
theorem IsGammaFiniteSeq.finite_iUnion_inter_coneIicSet {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (U : Finset Γ) :
    ((⋃ n : ℕ, gradedSupport (M n).piece) ∩
      {g : Γ | ∃ u ∈ U, coneLE (imageMonoid 𝒜) g u}).Finite :=
  (U.finite_toSet.biUnion fun u _ ↦ isConeDownwardFinite_iff.mp hM.downwardFinite_iUnion u).subset
    fun _ ⟨hg, _, huU, hle⟩ ↦ Set.mem_biUnion huU ⟨hg, hle⟩

/-- For any `Γ`-finite sequence `M` and `U : Finset Γ`, there exists `N : ℕ` such that for all
`n ≥ N` and every `g : Γ` with `∃ u ∈ U, g ≤_Q u`, `(M n).piece g = ⊥`. -/
theorem IsGammaFiniteSeq.eventually_coneIicSet_piece_eq_bot {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (U : Finset Γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ g : Γ, (∃ u ∈ U, coneLE (imageMonoid 𝒜) g u) → (M n).piece g = ⊥ := by
  let hfin := hM.finite_iUnion_inter_coneIicSet U
  obtain ⟨N, hN⟩ := hM.eventually_finset_piece_eq_bot hfin.toFinset
  refine ⟨N, fun n hn g hgu ↦ ?_⟩; by_contra hne
  exact hne (hN n hn g (hfin.mem_toFinset.mpr
    ⟨Set.mem_iUnion.mpr ⟨n, mem_gradedSupport_iff.mpr hne⟩, hgu⟩))

/-- Support inclusion comparison: if `Supp_Γ(N n) ⊆ Supp_Γ(M n)` for all `n` and `M` is `Γ`-finite,
then `N` is `Γ`-finite. -/
theorem IsGammaFiniteSeq.of_gradedSupport_subset {M : ℕ → BDFModuleCat.{v} 𝒜}
    {N : ℕ → BDFModuleCat.{v'} 𝒜} (hM : IsGammaFiniteSeq M)
    (hsub : ∀ n : ℕ, gradedSupport (N n).piece ⊆ gradedSupport (M n).piece) :
    IsGammaFiniteSeq N where
  finitelyBoundedBelow_iUnion := hM.finitelyBoundedBelow_iUnion.mono (Set.iUnion_mono hsub)
  downwardFinite_iUnion := hM.downwardFinite_iUnion.mono (Set.iUnion_mono hsub)
  eventually_piece_eq_bot g := by
    obtain ⟨K, hK⟩ := hM.eventually_piece_eq_bot g; refine ⟨K, fun n hn ↦ ?_⟩; by_contra hne
    exact mem_gradedSupport_iff.mp (hsub n (mem_gradedSupport_iff.mpr hne)) (hK n hn)

/-- Any sequence of graded submodules `Q n ≤ M n` of a `Γ`-finite sequence is `Γ`-finite. -/
theorem IsGammaFiniteSeq.submoduleObj {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (Q : ∀ n : ℕ, Submodule R (M n)) (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) :
    IsGammaFiniteSeq (fun n ↦ BDFModuleCat.submoduleObj (M n) (Q n) (hQ n)) :=
  hM.of_gradedSupport_subset fun n ↦ gradedSupport_submodulePieces_subset (M n).piece (Q n) (hQ n)

/-- Any sequence of graded quotients `(M n) ⧸ (Q n)` of a `Γ`-finite sequence is `Γ`-finite. -/
theorem IsGammaFiniteSeq.quotientObj {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (Q : ∀ n : ℕ, Submodule R (M n)) (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) :
    IsGammaFiniteSeq (fun n ↦ BDFModuleCat.quotientObj (M n) (Q n) (hQ n)) :=
  hM.of_gradedSupport_subset fun n ↦ gradedSupport_quotientPieces_subset (M n).piece (Q n) (hQ n)

/-- Universe-lifting every term of a `Γ`-finite sequence preserves `Γ`-finiteness. -/
theorem IsGammaFiniteSeq.uliftObj {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M) :
    IsGammaFiniteSeq (fun n ↦ BDFModuleCat.uliftObj.{w, v} (M n)) :=
  hM.of_gradedSupport_subset fun n ↦ by rw [BDFModuleCat.uliftObj_piece, gradedSupport_uliftPieces]

/-- Termwise isomorphic sequences in `BDFModuleCat 𝒜` preserve `Γ`-finiteness. -/
theorem IsGammaFiniteSeq.of_iso {M N : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (e : ∀ n : ℕ, M n ≅ N n) : IsGammaFiniteSeq N :=
  hM.of_gradedSupport_subset fun n _ hg ↦ by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (mem_gradedSupport_iff.mp hg)
    refine mem_gradedSupport_of_mem_ne_zero (BDFModuleCat.map_mem (e n).inv hy) fun h0 ↦ hy0 ?_
    have hcomp := congrArg (fun f : N n ⟶ N n ↦ f.hom y) (e n).inv_hom_id
    simp only [BDFModuleCat.hom_comp, LinearMap.comp_apply, BDFModuleCat.hom_id,
      LinearMap.id_apply, h0, map_zero] at hcomp; exact hcomp.symm

/-- Any strictly monotone subsequence `n ↦ M (φ n)` of a `Γ`-finite sequence is `Γ`-finite. -/
theorem IsGammaFiniteSeq.comp_strictMono {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsGammaFiniteSeq (fun n ↦ M (φ n)) where
  finitelyBoundedBelow_iUnion := hM.finitelyBoundedBelow_iUnion.mono
    (Set.iUnion_subset fun n ↦ Set.subset_iUnion (fun m ↦ gradedSupport (M m).piece) (φ n))
  downwardFinite_iUnion := hM.downwardFinite_iUnion.mono
    (Set.iUnion_subset fun n ↦ Set.subset_iUnion (fun m ↦ gradedSupport (M m).piece) (φ n))
  eventually_piece_eq_bot g := by
    obtain ⟨N, hN⟩ := hM.eventually_piece_eq_bot g
    exact ⟨N, fun n hn ↦ hN (φ n) (hn.trans (hφ.id_le n))⟩

/-- Alias for `IsGammaFiniteSeq.comp_strictMono`. -/
theorem IsGammaFiniteSeq.subseq {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsGammaFiniteSeq (fun n ↦ M (φ n)) := hM.comp_strictMono hφ
/-- Even-indexed subsequence `n ↦ M (2 * n)` of a `Γ`-finite sequence is `Γ`-finite. -/
theorem IsGammaFiniteSeq.even {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M) :
    IsGammaFiniteSeq (fun n ↦ M (2 * n)) := hM.comp_strictMono fun _ _ h ↦ by omega
/-- Odd-indexed subsequence `n ↦ M (2 * n + 1)` of a `Γ`-finite sequence is `Γ`-finite. -/
theorem IsGammaFiniteSeq.odd {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M) :
    IsGammaFiniteSeq (fun n ↦ M (2 * n + 1)) := hM.comp_strictMono fun _ _ h ↦ by omega

/-- Termwise binary product `n ↦ M n × N n` of two `Γ`-finite sequences is `Γ`-finite. -/
theorem IsGammaFiniteSeq.prodObj {M N : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (hN : IsGammaFiniteSeq N) :
    IsGammaFiniteSeq (fun n ↦ BDFModuleCat.prodObj (M n) (N n)) := by
  have hsupp : (⋃ n : ℕ, gradedSupport (BDFModuleCat.prodObj (M n) (N n)).piece) =
      (⋃ n : ℕ, gradedSupport (M n).piece) ∪ (⋃ n : ℕ, gradedSupport (N n).piece) := by
    ext g; simp [gradedSupport_prodPieces, exists_or]
  refine ⟨hsupp ▸ hM.finitelyBoundedBelow_iUnion.union hN.finitelyBoundedBelow_iUnion,
    hsupp ▸ hM.downwardFinite_iUnion.union hN.downwardFinite_iUnion, fun g ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hM.eventually_piece_eq_bot g; obtain ⟨N₂, hN₂⟩ := hN.eventually_piece_eq_bot g
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [BDFModuleCat.prodObj_piece, prodPieces_apply, hN₁ n ((le_max_left _ _).trans hn),
    hN₂ n ((le_max_right _ _).trans hn)]
  ext ⟨x, y⟩; simp

/-- Every zero object `X` in `BDFModuleCat 𝒜` has `X.piece g = ⊥` in every degree `g : Γ`. -/
theorem BDFModuleCat.piece_eq_bot_of_isZero {X : BDFModuleCat.{v} 𝒜} (hX : Limits.IsZero X)
    (g : Γ) : X.piece g = ⊥ := by
  have hid : (𝟙 X : X ⟶ X) = 0 := hX.eq_of_src (𝟙 X) 0
  have : Subsingleton X := ⟨fun x y ↦ by
    have hx := congrArg (fun f : X ⟶ X ↦ f.hom x) hid
    have hy := congrArg (fun f : X ⟶ X ↦ f.hom y) hid
    simp only [BDFModuleCat.hom_id, LinearMap.id_apply, BDFModuleCat.hom_zero,
      LinearMap.zero_apply] at hx hy; exact hx.trans hy.symm⟩
  exact Submodule.eq_bot_of_subsingleton

/-- Any sequence `M : ℕ → BDFModuleCat 𝒜` that is eventually zero is `Γ`-finite. -/
theorem IsGammaFiniteSeq.of_eventually_isZero {M : ℕ → BDFModuleCat.{v} 𝒜}
    (h : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Limits.IsZero (M n)) : IsGammaFiniteSeq M := by
  obtain ⟨N, hN⟩ := h
  have hsub : (⋃ n : ℕ, gradedSupport (M n).piece) ⊆
      ⋃ n ∈ Finset.range N, gradedSupport (M n).piece := fun g hg ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hg; refine Set.mem_biUnion (Finset.mem_range.mpr ?_) hn
    by_contra hge
    exact mem_gradedSupport_iff.mp hn
      (BDFModuleCat.piece_eq_bot_of_isZero (hN n (Nat.le_of_not_lt hge)) g)
  refine ⟨(IsConeFinitelyBoundedBelow.iUnion_finset (Finset.range N)
      fun n _ ↦ IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := (M n).piece)).mono hsub,
    (IsConeDownwardFinite.iUnion_finset (Finset.range N)
      fun n _ ↦ IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := (M n).piece)).mono hsub,
    fun g ↦ ⟨N, fun n hn ↦ BDFModuleCat.piece_eq_bot_of_isZero (hN n hn) g⟩⟩

/-- Single-term sequence `N_0 = N` and `N_{n + 1} = 0` in `BDFModuleCat 𝒜`. -/
noncomputable abbrev singleTermBDFSeq (N : BDFModuleCat.{v} 𝒜) : ℕ → BDFModuleCat.{v} 𝒜 :=
  fun n ↦ if n = 0 then N else BDFModuleCat.zeroObj
theorem singleTermBDFSeq_def (N : BDFModuleCat.{v} 𝒜) :
    singleTermBDFSeq N = fun n ↦ if n = 0 then N else BDFModuleCat.zeroObj := by rfl
@[simp] theorem singleTermBDFSeq_zero (N : BDFModuleCat.{v} 𝒜) : singleTermBDFSeq N 0 = N := by rfl
theorem singleTermBDFSeq_of_ne_zero (N : BDFModuleCat.{v} 𝒜) {n : ℕ} (hn : n ≠ 0) :
    singleTermBDFSeq N n = BDFModuleCat.zeroObj := by
  rw [singleTermBDFSeq_def]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)
/-- Every single-term sequence `N_0 = N`, `N_{n + 1} = 0` is `Γ`-finite. -/
theorem isGammaFiniteSeq_singleTermBDFSeq (N : BDFModuleCat.{v} 𝒜) :
    IsGammaFiniteSeq (singleTermBDFSeq N) :=
  IsGammaFiniteSeq.of_eventually_isZero ⟨1, fun n hn ↦ by
    rw [singleTermBDFSeq_of_ne_zero N (by omega)]; exact BDFModuleCat.isZero_zeroObj⟩
/-- Every single-object chain complex `(HomologicalComplex.single _ _ j).obj N` is `Γ`-finite. -/
theorem isGammaFiniteComplex_single (N : BDFModuleCat.{v} 𝒜) (j : ℕ) :
    IsGammaFiniteComplex ((HomologicalComplex.single (BDFModuleCat.{v} 𝒜)
      (ComplexShape.down ℕ) j).obj N) :=
  IsGammaFiniteSeq.of_eventually_isZero ⟨j + 1, fun n hn ↦
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) j N n (by omega)⟩

end GammaFiniteSeq

/-! ### Componentwise Graded Direct Sums and Submodule Closure (Section 11.2, Lemma 25) -/

section DirectSumPieces
universe uI v uk uΓ uR

section GeneralDirectSum
variable {k : Type uk} [CommRing k] {Γ : Type uΓ} {I : Type uI} {M : I → Type v}
  [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

/-- Componentwise `Γ`-grading on `⨁ i : I, M i`, with `g`-th piece `{x | ∀ i, x i ∈ ℳ i g}`. -/
def directSumPieces (ℳ : ∀ i, Γ → Submodule k (M i)) (g : Γ) : Submodule k (⨁ i : I, M i) :=
  TauCeti.DirectSum.piSubmodule (fun i ↦ ℳ i g)
theorem directSumPieces_def (ℳ : ∀ i, Γ → Submodule k (M i)) :
    directSumPieces ℳ = fun g ↦ TauCeti.DirectSum.piSubmodule (fun i ↦ ℳ i g) := by rfl
/-- Membership in `directSumPieces ℳ g` holds componentwise. -/
@[simp] theorem mem_directSumPieces_iff (ℳ : ∀ i, Γ → Submodule k (M i)) {g : Γ}
    {x : ⨁ i : I, M i} : x ∈ directSumPieces ℳ g ↔ ∀ i : I, x i ∈ ℳ i g :=
  TauCeti.DirectSum.mem_piSubmodule_iff (fun i ↦ ℳ i g) x

/-- Canonical `k`-linear equivalence `(⨁ i, M i)_g ≃ₗ[k] ⨁ i, (M i)_g`. -/
noncomputable def directSumPiecesEquiv (ℳ : ∀ i, Γ → Submodule k (M i)) (g : Γ) :
    directSumPieces ℳ g ≃ₗ[k] ⨁ i : I, ℳ i g :=
  (TauCeti.DirectSum.piSubmoduleEquiv (fun i ↦ ℳ i g)).symm
@[simp] theorem directSumPiecesEquiv_apply (ℳ : ∀ i, Γ → Submodule k (M i)) (g : Γ)
    (x : directSumPieces ℳ g) (i : I) :
    (directSumPiecesEquiv ℳ g x i : M i) = (x : ⨁ i : I, M i) i :=
  TauCeti.DirectSum.piSubmoduleEquiv_symm_apply (fun i ↦ ℳ i g) x i
@[simp] theorem coe_directSumPiecesEquiv_symm_apply (ℳ : ∀ i, Γ → Submodule k (M i)) (g : Γ)
    (y : ⨁ i : I, ℳ i g) (i : I) :
    ((directSumPiecesEquiv ℳ g).symm y : ⨁ i : I, M i) i = (y i : M i) := by
  change (TauCeti.DirectSum.piSubmoduleEquiv (fun i ↦ ℳ i g) y : ⨁ i : I, M i) i = (y i : M i)
  rw [TauCeti.DirectSum.piSubmoduleEquiv_apply, TauCeti.DirectSum.piInclusion_apply]

/-- A summand element `DirectSum.of M i m` with `m ∈ ℳ i g` lies in `directSumPieces ℳ g`. -/
theorem of_mem_directSumPieces [DecidableEq I] (ℳ : ∀ i, Γ → Submodule k (M i)) (i : I) {g : Γ}
    {m : M i} (hm : m ∈ ℳ i g) : DirectSum.of M i m ∈ directSumPieces ℳ g := by
  rw [← DirectSum.lof_eq_of k, directSumPieces_def]
  exact TauCeti.DirectSum.lof_mem_piSubmodule (fun j ↦ ℳ j g) i ⟨m, hm⟩
/-- An `R`-linear summand injection `DirectSum.lof R I M i m` with `m ∈ ℳ i g` lies in
`directSumPieces ℳ g`. -/
theorem lof_mem_directSumPieces {R : Type uR} [Semiring R] [∀ i, Module R (M i)] [DecidableEq I]
    (ℳ : ∀ i, Γ → Submodule k (M i)) (i : I) {g : Γ} {m : M i} (hm : m ∈ ℳ i g) :
    DirectSum.lof R I M i m ∈ directSumPieces ℳ g := by
  rw [DirectSum.lof_eq_of]; exact of_mem_directSumPieces ℳ i hm

/-- `directSumPieces ℳ` forms an internal direct sum decomposition of `⨁ i : I, M i` whenever each
`ℳ i` is an internal direct sum decomposition of `M i`. -/
theorem isInternal_directSumPieces [DecidableEq Γ] (ℳ : ∀ i, Γ → Submodule k (M i))
    [∀ i, DirectSum.Decomposition (ℳ i)] : DirectSum.IsInternal (directSumPieces ℳ) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0 g hg; refine DFinsupp.ext fun i ↦ ?_
    have hind := (DirectSum.Decomposition.isInternal (ℳ i)).submodule_iSupIndep
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (ℳ i)).mp hind s (fun g' ↦ v g' i)
      (fun g' hg' ↦ (mem_directSumPieces_iff ℳ).mp (hv g' hg') i) ?_ g hg
    have hsum : ∑ x ∈ s, v x i = (∑ x ∈ s, v x) i :=
      (map_sum (DirectSum.component k I M i) v s).symm
    rw [hsum, hv0]; rfl
  · rw [eq_top_iff]; rintro x -
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i m =>
      have hm : DirectSum.of M i m = ∑ g ∈ (DirectSum.decompose (ℳ i) m).support,
          DirectSum.of M i (DirectSum.decompose (ℳ i) m g : M i) := by
        rw [← map_sum, DirectSum.sum_support_decompose (ℳ i) m]
      rw [hm]
      exact Submodule.sum_mem _ fun g _ ↦ Submodule.mem_iSup_of_mem g
        (of_mem_directSumPieces ℳ i (DirectSum.decompose (ℳ i) m g).2)
    | add _ _ hx hy => exact add_mem hx hy

noncomputable instance instDecompositionDirectSumPieces [DecidableEq Γ]
    (ℳ : ∀ i, Γ → Submodule k (M i)) [∀ i, DirectSum.Decomposition (ℳ i)] :
    DirectSum.Decomposition (directSumPieces ℳ) :=
  (isInternal_directSumPieces ℳ).chooseDecomposition

instance instGradedSMulDirectSumPieces {R : Type uR} [AddCommMonoid Γ] [Semiring R] [Module k R]
    [∀ i, Module R (M i)] (𝒜 : Γ → Submodule k R) (ℳ : ∀ i, Γ → Submodule k (M i))
    [∀ i, SetLike.GradedSMul 𝒜 (ℳ i)] : SetLike.GradedSMul 𝒜 (directSumPieces ℳ) where
  smul_mem {_ _} _ _ hr hx :=
    (mem_directSumPieces_iff ℳ).mpr fun i ↦ SetLike.GradedSMul.smul_mem hr
      ((mem_directSumPieces_iff ℳ).mp hx i)

/-- `directSumPieces ℳ g` vanishes if and only if every component piece `ℳ i g` vanishes. -/
theorem directSumPieces_eq_bot_iff (ℳ : ∀ i, Γ → Submodule k (M i)) (g : Γ) :
    directSumPieces ℳ g = ⊥ ↔ ∀ i : I, ℳ i g = ⊥ := by
  classical
  refine ⟨fun hbot i ↦ (Submodule.eq_bot_iff (ℳ i g)).mpr fun m hm ↦ ?_,
    fun hall ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ DFinsupp.ext fun i ↦ ?_⟩
  · have hmem : DirectSum.of M i m ∈ (⊥ : Submodule k (⨁ j : I, M j)) :=
      hbot ▸ of_mem_directSumPieces ℳ i hm
    rw [Submodule.mem_bot] at hmem
    simpa using congrArg (fun z : ⨁ j : I, M j ↦ z i) hmem
  · have hxi : x i ∈ (⊥ : Submodule k (M i)) := hall i ▸ (mem_directSumPieces_iff ℳ).mp hx i
    rwa [Submodule.mem_bot] at hxi

/-- The graded support of `directSumPieces ℳ` is the union of the graded supports of `ℳ i`. -/
theorem gradedSupport_directSumPieces (ℳ : ∀ i, Γ → Submodule k (M i)) :
    gradedSupport (directSumPieces ℳ) = ⋃ i : I, gradedSupport (ℳ i) := by
  ext g; simp [mem_gradedSupport_iff, directSumPieces_eq_bot_iff]

/-- If every `ℳ i` is finite-dimensionally graded and `{i : I | ℳ i g ≠ ⊥}` is finite for each
`g : Γ`, then `directSumPieces ℳ` is finite-dimensionally graded. -/
theorem isFiniteDimGraded_directSumPieces (ℳ : ∀ i, Γ → Submodule k (M i))
    (hfd : ∀ i : I, IsFiniteDimGraded (ℳ i)) (hfin : ∀ g : Γ, {i : I | ℳ i g ≠ ⊥}.Finite) :
    IsFiniteDimGraded (directSumPieces ℳ) :=
  isFiniteDimGraded_iff.mpr fun g ↦ by
    classical
    let s : Finset I := (hfin g).toFinset
    have : ∀ i : s, Module.Finite k (ℳ i.1 g) := fun i ↦ isFiniteDimGraded_iff.mp (hfd i.1) g
    have hsub : ∀ i ∉ s, Subsingleton (ℳ i g) := fun i hi ↦ by
      have hbot : ℳ i g = ⊥ := by by_contra hne; exact hi ((hfin g).mem_toFinset.mpr hne)
      rw [hbot]; infer_instance
    have : Module.Finite k (⨁ i : I, ℳ i g) :=
      TauCeti.DirectSum.finite_of_subsingleton_notMem (R := k) (M := fun i ↦ ℳ i g) s hsub
    exact Module.Finite.equiv (directSumPiecesEquiv ℳ g).symm

end GeneralDirectSum

section DirectSumHomogeneousMaps
variable {k : Type uk} [CommRing k] {Γ : Type uΓ} [AddCommGroup Γ] {R : Type uR} [CommRing R]
  {I : Type uI} {M : I → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, Module k (M i)]

/-- Canonical summand inclusion `DirectSum.lof R I M i` is homogeneous of degree `0`. -/
theorem isHomogeneous_directSum_lof [DecidableEq I] (ℳ : ∀ i, Γ → Submodule k (M i)) (i : I) :
    TauCeti.LinearMap.IsHomogeneous (DirectSum.lof R I M i) (ℳ i) (directSumPieces ℳ) 0 :=
  isHomogeneous_zero_iff.mpr fun _ _ hx ↦ lof_mem_directSumPieces ℳ i hx
/-- Canonical component projection `DirectSum.component R I M i` is homogeneous of degree `0`. -/
theorem isHomogeneous_directSum_component (ℳ : ∀ i, Γ → Submodule k (M i)) (i : I) :
    TauCeti.LinearMap.IsHomogeneous (DirectSum.component R I M i) (directSumPieces ℳ) (ℳ i) 0 :=
  isHomogeneous_zero_iff.mpr fun _ _ hx ↦ (mem_directSumPieces_iff ℳ).mp hx i

/-- Universal-property map `DirectSum.toModule R I N f` out of a graded direct sum is homogeneous
of degree `0` whenever each component map `f i` is homogeneous of degree `0`. -/
theorem isHomogeneous_directSum_toModule [DecidableEq I] {N : Type*} [AddCommGroup N]
    [Module R N] [Module k N] {ℳ : ∀ i, Γ → Submodule k (M i)} {𝒩 : Γ → Submodule k N}
    {f : ∀ i, M i →ₗ[R] N} (hf : ∀ i : I, TauCeti.LinearMap.IsHomogeneous (f i) (ℳ i) 𝒩 0) :
    TauCeti.LinearMap.IsHomogeneous (DirectSum.toModule R I N f) (directSumPieces ℳ) 𝒩 0 := by
  refine isHomogeneous_zero_iff.mpr fun g x hx ↦ ?_
  have hy_all : ∀ y : ⨁ i : I, ℳ i g,
      DirectSum.toModule R I N f ((directSumPiecesEquiv ℳ g).symm y : ⨁ i : I, M i) ∈ 𝒩 g := by
    intro y; induction y using DirectSum.induction_on with
    | zero => simp
    | of i m =>
      have heq : ((directSumPiecesEquiv ℳ g).symm (DirectSum.of (fun j ↦ ℳ j g) i m) :
          ⨁ j : I, M j) = DirectSum.lof R I M i m.1 := by
        change (TauCeti.DirectSum.piSubmoduleEquiv (fun j ↦ ℳ j g)
          (DirectSum.of (fun j ↦ ℳ j g) i m) : ⨁ j : I, M j) = DirectSum.lof R I M i m.1
        rw [← DirectSum.lof_eq_of k, TauCeti.DirectSum.piSubmoduleEquiv_apply,
          TauCeti.DirectSum.piInclusion_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      rw [heq, DirectSum.toModule_lof]; exact isHomogeneous_zero_iff.mp (hf i) g m.1 m.2
    | add _ _ h₁ h₂ => rw [map_add, Submodule.coe_add, map_add]; exact add_mem h₁ h₂
  simpa using hy_all (directSumPiecesEquiv ℳ g ⟨x, hx⟩)

/-- Componentwise map `DirectSum.lmap f` between graded direct sums is homogeneous of degree `0`
whenever each `f i` is homogeneous of degree `0`. -/
theorem isHomogeneous_directSum_lmap {N : I → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, Module k (N i)] {ℳ : ∀ i, Γ → Submodule k (M i)}
    {𝒩 : ∀ i, Γ → Submodule k (N i)} {f : ∀ i, M i →ₗ[R] N i}
    (hf : ∀ i : I, TauCeti.LinearMap.IsHomogeneous (f i) (ℳ i) (𝒩 i) 0) :
    TauCeti.LinearMap.IsHomogeneous (DirectSum.lmap f) (directSumPieces ℳ)
      (directSumPieces 𝒩) 0 :=
  isHomogeneous_zero_iff.mpr fun g x hx ↦ (mem_directSumPieces_iff 𝒩).mpr fun i ↦ by
    rw [DirectSum.lmap_apply]
    exact isHomogeneous_zero_iff.mp (hf i) g (x i) ((mem_directSumPieces_iff ℳ).mp hx i)

end DirectSumHomogeneousMaps

section GammaFiniteDirectSums
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- Injective reindexing of a `Γ`-finite sequence has BDF `Γ`-graded direct sum. -/
theorem isBDFGraded_directSumPieces_of_injective {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) {I : Type uI} {e : I → ℕ} (he : Function.Injective e) :
    IsBDFGraded 𝒜 (directSumPieces (fun i : I ↦ (M (e i)).piece)) := by
  have hsub : gradedSupport (directSumPieces (fun i : I ↦ (M (e i)).piece)) ⊆
      ⋃ n : ℕ, gradedSupport (M n).piece := by
    rw [gradedSupport_directSumPieces]
    exact Set.iUnion_subset fun i ↦ Set.subset_iUnion (fun n ↦ gradedSupport (M n).piece) (e i)
  refine ⟨hM.finitelyBoundedBelow_iUnion.mono hsub, hM.downwardFinite_iUnion.mono hsub,
    isFiniteDimGraded_directSumPieces _
      (fun i ↦ IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := (M (e i)).piece)) fun g ↦
      (hM.finite_not_bot g).preimage he.injOn⟩

/-- For any `Γ`-finite sequence `M` and subset `U : Set ℕ`, `⨁ i : U, M i.1` is BDF `Γ`-graded. -/
theorem isBDFGraded_directSumPieces_of_isGammaFiniteSeq {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (U : Set ℕ) :
    IsBDFGraded 𝒜 (directSumPieces (fun i : U ↦ (M i.1).piece)) :=
  isBDFGraded_directSumPieces_of_injective hM Subtype.val_injective

/-- For any `Γ`-finite sequence `M`, graded `R`-submodules `Q n ≤ M n`, and subset `U : Set ℕ`,
the direct sum `⨁ i : U, Q i.1` is BDF `Γ`-graded. -/
theorem isBDFGraded_submodule_directSumPieces {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (Q : ∀ n : ℕ, Submodule R (M n))
    (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) (U : Set ℕ) :
    IsBDFGraded 𝒜
      (directSumPieces (fun i : U ↦ submodulePieces (M i.1).piece (Q i.1) (hQ i.1))) :=
  isBDFGraded_directSumPieces_of_isGammaFiniteSeq (hM.submoduleObj Q hQ) U

/-- For any `Γ`-finite sequence `M`, graded `R`-submodules `Q n ≤ M n`, and subset `U : Set ℕ`,
the direct sum of quotients `⨁ i : U, (M i.1) ⧸ (Q i.1)` is BDF `Γ`-graded. -/
theorem isBDFGraded_quotient_directSumPieces {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (Q : ∀ n : ℕ, Submodule R (M n))
    (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) (U : Set ℕ) :
    IsBDFGraded 𝒜
      (directSumPieces (fun i : U ↦ quotientPieces (M i.1).piece (Q i.1) (hQ i.1))) :=
  isBDFGraded_directSumPieces_of_isGammaFiniteSeq (hM.quotientObj Q hQ) U

/-- Bundled object `⨁ i : U, M i.1` in `BDFModuleCat.{v} 𝒜` for a `Γ`-finite sequence `M`. -/
noncomputable abbrev gammaFiniteDirectSumObj {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (U : Set ℕ) : BDFModuleCat.{v} 𝒜 :=
  { carrier := ⨁ i : U, M i.1, piece := directSumPieces (fun i : U ↦ (M i.1).piece)
    isBDF := isBDFGraded_directSumPieces_of_isGammaFiniteSeq hM U }
@[simp] theorem gammaFiniteDirectSumObj_piece {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (U : Set ℕ) :
    (gammaFiniteDirectSumObj hM U).piece = directSumPieces (fun i : U ↦ (M i.1).piece) := by rfl

/-- Bundled object `⨁ n : ℕ, M n` in `BDFModuleCat.{v} 𝒜` for a `Γ`-finite sequence `M`. -/
noncomputable abbrev gammaFiniteNatDirectSumObj {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) : BDFModuleCat.{v} 𝒜 :=
  { carrier := ⨁ n : ℕ, M n, piece := directSumPieces (fun n : ℕ ↦ (M n).piece)
    isBDF := isBDFGraded_directSumPieces_of_injective hM Function.injective_id }
@[simp] theorem gammaFiniteNatDirectSumObj_piece {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) :
    (gammaFiniteNatDirectSumObj hM).piece = directSumPieces (fun n : ℕ ↦ (M n).piece) := by rfl

/-- Bundled object `⨁ i : U, Q i.1` in `BDFModuleCat.{v} 𝒜` for graded submodules `Q n ≤ M n` of a
`Γ`-finite sequence `M` over any subset `U : Set ℕ`. -/
noncomputable abbrev gammaFiniteSubmoduleDirectSumObj {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (Q : ∀ n : ℕ, Submodule R (M n))
    (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) (U : Set ℕ) : BDFModuleCat.{v} 𝒜 :=
  { carrier := ⨁ i : U, Q i.1
    piece := directSumPieces (fun i : U ↦ submodulePieces (M i.1).piece (Q i.1) (hQ i.1))
    isBDF := isBDFGraded_submodule_directSumPieces hM Q hQ U }
@[simp] theorem gammaFiniteSubmoduleDirectSumObj_piece {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (Q : ∀ n : ℕ, Submodule R (M n))
    (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) (U : Set ℕ) :
    (gammaFiniteSubmoduleDirectSumObj hM Q hQ U).piece =
      directSumPieces (fun i : U ↦ submodulePieces (M i.1).piece (Q i.1) (hQ i.1)) := by rfl

/-- Bundled object `⨁ i : U, (M i.1) ⧸ (Q i.1)` in `BDFModuleCat.{v} 𝒜` for graded quotients of a
`Γ`-finite sequence `M` over any subset `U : Set ℕ`. -/
noncomputable abbrev gammaFiniteQuotientDirectSumObj {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (Q : ∀ n : ℕ, Submodule R (M n))
    (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) (U : Set ℕ) : BDFModuleCat.{v} 𝒜 :=
  { carrier := ⨁ i : U, (M i.1) ⧸ (Q i.1)
    piece := directSumPieces (fun i : U ↦ quotientPieces (M i.1).piece (Q i.1) (hQ i.1))
    isBDF := isBDFGraded_quotient_directSumPieces hM Q hQ U }
@[simp] theorem gammaFiniteQuotientDirectSumObj_piece {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (Q : ∀ n : ℕ, Submodule R (M n))
    (hQ : ∀ n : ℕ, IsGradedSubmodule (M n).piece (Q n)) (U : Set ℕ) :
    (gammaFiniteQuotientDirectSumObj hM Q hQ U).piece =
      directSumPieces (fun i : U ↦ quotientPieces (M i.1).piece (Q i.1) (hQ i.1)) := by rfl

end GammaFiniteDirectSums
end DirectSumPieces

/-! ### Tensor Double Complexes, Counterexamples, and Corollary 4 (Section 8.2, Lemma 13) -/

section DoubleGammaFinite
universe v v' w uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [AddCommGroup Γ] {R : Type uR} [CommRing R]
  [Algebra k R]

/-- A doubly indexed family of `Γ`-graded pieces `𝒟 i j : Γ → Submodule k (X i j)` is double
`Γ`-finite over `𝒜` if `⋃ i j, Supp_Γ(𝒟 i j)` is finitely bounded below and downward finite with
respect to `imageMonoid 𝒜`, and for every `g : Γ` there exists `n : ℕ` such that `𝒟 i j g = ⊥`
whenever `n ≤ i` or `n ≤ j`. -/
structure IsDoubleGammaFinitePieces {X : ℕ → ℕ → Type*} [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Module k (X i j)] (𝒜 : Γ → Submodule k R)
    (𝒟 : ∀ i j, Γ → Submodule k (X i j)) : Prop where
  /-- Union of all bigraded supports is finitely bounded below with respect to `imageMonoid 𝒜`. -/
  finitelyBoundedBelow_iUnion :
    IsConeFinitelyBoundedBelow (imageMonoid 𝒜) (⋃ (i : ℕ) (j : ℕ), gradedSupport (𝒟 i j))
  /-- Union of all bigraded supports is downward finite with respect to `imageMonoid 𝒜`. -/
  downwardFinite_iUnion :
    IsConeDownwardFinite (imageMonoid 𝒜) (⋃ (i : ℕ) (j : ℕ), gradedSupport (𝒟 i j))
  /-- Every fixed degree `g` vanishes outside a finite square `[0, n) × [0, n)`. -/
  eventually_piece_eq_bot : ∀ g : Γ, ∃ n : ℕ, ∀ i j : ℕ, (n ≤ i ∨ n ≤ j) → 𝒟 i j g = ⊥

/-- Explicit logical characterization of `IsDoubleGammaFinitePieces`. -/
theorem isDoubleGammaFinitePieces_iff {X : ℕ → ℕ → Type*} [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Module k (X i j)] {𝒜 : Γ → Submodule k R} {𝒟 : ∀ i j, Γ → Submodule k (X i j)} :
    IsDoubleGammaFinitePieces 𝒜 𝒟 ↔
      IsConeFinitelyBoundedBelow (imageMonoid 𝒜) (⋃ (i : ℕ) (j : ℕ), gradedSupport (𝒟 i j)) ∧
        IsConeDownwardFinite (imageMonoid 𝒜) (⋃ (i : ℕ) (j : ℕ), gradedSupport (𝒟 i j)) ∧
        ∀ g : Γ, ∃ n : ℕ, ∀ i j : ℕ, (n ≤ i ∨ n ≤ j) → 𝒟 i j g = ⊥ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- For any double `Γ`-finite family `𝒟` and `g : Γ`, `{p : ℕ × ℕ | 𝒟 p.1 p.2 g ≠ ⊥}` is finite. -/
theorem IsDoubleGammaFinitePieces.finite_not_bot {X : ℕ → ℕ → Type*} [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Module k (X i j)] {𝒜 : Γ → Submodule k R} {𝒟 : ∀ i j, Γ → Submodule k (X i j)}
    (h𝒟 : IsDoubleGammaFinitePieces 𝒜 𝒟) (g : Γ) : {p : ℕ × ℕ | 𝒟 p.1 p.2 g ≠ ⊥}.Finite := by
  obtain ⟨n, hn⟩ := h𝒟.eventually_piece_eq_bot g
  refine ((Finset.range n ×ˢ Finset.range n).finite_toSet).subset fun ⟨i, j⟩ hp ↦ ?_
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Finset.mem_coe,
    Finset.mem_range]
  exact ⟨by by_contra hi; exact hp (hn i j (Or.inl (Nat.le_of_not_lt hi))),
    by by_contra hj; exact hp (hn i j (Or.inr (Nat.le_of_not_lt hj)))⟩

/-- Any injectively reindexed direct sum of finite-dimensionally graded pieces from a double
`Γ`-finite family is BDF `Γ`-graded. -/
theorem IsDoubleGammaFinitePieces.isBDFGraded_directSumPieces_of_injective
    {X : ℕ → ℕ → Type*} [∀ i j, AddCommGroup (X i j)] [∀ i j, Module k (X i j)]
    {𝒜 : Γ → Submodule k R} {𝒟 : ∀ i j, Γ → Submodule k (X i j)}
    (h𝒟 : IsDoubleGammaFinitePieces 𝒜 𝒟) (hfd : ∀ i j : ℕ, IsFiniteDimGraded (𝒟 i j))
    {I : Type*} {e : I → ℕ × ℕ} (he : Function.Injective e) :
    IsBDFGraded 𝒜 (directSumPieces (fun a : I ↦ 𝒟 (e a).1 (e a).2)) := by
  have hsub : gradedSupport (directSumPieces (fun a : I ↦ 𝒟 (e a).1 (e a).2)) ⊆
      ⋃ (i : ℕ) (j : ℕ), gradedSupport (𝒟 i j) := by
    rw [gradedSupport_directSumPieces]
    exact Set.iUnion_subset fun a ↦
      Set.subset_iUnion₂ (s := fun i j ↦ gradedSupport (𝒟 i j)) (e a).1 (e a).2
  refine ⟨h𝒟.finitelyBoundedBelow_iUnion.mono hsub, h𝒟.downwardFinite_iUnion.mono hsub,
    isFiniteDimGraded_directSumPieces _ (fun a ↦ hfd (e a).1 (e a).2) fun g ↦
      (h𝒟.finite_not_bot g).preimage he.injOn⟩

section GradedAlgebraDouble
variable [DecidableEq Γ] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

/-- The graded `R`-tensor product `tensorPieces 𝒜 ℳ 𝒩` of two BDF `Γ`-graded `R`-modules is BDF. -/
theorem isBDFGraded_tensorPieces_of_isBDFGraded {M : Type v} {N : Type v'}
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]
    (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] [IsBDFGraded 𝒜 ℳ]
    (𝒩 : Γ → Submodule k N) [IsBDFGraded 𝒜 𝒩] :
    IsBDFGraded 𝒜 (tensorPieces 𝒜 ℳ 𝒩) := by
  have hsub : gradedSupport (tensorPieces 𝒜 ℳ 𝒩) ⊆ gradedSupport ℳ + gradedSupport 𝒩 := by
    simpa only [gradedSupport_def] using support_tensorPieces_subset_add 𝒜 ℳ 𝒩
  have hMfb := IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := ℳ)
  have hMdf := IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := ℳ)
  have hNfb := IsBDFGraded.finitelyBoundedBelow (𝒜 := 𝒜) (ℳ := 𝒩)
  have hNdf := IsBDFGraded.downwardFinite (𝒜 := 𝒜) (ℳ := 𝒩)
  refine ⟨(hMfb.add hNfb).mono hsub, (IsConeDownwardFinite.add hMfb hMdf hNfb hNdf).mono hsub,
    isFiniteDimGraded_iff.mpr fun u ↦ ?_⟩
  have : ∀ g, Module.Finite k (ℳ g) :=
    isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := ℳ))
  have : ∀ h, Module.Finite k (𝒩 h) :=
    isFiniteDimGraded_iff.mp (IsBDFGraded.finiteDimGraded (𝒜 := 𝒜) (ℳ := 𝒩))
  have hfin : {p : Γ × Γ | ℳ p.1 ≠ ⊥ ∧ 𝒩 p.2 ≠ ⊥ ∧ p.1 + p.2 = u}.Finite := by
    simpa only [mem_gradedSupport_iff] using finite_prod_of_add_eq hMfb hMdf hNfb hNdf u
  have : Module.Finite k (kTensorPieces ℳ 𝒩 u) := finite_kTensorPieces_of_finite_addFiber ℳ 𝒩 u hfin
  exact finite_tensorPieces_of_finite_kTensorPieces 𝒜 ℳ 𝒩 u

/-- The tensor double complex `fun i j ↦ tensorPieces 𝒜 (M i).piece (N j).piece` of two `Γ`-finite
sequences `M` and `N` of BDF `Γ`-graded `R`-modules is double `Γ`-finite. -/
theorem isDoubleGammaFinitePieces_tensor {M : ℕ → BDFModuleCat.{v} 𝒜}
    {N : ℕ → BDFModuleCat.{v'} 𝒜} (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N) :
    IsDoubleGammaFinitePieces 𝒜 (fun i j ↦ tensorPieces 𝒜 (M i).piece (N j).piece) := by
  let U : Set Γ := ⋃ i : ℕ, gradedSupport (M i).piece
  let V : Set Γ := ⋃ j : ℕ, gradedSupport (N j).piece
  have hsub : (⋃ (i : ℕ) (j : ℕ), gradedSupport (tensorPieces 𝒜 (M i).piece (N j).piece)) ⊆
      U + V := Set.iUnion₂_subset fun i j ↦ by
    have hij : gradedSupport (tensorPieces 𝒜 (M i).piece (N j).piece) ⊆
        gradedSupport (M i).piece + gradedSupport (N j).piece := by
      simpa only [gradedSupport_def] using support_tensorPieces_subset_add 𝒜 (M i).piece (N j).piece
    exact hij.trans (Set.add_subset_add
      (Set.subset_iUnion (fun a ↦ gradedSupport (M a).piece) i)
      (Set.subset_iUnion (fun b ↦ gradedSupport (N b).piece) j))
  refine ⟨(hM.finitelyBoundedBelow_iUnion.add hN.finitelyBoundedBelow_iUnion).mono hsub,
    (IsConeDownwardFinite.add hM.finitelyBoundedBelow_iUnion hM.downwardFinite_iUnion
      hN.finitelyBoundedBelow_iUnion hN.downwardFinite_iUnion).mono hsub, fun g ↦ ?_⟩
  have hP := finite_prod_of_add_eq hM.finitelyBoundedBelow_iUnion hM.downwardFinite_iUnion
    hN.finitelyBoundedBelow_iUnion hN.downwardFinite_iUnion g
  obtain ⟨n₁, hn₁⟩ := hM.eventually_finset_piece_eq_bot (hP.toFinset.image Prod.fst)
  obtain ⟨n₂, hn₂⟩ := hN.eventually_finset_piece_eq_bot (hP.toFinset.image Prod.snd)
  refine ⟨max n₁ n₂, fun i j hij ↦ ?_⟩
  rw [tensorPieces_eq_span, Submodule.span_eq_bot]
  rintro z ⟨u, v, rfl, x, hx, y, hy, rfl⟩
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne y 0 with rfl | hy0; · simp
  have huvP : (u, v) ∈ hP.toFinset := hP.mem_toFinset.mpr
    ⟨Set.mem_iUnion.mpr ⟨i, mem_gradedSupport_of_mem_ne_zero hx hx0⟩,
     Set.mem_iUnion.mpr ⟨j, mem_gradedSupport_of_mem_ne_zero hy hy0⟩, rfl⟩
  rcases hij with hi | hj
  · have hxbot : x ∈ (⊥ : Submodule k (M i)) :=
      hn₁ i ((le_max_left n₁ n₂).trans hi) u (Finset.mem_image_of_mem Prod.fst huvP) ▸ hx
    rw [Submodule.mem_bot] at hxbot; exact False.elim (hx0 hxbot)
  · have hybot : y ∈ (⊥ : Submodule k (N j)) :=
      hn₂ j ((le_max_right n₁ n₂).trans hj) v (Finset.mem_image_of_mem Prod.snd huvP) ▸ hy
    rw [Submodule.mem_bot] at hybot; exact False.elim (hy0 hybot)

/-- Setting `N_0 = N` and `N_{j + 1} = 0` in `isDoubleGammaFinitePieces_tensor` shows that
`⋃ i, Supp_Γ(M_i ⊗_R N)` is finitely bounded below. -/
theorem finitelyBoundedBelow_iUnion_tensorPieces_right {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (N : BDFModuleCat.{v'} 𝒜) :
    IsConeFinitelyBoundedBelow (imageMonoid 𝒜)
      (⋃ i : ℕ, gradedSupport (tensorPieces 𝒜 (M i).piece N.piece)) :=
  (isDoubleGammaFinitePieces_tensor hM
    (isGammaFiniteSeq_singleTermBDFSeq N)).finitelyBoundedBelow_iUnion.mono
    (Set.iUnion_mono fun i ↦ Set.subset_iUnion
      (fun j ↦ gradedSupport (tensorPieces 𝒜 (M i).piece (singleTermBDFSeq N j).piece)) 0)

/-- Setting `N_0 = N` and `N_{j + 1} = 0` in `isDoubleGammaFinitePieces_tensor` shows that
`⋃ i, Supp_Γ(M_i ⊗_R N)` is downward finite. -/
theorem downwardFinite_iUnion_tensorPieces_right {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (N : BDFModuleCat.{v'} 𝒜) :
    IsConeDownwardFinite (imageMonoid 𝒜)
      (⋃ i : ℕ, gradedSupport (tensorPieces 𝒜 (M i).piece N.piece)) :=
  (isDoubleGammaFinitePieces_tensor hM
    (isGammaFiniteSeq_singleTermBDFSeq N)).downwardFinite_iUnion.mono
    (Set.iUnion_mono fun i ↦ Set.subset_iUnion
      (fun j ↦ gradedSupport (tensorPieces 𝒜 (M i).piece (singleTermBDFSeq N j).piece)) 0)

/-- Setting `N_0 = N` and `N_{j + 1} = 0` in `isDoubleGammaFinitePieces_tensor` shows that for each
`g : Γ`, `(M_i ⊗_R N)_g = ⊥` for all sufficiently large `i : ℕ`. -/
theorem eventually_tensorPieces_right_eq_bot {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (N : BDFModuleCat.{v'} 𝒜) (g : Γ) :
    ∃ n : ℕ, ∀ i : ℕ, n ≤ i → tensorPieces 𝒜 (M i).piece N.piece g = ⊥ := by
  obtain ⟨n, hn⟩ := (isDoubleGammaFinitePieces_tensor hM
    (isGammaFiniteSeq_singleTermBDFSeq N)).eventually_piece_eq_bot g
  exact ⟨n, fun i hi ↦ hn i 0 (Or.inl hi)⟩

/-- Any sequence `T : ℕ → BDFModuleCat 𝒜` whose graded supports satisfy
`Supp_Γ(T i) ⊆ Supp_Γ(M_i ⊗_R N)` for a `Γ`-finite sequence `M` and BDF module `N` is `Γ`-finite. -/
theorem isGammaFiniteSeq_of_gradedSupport_subset_tensorPieces_right {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) (N : BDFModuleCat.{v'} 𝒜) {T : ℕ → BDFModuleCat.{w} 𝒜}
    (hsub : ∀ i : ℕ,
      gradedSupport (T i).piece ⊆ gradedSupport (tensorPieces 𝒜 (M i).piece N.piece)) :
    IsGammaFiniteSeq T where
  finitelyBoundedBelow_iUnion :=
    (finitelyBoundedBelow_iUnion_tensorPieces_right hM N).mono (Set.iUnion_mono hsub)
  downwardFinite_iUnion :=
    (downwardFinite_iUnion_tensorPieces_right hM N).mono (Set.iUnion_mono hsub)
  eventually_piece_eq_bot g := by
    obtain ⟨n, hn⟩ := eventually_tensorPieces_right_eq_bot hM N g
    refine ⟨n, fun i hi ↦ ?_⟩; by_contra hne
    exact mem_gradedSupport_iff.mp (hsub i (mem_gradedSupport_iff.mpr hne)) (hn i hi)

/-- Chain complex `C ⊗_R N` in `BDFModuleCat 𝒜` obtained by right-tensoring a chain complex `C`
with a BDF `Γ`-graded `R`-module `N`. -/
noncomputable abbrev tensorRightChainComplex (C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ)
    (N : BDFModuleCat.{v'} 𝒜) : ChainComplex (BDFModuleCat.{max v v'} 𝒜) ℕ :=
  ChainComplex.of
    (fun i ↦ { carrier := (C.X i) ⊗[R] N, piece := tensorPieces 𝒜 (C.X i).piece N.piece
               isBDF := isBDFGraded_tensorPieces_of_isBDFGraded (C.X i).piece N.piece })
    (fun i ↦ BDFModuleCat.ofHom (TensorProduct.map (C.d (i + 1) i).hom LinearMap.id)
      (isHomogeneous_tensorProduct_map 𝒜 (C.d (i + 1) i).isHomogeneous
        (TauCeti.LinearMap.isHomogeneous_id N.piece)))
    (fun i ↦ BDFModuleCat.hom_ext <| TensorProduct.ext' fun x _ ↦ by
      have hd := congrArg (fun f : C.X (i + 1 + 1) ⟶ C.X i ↦ f.hom x)
        (C.d_comp_d (i + 1 + 1) (i + 1) i)
      simp only [BDFModuleCat.hom_comp, LinearMap.comp_apply, BDFModuleCat.hom_zero,
        LinearMap.zero_apply] at hd; simp [hd])
@[simp] theorem tensorRightChainComplex_X_piece (C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ)
    (N : BDFModuleCat.{v'} 𝒜) (i : ℕ) :
    ((tensorRightChainComplex C N).X i).piece = tensorPieces 𝒜 (C.X i).piece N.piece := by rfl

/-- Tensoring a `Γ`-finite chain complex `C` of BDF `Γ`-graded `R`-modules with any BDF `Γ`-graded
`R`-module `N` produces a `Γ`-finite chain complex `C ⊗_R N`. -/
theorem isGammaFiniteComplex_tensorRightChainComplex {C : ChainComplex (BDFModuleCat.{v} 𝒜) ℕ}
    (hC : IsGammaFiniteComplex C) (N : BDFModuleCat.{v'} 𝒜) :
    IsGammaFiniteComplex (tensorRightChainComplex C N) :=
  isGammaFiniteSeq_of_gradedSupport_subset_tensorPieces_right hC N fun _ ↦ subset_rfl

/-- For two `Γ`-finite sequences `M` and `N` and any injective map `e : I → ℕ × ℕ`, the direct sum
`⨁ p : I, M_{(e p).1} ⊗_R N_{(e p).2}` is BDF `Γ`-graded. -/
theorem isBDFGraded_directSumPieces_tensor_of_injective {M : ℕ → BDFModuleCat.{v} 𝒜}
    {N : ℕ → BDFModuleCat.{v'} 𝒜} (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N)
    {I : Type*} {e : I → ℕ × ℕ} (he : Function.Injective e) :
    IsBDFGraded 𝒜
      (directSumPieces (fun p : I ↦ tensorPieces 𝒜 (M (e p).1).piece (N (e p).2).piece)) :=
  (isDoubleGammaFinitePieces_tensor hM hN).isBDFGraded_directSumPieces_of_injective
    (fun i j ↦ (isBDFGraded_tensorPieces_of_isBDFGraded (M i).piece (N j).piece).finiteDimGraded) he

/-- Bundled BDF object `⨁ p : ℕ × ℕ, M_{(e p).1} ⊗_R N_{(e p).2}` for an injective sublattice
embedding `e : ℕ × ℕ → ℕ × ℕ`. -/
noncomputable abbrev doubleTensorDirectSumObj {M : ℕ → BDFModuleCat.{v} 𝒜}
    {N : ℕ → BDFModuleCat.{v'} 𝒜} (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N)
    (e : ℕ × ℕ → ℕ × ℕ) (he : Function.Injective e) : BDFModuleCat.{max v v'} 𝒜 :=
  { carrier := ⨁ p : ℕ × ℕ, (M (e p).1) ⊗[R] (N (e p).2)
    piece := directSumPieces (fun p : ℕ × ℕ ↦ tensorPieces 𝒜 (M (e p).1).piece (N (e p).2).piece)
    isBDF := isBDFGraded_directSumPieces_tensor_of_injective hM hN he }
@[simp] theorem doubleTensorDirectSumObj_piece {M : ℕ → BDFModuleCat.{v} 𝒜}
    {N : ℕ → BDFModuleCat.{v'} 𝒜} (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N)
    (e : ℕ × ℕ → ℕ × ℕ) (he : Function.Injective e) :
    (doubleTensorDirectSumObj hM hN e he).piece =
      directSumPieces (fun p : ℕ × ℕ ↦ tensorPieces 𝒜 (M (e p).1).piece (N (e p).2).piece) := by
  rfl

/-- Column-sum sequence `j ↦ ⨁ i : ℕ, M_{φ i} ⊗_R N_j` in `BDFModuleCat 𝒜` for a `Γ`-finite
sequence `M`, an arbitrary sequence `N`, and an injective index map `φ : ℕ → ℕ`. -/
noncomputable abbrev columnSumTensorSeq {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (N : ℕ → BDFModuleCat.{v'} 𝒜) (φ : ℕ → ℕ) (hφ : Function.Injective φ) :
    ℕ → BDFModuleCat.{max v v'} 𝒜 := fun j ↦
  have hrow : IsGammaFiniteSeq (fun i ↦
      ({ carrier := (M i) ⊗[R] (N j), piece := tensorPieces 𝒜 (M i).piece (N j).piece
         isBDF := isBDFGraded_tensorPieces_of_isBDFGraded (M i).piece (N j).piece } :
        BDFModuleCat.{max v v'} 𝒜)) :=
    isGammaFiniteSeq_of_gradedSupport_subset_tensorPieces_right hM (N j) fun _ ↦ subset_rfl
  { carrier := ⨁ i : ℕ, (M (φ i)) ⊗[R] (N j)
    piece := directSumPieces (fun i : ℕ ↦ tensorPieces 𝒜 (M (φ i)).piece (N j).piece)
    isBDF := isBDFGraded_directSumPieces_of_injective hrow hφ }

/-- If `M` and `N` are `Γ`-finite sequences and `φ : ℕ → ℕ` is injective, then the column-sum
sequence `j ↦ ⨁ i : ℕ, M_{φ i} ⊗_R N_j` is `Γ`-finite. -/
theorem isGammaFiniteSeq_columnSumTensorSeq {M : ℕ → BDFModuleCat.{v} 𝒜}
    {N : ℕ → BDFModuleCat.{v'} 𝒜} (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N)
    (φ : ℕ → ℕ) (hφ : Function.Injective φ) :
    IsGammaFiniteSeq (columnSumTensorSeq hM N φ hφ) := by
  have hD := isDoubleGammaFinitePieces_tensor hM hN
  have hsub : (⋃ j : ℕ, gradedSupport (columnSumTensorSeq hM N φ hφ j).piece) ⊆
      ⋃ (a : ℕ) (b : ℕ), gradedSupport (tensorPieces 𝒜 (M a).piece (N b).piece) := by
    refine Set.iUnion_subset fun j ↦ ?_; rw [gradedSupport_directSumPieces]
    exact Set.iUnion_subset fun i ↦
      Set.subset_iUnion₂ (s := fun a b ↦ gradedSupport (tensorPieces 𝒜 (M a).piece (N b).piece))
        (φ i) j
  refine ⟨hD.finitelyBoundedBelow_iUnion.mono hsub, hD.downwardFinite_iUnion.mono hsub, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := hD.eventually_piece_eq_bot g
  exact ⟨n, fun j hj ↦ (directSumPieces_eq_bot_iff _ g).mpr fun i ↦ hn (φ i) j (Or.inr hj)⟩

/-- Diagonal total-sum sequence `m ↦ ⨁ p : {p : ℕ × ℕ // p.1 + p.2 = m}, M_{p.1} ⊗_R N_{p.2}` of
two `Γ`-finite BDF sequences `M` and `N`. -/
noncomputable abbrev totalTensorSeq {M : ℕ → BDFModuleCat.{v} 𝒜} {N : ℕ → BDFModuleCat.{v'} 𝒜}
    (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N) : ℕ → BDFModuleCat.{max v v'} 𝒜 := fun m ↦
  { carrier := ⨁ p : {p : ℕ × ℕ // p.1 + p.2 = m}, (M p.1.1) ⊗[R] (N p.1.2)
    piece := directSumPieces (fun p : {p : ℕ × ℕ // p.1 + p.2 = m} ↦
      tensorPieces 𝒜 (M p.1.1).piece (N p.1.2).piece)
    isBDF := isBDFGraded_directSumPieces_tensor_of_injective hM hN Subtype.val_injective }

/-- If `M` and `N` are `Γ`-finite sequences, then `totalTensorSeq hM hN` is `Γ`-finite. -/
theorem isGammaFiniteSeq_totalTensorSeq {M : ℕ → BDFModuleCat.{v} 𝒜}
    {N : ℕ → BDFModuleCat.{v'} 𝒜} (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N) :
    IsGammaFiniteSeq (totalTensorSeq hM hN) := by
  have hD := isDoubleGammaFinitePieces_tensor hM hN
  have hsub : (⋃ m : ℕ, gradedSupport (totalTensorSeq hM hN m).piece) ⊆
      ⋃ (i : ℕ) (j : ℕ), gradedSupport (tensorPieces 𝒜 (M i).piece (N j).piece) := by
    refine Set.iUnion_subset fun m ↦ ?_; rw [gradedSupport_directSumPieces]
    exact Set.iUnion_subset fun p ↦
      Set.subset_iUnion₂ (s := fun i j ↦ gradedSupport (tensorPieces 𝒜 (M i).piece (N j).piece))
        p.1.1 p.1.2
  refine ⟨hD.finitelyBoundedBelow_iUnion.mono hsub, hD.downwardFinite_iUnion.mono hsub, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := hD.eventually_piece_eq_bot g
  exact ⟨2 * n, fun m hm ↦ (directSumPieces_eq_bot_iff _ g).mpr fun ⟨⟨i, j⟩, hij⟩ ↦
    hn i j (by omega)⟩

end GradedAlgebraDouble

section Counterexamples
variable [DecidableEq Γ] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- Constant `Γ`-graded chain complex `⋯ → R → R → 0` with zero differentials on a PDCF algebra
`R`, all of whose terms are nonzero BDF `Γ`-graded `R`-modules. -/
noncomputable abbrev constRegularComplex : ChainComplex (BDFModuleCat.{uR} 𝒜) ℕ :=
  ChainComplex.of (fun _ : ℕ ↦ BDFModuleCat.regular 𝒜) (fun _ ↦ 0) (fun _ ↦ zero_comp)
@[simp] theorem constRegularComplex_X (i : ℕ) :
    (constRegularComplex 𝒜).X i = BDFModuleCat.regular 𝒜 := by rfl

/-- On any PDCF `Γ`-graded `k`-algebra `(R, 𝒜)`, every `(i, j)`-entry of the tensor double complex
of `constRegularComplex 𝒜` with itself has nonzero degree-`0` piece `(R ⊗_R R)_0 ≠ ⊥`. -/
theorem tensorPieces_constRegularComplex_zero_ne_bot (i j : ℕ) :
    tensorPieces 𝒜 ((constRegularComplex 𝒜).X i).piece
      ((constRegularComplex 𝒜).X j).piece 0 ≠ ⊥ := by
  have := IsPDCFAlgebra.nontrivial 𝒜; rw [Submodule.ne_bot_iff]
  refine ⟨(1 : R) ⊗ₜ[R] (1 : R), ?_, fun h0 ↦ ?_⟩
  · simpa using tmul_mem_tensorPieces 𝒜 𝒜 𝒜 (one_mem_degreeZero 𝒜) (one_mem_degreeZero 𝒜)
  · have h1 := congrArg (TensorProduct.lid R R) h0
    simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h1; exact one_ne_zero h1

/-- Counterexample without `Γ`-finiteness on any PDCF `Γ`-graded `k`-algebra: `constRegularComplex`
consists of BDF `Γ`-graded `R`-modules, yet its tensor double complex with itself is not double
`Γ`-finite. -/
theorem not_isDoubleGammaFinitePieces_constRegularComplex :
    ¬ IsDoubleGammaFinitePieces 𝒜 (fun i j ↦
      tensorPieces 𝒜 ((constRegularComplex 𝒜).X i).piece
        ((constRegularComplex 𝒜).X j).piece) := fun hD ↦ by
  obtain ⟨n, hn⟩ := hD.eventually_piece_eq_bot 0
  exact tensorPieces_constRegularComplex_zero_ne_bot 𝒜 n n (hn n n (Or.inl le_rfl))

/-- Shifted regular chain complex `M_i = R(i • g₀)` with zero differentials on a PDCF `Γ`-graded
`k`-algebra `R`. -/
noncomputable abbrev shiftedRegularComplex (g₀ : Γ) : ChainComplex (BDFModuleCat.{uR} 𝒜) ℕ :=
  ChainComplex.of (fun i : ℕ ↦ (BDFModuleCat.regular 𝒜).shiftObj (i • g₀)) (fun _ ↦ 0)
    (fun _ ↦ zero_comp)
@[simp] theorem shiftedRegularComplex_X (g₀ : Γ) (i : ℕ) :
    (shiftedRegularComplex 𝒜 g₀).X i = (BDFModuleCat.regular 𝒜).shiftObj (i • g₀) := by rfl

/-- In `shiftedRegularComplex 𝒜 g₀ ⊗_R constRegularComplex 𝒜`, degree `-(i • g₀)` belongs to the
graded support of the `(i, j)`-entry for all `i, j : ℕ`. -/
theorem neg_nsmul_mem_gradedSupport_shiftedRegularComplex (g₀ : Γ) (i j : ℕ) :
    -(i • g₀) ∈ gradedSupport (tensorPieces 𝒜 ((shiftedRegularComplex 𝒜 g₀).X i).piece
      ((constRegularComplex 𝒜).X j).piece) := by
  have := IsPDCFAlgebra.nontrivial 𝒜
  have hx : (GradedShift.of (1 : R) : GradedShift (i • g₀) R) ∈
      shiftPieces 𝒜 (i • g₀) (-(i • g₀)) := by
    rw [mem_shiftPieces_iff, add_neg_cancel]; exact one_mem_degreeZero 𝒜
  refine mem_gradedSupport_of_mem_ne_zero
    (by simpa using tmul_mem_tensorPieces 𝒜 (shiftPieces 𝒜 (i • g₀)) 𝒜 hx (one_mem_degreeZero 𝒜))
    fun h0 ↦ ?_
  have h1 := congrArg (fun z : GradedShift (i • g₀) R ⊗[R] R ↦
    (TensorProduct.rid R (GradedShift (i • g₀) R) z).val) h0
  simp only [TensorProduct.rid_tmul, one_smul, map_zero, GradedShift.val_zero] at h1
  exact one_ne_zero h1

end Counterexamples
end DoubleGammaFinite

section CoxCounterexamples

/-- Concrete instantiation on the integral-domain PDCF `ℤ^(ℕ)`-graded polynomial ring
`CoxPolyRing k (fun j ↦ j + 1)`: the tensor double complex of `constRegularComplex` with itself
is not double `Γ`-finite. -/
theorem not_isDoubleGammaFinitePieces_constRegularComplex_coxColGrading (k : Type*) [Field k] :
    ¬ IsDoubleGammaFinitePieces (coxColGrading k (fun j ↦ j + 1)) (fun i j ↦
      tensorPieces (coxColGrading k (fun j ↦ j + 1))
        ((constRegularComplex (coxColGrading k (fun j ↦ j + 1))).X i).piece
        ((constRegularComplex (coxColGrading k (fun j ↦ j + 1))).X j).piece) :=
  not_isDoubleGammaFinitePieces_constRegularComplex (coxColGrading k (fun j ↦ j + 1))

/-- Concrete counterexample on `CoxPolyRing k (fun j ↦ j + 1)` without `Γ`-finiteness: shifting
`M_i = R(i • e_0)` against the single-term `Γ`-finite complex `N_0 = R`, `N_{j + 1} = 0` produces
a union of graded supports that is not finitely bounded below with respect to `imageMonoid`. -/
theorem not_finitelyBoundedBelow_shiftedRegularComplex_coxColGrading (k : Type*) [Field k] :
    ¬ IsConeFinitelyBoundedBelow (imageMonoid (coxColGrading k (fun j ↦ j + 1)))
      (⋃ (i : ℕ) (j : ℕ), gradedSupport (tensorPieces (coxColGrading k (fun j ↦ j + 1))
        ((shiftedRegularComplex (coxColGrading k (fun j ↦ j + 1)) (Finsupp.single 0 1)).X i).piece
        (singleTermBDFSeq (BDFModuleCat.regular (coxColGrading k (fun j ↦ j + 1))) j).piece)) := by
  let 𝒜 := coxColGrading k (fun j ↦ j + 1); let g₀ : ℕ →₀ ℤ := Finsupp.single 0 1; intro hfbb
  rw [imageMonoid_coxColGrading (fun _ ↦ by omega), isConeFinitelyBoundedBelow_iff] at hfbb
  obtain ⟨B, hB⟩ := hfbb
  have hmemU : ∀ i : ℕ, -(i • g₀) ∈ ⋃ (a : ℕ) (b : ℕ),
      gradedSupport (tensorPieces 𝒜 ((shiftedRegularComplex 𝒜 g₀).X a).piece
        (singleTermBDFSeq (BDFModuleCat.regular 𝒜) b).piece) := fun i ↦
    Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨0,
      neg_nsmul_mem_gradedSupport_shiftedRegularComplex 𝒜 g₀ i 0⟩⟩
  by_cases hBne : B.Nonempty
  · let m : ℤ := B.sup' hBne (fun b ↦ -b 0); let i : ℕ := Int.toNat (max m 0) + 1
    obtain ⟨b, hbB, hle⟩ := hB (-(i • g₀)) (hmemU i)
    have hcoord : 0 ≤ (-(i • g₀) - b) 0 :=
      (mem_nonnegFinsuppSubmonoid_iff.mp (coneLE_iff_sub_mem.mp hle)) 0
    have hbm : -b 0 ≤ m := Finset.le_sup' (f := fun x : ℕ →₀ ℤ ↦ -x 0) hbB
    rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply] at hcoord
    simp only [g₀, Finsupp.single_eq_same, nsmul_eq_mul, mul_one] at hcoord; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne; subst hBne
    obtain ⟨b, hb, -⟩ := hB (-(0 • g₀)) (hmemU 0); exact Finset.notMem_empty b hb

/-- Consequently, `shiftedRegularComplex (coxColGrading k (fun j ↦ j + 1)) (Finsupp.single 0 1)`
tensored with `singleTermBDFSeq (regular _)` is not double `Γ`-finite. -/
theorem not_isDoubleGammaFinitePieces_shiftedRegularComplex_coxColGrading (k : Type*) [Field k] :
    ¬ IsDoubleGammaFinitePieces (coxColGrading k (fun j ↦ j + 1)) (fun i j ↦
      tensorPieces (coxColGrading k (fun j ↦ j + 1))
        ((shiftedRegularComplex (coxColGrading k (fun j ↦ j + 1)) (Finsupp.single 0 1)).X i).piece
        (singleTermBDFSeq (BDFModuleCat.regular (coxColGrading k (fun j ↦ j + 1))) j).piece) :=
  fun hD ↦ not_finitelyBoundedBelow_shiftedRegularComplex_coxColGrading k
    hD.finitelyBoundedBelow_iUnion

end CoxCounterexamples
end Papers.arxiv_2304_06932
