module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v2),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06932.GradedTor
public import Papers.arxiv_2304_06932.KSeriesK0
public import Papers.arxiv_2304_06932.ZAdicTopology
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import PaperLib.LinearAlgebra.DirectSum.Basis
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.Tactic.Abel

/-!
# The Abelian BDF Grothendieck Group, `Γ`-Finite Free Sums, and the `Z^G`-Adic Topology

This file formalizes Section 11.2 (Lemmas 24–26 and free closure of `Γ`-finite direct sums) and
Section 12.1 (the `Z^G`-adic filtration and topology on `G^BDF_{Γ, 0}(R)` together with Lemmas
28–29) of Nathaniel Gallup, *The Grothendieck Ring of Certain Non-Noetherian Group-Graded Algebras
via $K$-Series* (`arXiv:2304.06932v2`), proved under standard Lean axioms.

## Main declarations

* `G0BDF`, `k0BDFToG0BDF`, `g0BDFToBDFSeries`, and `k0BDFToG0BDF_injective`: the abelian
  Grothendieck group `G^BDF_{Γ, 0}(R)` of `CanonicalBDFModuleCat 𝒜`, the canonical comparison
  homomorphism `K0BDF 𝒜 →+ G0BDF 𝒜` (Lemma 24), the $K$-series homomorphism
  `G0BDF 𝒜 →+ BDFSeries (imageMonoid 𝒜)`, and unconditional injectivity of `k0BDFToG0BDF 𝒜`.
* `isFreeBDF_gammaFiniteNatDirectSumObj`, `isFreeBDF_gammaFiniteNatDirectSumObj_even`,
  `isFreeBDF_gammaFiniteNatDirectSumObj_odd`, and `pmodBDFProp_gammaFiniteNatDirectSumObj`:
  closure of BDF-free modules under `Γ`-finite countable direct sums (extending Lemma 25).
* `AbelianK0.of_eq_even_sub_odd_of_gammaFinite` and `BDFFreeResolution.abelianK0_eq_even_sub_odd`:
  expression `[M] = [⨁ n, C_{2n}] - [⨁ n, C_{2n + 1}]` in `G0BDF 𝒜` for any `Γ`-finite exact
  resolution of `M` (Lemma 26).
* `zSubmoduleG0`, `zG0AdicFiltration`, `zG0AdicTopology`, `continuous_g0BDFToBDFSeries`, and
  `hasSum_map_g0BDFToBDFSeries`: the `Z^G`-adic filtration and linear topology on `G0BDF 𝒜` and
  continuity of `g0BDFToBDFSeries 𝒜`.
* `hasSum_alternating_of_isGammaFiniteComplex` and
  `hasSum_homology_alternating_of_isGammaFiniteComplex`: unconditional convergence of
  `∑ i, (-1)^i [C_i]` and `∑ i, (-1)^i [H_i(C)]` to `[⨁ n, C_{2n}] - [⨁ n, C_{2n + 1}]` in
  `zG0AdicTopology 𝒜` for every `Γ`-finite complex `C` (Lemma 28).
* `doubleTensorSumObj` and `hasSum_bdfTor_alternating_of_gammaFinite`: unconditional convergence of
  `∑ i, (-1)^i [Tor_i^R(M, N)]` in `zG0AdicTopology 𝒜` to the alternating double direct sum of a
  pair of `Γ`-finite BDF free resolutions of `M` and `N` (Lemma 29).

## Source correspondence

* Section 11.2, definition of `G^BDF_{Γ, 0}(R)` and Lemma 24
  (`\label{lem: homomorphism from K to G}`): `G0BDF`, `k0BDFToG0BDF`, `k0BDFToG0BDF_of`,
  `g0BDFToBDFSeries`, `g0BDFToBDFSeries_of`, `g0BDFToBDFSeries_comp_k0BDFToG0BDF`,
  `k0BDFToG0BDF_injective`.
* Section 11.2, Lemma 25
  (`\label{lem: closure under direct sums of terms from Gamma-finite sequences}`) free-module
  closure and Lemma 26 (`\label{lem: expression of every BDF module as a sum of frees}`):
  `isFreeBDF_gammaFiniteDirectSumObj`, `isFreeBDF_gammaFiniteNatDirectSumObj`,
  `AbelianK0.of_eq_even_sub_odd_of_gammaFinite`, `BDFFreeResolution.abelianK0_eq_even_sub_odd`.
* Section 12.1, `Z^G_U` filtration and topology, Lemma 28
  (`\label{lem: convergence of sequences in G}`), and Lemma 29 (source L1675–1688):
  `zSubmoduleG0`, `zG0AdicFiltration`, `zG0AdicTopology`,
  `continuous_g0BDFToBDFSeries`, `hasSum_alternating_of_isGammaFiniteComplex`,
  `hasSum_homology_alternating_of_isGammaFiniteComplex`, `doubleTensorSumObj`,
  `hasSum_bdfTor_alternating_of_gammaFinite`.
-/

public section

namespace Papers.arxiv_2304_06932

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Pointwise TensorProduct

/-! ### The Abelian Grothendieck Group `G0BDF` and Lemma 24 (`k0BDFToG0BDF`) -/

section G0AndK0ToG0

universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

/-- The abelian BDF `Γ`-graded Grothendieck group `G^BDF_{Γ, 0}(R)`, defined as
`TauCeti.AbelianK0 (CanonicalBDFModuleCat 𝒜)`. -/
abbrev G0BDF (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] : Type (max uk uΓ uR) :=
  TauCeti.AbelianK0 (CanonicalBDFModuleCat 𝒜)

section PDCF
variable (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- Canonical additive homomorphism `K^BDF_{Γ, 0}(R) →+ G^BDF_{Γ, 0}(R)` sending the split class
`[P]` of a projective BDF module to its abelian class `[P]` in `G0BDF 𝒜`. -/
noncomputable def k0BDFToG0BDF : K0BDF 𝒜 →+ G0BDF 𝒜 :=
  TauCeti.SplitK0.lift
    { obj := fun P ↦ TauCeti.AbelianK0.of P.obj
      map_iso := fun _ _ e ↦ TauCeti.AbelianK0.of_congr ((pmodBDFIota 𝒜).mapIso e)
      map_biprod := fun P Q ↦ by
        let S : ShortComplex (CanonicalBDFModuleCat 𝒜) :=
          ShortComplex.mk ((pmodBDFIota 𝒜).map (biprod.inl : P ⟶ P ⊞ Q))
            ((pmodBDFIota 𝒜).map (biprod.snd : P ⊞ Q ⟶ Q))
            (by rw [← (pmodBDFIota 𝒜).map_comp, biprod.inl_snd, (pmodBDFIota 𝒜).map_zero])
        have hS : S.Splitting :=
          { r := (pmodBDFIota 𝒜).map (biprod.fst : P ⊞ Q ⟶ P)
            s := (pmodBDFIota 𝒜).map (biprod.inr : Q ⟶ P ⊞ Q)
            f_r := by rw [← (pmodBDFIota 𝒜).map_comp, biprod.inl_fst, (pmodBDFIota 𝒜).map_id]
            s_g := by rw [← (pmodBDFIota 𝒜).map_comp, biprod.inr_snd, (pmodBDFIota 𝒜).map_id]
            id := by
              rw [← (pmodBDFIota 𝒜).map_comp, ← (pmodBDFIota 𝒜).map_comp,
                ← (pmodBDFIota 𝒜).map_add, biprod.total, (pmodBDFIota 𝒜).map_id] }
        exact TauCeti.AbelianK0.of_shortExact hS.shortExact }

@[simp] theorem k0BDFToG0BDF_of (P : PModBDFCat 𝒜) :
    k0BDFToG0BDF 𝒜 (TauCeti.SplitK0.of P) = TauCeti.AbelianK0.of P.obj :=
  TauCeti.SplitK0.lift_of _ P

/-- Canonical $K$-series homomorphism `G0BDF 𝒜 →+ BDFSeries (imageMonoid 𝒜)` induced by additivity
of $K$-series on short exact sequences in `CanonicalBDFModuleCat 𝒜`. -/
noncomputable def g0BDFToBDFSeries : G0BDF 𝒜 →+ BDFSeries (imageMonoid 𝒜) :=
  TauCeti.AbelianK0.lift
    { obj := fun M ↦ M.kSeries
      map_shortExact := fun _ hS ↦ BDFModuleCat.kSeries_shortExact hS }

@[simp] theorem g0BDFToBDFSeries_of (M : CanonicalBDFModuleCat 𝒜) :
    g0BDFToBDFSeries 𝒜 (TauCeti.AbelianK0.of M) = M.kSeries :=
  TauCeti.AbelianK0.lift_of _ M

/-- Composing `k0BDFToG0BDF 𝒜` with `g0BDFToBDFSeries 𝒜` recovers the additive isomorphism
`k0BDFAddEquivBDFSeries 𝒜 : K0BDF 𝒜 ≃+ BDFSeries (imageMonoid 𝒜)`. -/
theorem g0BDFToBDFSeries_comp_k0BDFToG0BDF :
    (g0BDFToBDFSeries 𝒜).comp (k0BDFToG0BDF 𝒜) = (k0BDFAddEquivBDFSeries 𝒜).toAddMonoidHom := by
  refine TauCeti.SplitK0.hom_ext fun P ↦ ?_
  simp

/-- The canonical comparison homomorphism `k0BDFToG0BDF 𝒜 : K0BDF 𝒜 →+ G0BDF 𝒜` is injective. -/
theorem k0BDFToG0BDF_injective : Function.Injective (k0BDFToG0BDF 𝒜) := by
  have hinj : Function.Injective ((g0BDFToBDFSeries 𝒜).comp (k0BDFToG0BDF 𝒜)) := by
    rw [g0BDFToBDFSeries_comp_k0BDFToG0BDF]
    exact (k0BDFAddEquivBDFSeries 𝒜).injective
  exact Function.Injective.of_comp hinj

/-- The class `[R]` of the regular BDF module is nonzero in `G0BDF 𝒜`. -/
theorem G0BDF.of_regular_ne_zero :
    (TauCeti.AbelianK0.of (BDFModuleCat.regularObj 𝒜) : G0BDF 𝒜) ≠ 0 := by
  intro h0
  have h1 := congrArg (g0BDFToBDFSeries 𝒜) h0
  rw [g0BDFToBDFSeries_of, map_zero, BDFModuleCat.kSeries_regularObj] at h1
  have h01 := congrArg (· 0) h1
  rw [BDFSeries.one_apply_zero, BDFSeries.zero_apply] at h01
  exact one_ne_zero h01

instance instNontrivialG0BDF : Nontrivial (G0BDF 𝒜) :=
  ⟨⟨TauCeti.AbelianK0.of (BDFModuleCat.regularObj 𝒜), 0, G0BDF.of_regular_ne_zero 𝒜⟩⟩

end PDCF
end G0AndK0ToG0

/-! ### Free Closure of `Γ`-Finite Direct Sums (Extending Lemma 25) -/

section GammaFiniteFreeClosure

universe v uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

/-- Over a PDCF `Γ`-graded `k`-algebra, any sub-sum `⨁ i : U, F i.1` of a `Γ`-finite sequence
of BDF-free modules is BDF-free. -/
theorem isFreeBDF_gammaFiniteDirectSumObj {F : ℕ → BDFModuleCat.{v} 𝒜} (hF : IsGammaFiniteSeq F)
    (hfree : ∀ n : ℕ, IsFreeBDF (F n)) (U : Set ℕ) :
    IsFreeBDF (gammaFiniteDirectSumObj hF U) := by
  classical
  have := IsPDCFAlgebra.nontrivial 𝒜
  choose I b deg hdeg hb using fun n : ℕ ↦ isFreeBDF_iff.mp (hfree n)
  let J : Type v := Σ i : U, I i.1
  let bTot : Module.Basis J R (gammaFiniteDirectSumObj hF U) := DirectSum.basis (fun i : U ↦ b i.1)
  let degTot : J → Γ := fun p ↦ deg p.1.1 p.2
  have hbTot : ∀ p : J, bTot p ∈ (gammaFiniteDirectSumObj hF U).piece (degTot p) := fun p ↦ by
    rw [gammaFiniteDirectSumObj_piece]
    change DirectSum.basis (fun i : U ↦ b i.1) p ∈
      directSumPieces (fun i : U ↦ (F i.1).piece) (deg p.1.1 p.2)
    rw [DirectSum.basis_apply]
    exact lof_mem_directSumPieces (fun i : U ↦ (F i.1).piece) p.1 (hb p.1.1 p.2)
  have hrange : Set.range degTot ⊆ ⋃ n : ℕ, gradedSupport (F n).piece := by
    rintro _ ⟨⟨⟨n, _⟩, j⟩, rfl⟩
    exact Set.mem_iUnion.mpr
      ⟨n, mem_gradedSupport_of_mem_ne_zero (hb n j) ((b n).ne_zero j)⟩
  have hdegTot : IsBDFFamily (imageMonoid 𝒜) degTot :=
    { downwardFinite := hF.downwardFinite_iUnion.mono hrange
      finitelyBoundedBelow := hF.finitelyBoundedBelow_iUnion.mono hrange
      finite_fiber := fun u ↦ by
        refine ((hF.finite_not_bot u).preimage Subtype.val_injective.injOn |>.biUnion
          fun i _ ↦ ((hdeg i.1).finite_fiber u).image (Sigma.mk i)).subset ?_
        rintro ⟨⟨n, hn⟩, j⟩ (hdeg_eq : deg n j = u)
        have hne : (F n).piece u ≠ ⊥ := mem_gradedSupport_iff.mp
          (hdeg_eq ▸ mem_gradedSupport_of_mem_ne_zero (hb n j) ((b n).ne_zero j))
        exact Set.mem_biUnion hne ⟨j, hdeg_eq, rfl⟩ }
  exact isFreeBDF_iff.mpr ⟨J, bTot, degTot, hdegTot, hbTot⟩

/-- Over a PDCF `Γ`-graded `k`-algebra, the countable direct sum `⨁ n : ℕ, F n` of a `Γ`-finite
sequence of BDF-free modules is BDF-free. -/
theorem isFreeBDF_gammaFiniteNatDirectSumObj {F : ℕ → BDFModuleCat.{v} 𝒜}
    (hF : IsGammaFiniteSeq F) (hfree : ∀ n : ℕ, IsFreeBDF (F n)) :
    IsFreeBDF (gammaFiniteNatDirectSumObj hF) := by
  classical
  have := IsPDCFAlgebra.nontrivial 𝒜
  choose I b deg hdeg hb using fun n : ℕ ↦ isFreeBDF_iff.mp (hfree n)
  let J : Type v := Σ n : ℕ, I n
  let bTot : Module.Basis J R (gammaFiniteNatDirectSumObj hF) := DirectSum.basis b
  let degTot : J → Γ := fun p ↦ deg p.1 p.2
  have hbTot : ∀ p : J, bTot p ∈ (gammaFiniteNatDirectSumObj hF).piece (degTot p) := fun p ↦ by
    rw [gammaFiniteNatDirectSumObj_piece]
    change DirectSum.basis b p ∈ directSumPieces (fun n : ℕ ↦ (F n).piece) (deg p.1 p.2)
    rw [DirectSum.basis_apply]
    exact lof_mem_directSumPieces (fun n : ℕ ↦ (F n).piece) p.1 (hb p.1 p.2)
  have hrange : Set.range degTot ⊆ ⋃ n : ℕ, gradedSupport (F n).piece := by
    rintro _ ⟨⟨n, j⟩, rfl⟩
    exact Set.mem_iUnion.mpr
      ⟨n, mem_gradedSupport_of_mem_ne_zero (hb n j) ((b n).ne_zero j)⟩
  have hdegTot : IsBDFFamily (imageMonoid 𝒜) degTot :=
    { downwardFinite := hF.downwardFinite_iUnion.mono hrange
      finitelyBoundedBelow := hF.finitelyBoundedBelow_iUnion.mono hrange
      finite_fiber := fun u ↦ by
        refine ((hF.finite_not_bot u).biUnion
          fun n _ ↦ ((hdeg n).finite_fiber u).image (Sigma.mk n)).subset ?_
        rintro ⟨n, j⟩ (hdeg_eq : deg n j = u)
        have hne : (F n).piece u ≠ ⊥ := mem_gradedSupport_iff.mp
          (hdeg_eq ▸ mem_gradedSupport_of_mem_ne_zero (hb n j) ((b n).ne_zero j))
        exact Set.mem_biUnion hne ⟨j, hdeg_eq, rfl⟩ }
  exact isFreeBDF_iff.mpr ⟨J, bTot, degTot, hdegTot, hbTot⟩

/-- Even direct sum `⨁ n : ℕ, F (2 * n)` of a `Γ`-finite sequence of BDF-free modules is
BDF-free. -/
theorem isFreeBDF_gammaFiniteNatDirectSumObj_even {F : ℕ → BDFModuleCat.{v} 𝒜}
    (hF : IsGammaFiniteSeq F) (hfree : ∀ n : ℕ, IsFreeBDF (F n)) :
    IsFreeBDF (gammaFiniteNatDirectSumObj hF.even) :=
  isFreeBDF_gammaFiniteNatDirectSumObj hF.even fun n ↦ hfree (2 * n)

/-- Odd direct sum `⨁ n : ℕ, F (2 * n + 1)` of a `Γ`-finite sequence of BDF-free modules is
BDF-free. -/
theorem isFreeBDF_gammaFiniteNatDirectSumObj_odd {F : ℕ → BDFModuleCat.{v} 𝒜}
    (hF : IsGammaFiniteSeq F) (hfree : ∀ n : ℕ, IsFreeBDF (F n)) :
    IsFreeBDF (gammaFiniteNatDirectSumObj hF.odd) :=
  isFreeBDF_gammaFiniteNatDirectSumObj hF.odd fun n ↦ hfree (2 * n + 1)

/-- The countable direct sum `gammaFiniteNatDirectSumObj hF` of a `Γ`-finite sequence of BDF-free
modules in `CanonicalBDFModuleCat 𝒜` belongs to `PModBDFCat 𝒜` (`pmodBDFProp 𝒜`). -/
theorem pmodBDFProp_gammaFiniteNatDirectSumObj {F : ℕ → CanonicalBDFModuleCat 𝒜}
    (hF : IsGammaFiniteSeq F) (hfree : ∀ n : ℕ, IsFreeBDF (F n)) :
    pmodBDFProp 𝒜 (gammaFiniteNatDirectSumObj hF) :=
  (pmodBDFProp_iff_isFreeBDF 𝒜 _).mpr (isFreeBDF_gammaFiniteNatDirectSumObj hF hfree)

end GammaFiniteFreeClosure

/-! ### Expressing `[M]` via `Γ`-Finite Resolutions (Section 11.2, Lemma 26) -/

section GammaFiniteResolutionK0

universe v uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

private noncomputable def directSumIn {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (n : ℕ) : M n ⟶ gammaFiniteNatDirectSumObj hM :=
  BDFModuleCat.ofHom (DirectSum.lof R ℕ (fun i ↦ M i) n)
    (isHomogeneous_directSum_lof (fun i ↦ (M i).piece) n)

@[simp] private theorem hom_directSumIn {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    (n : ℕ) : (directSumIn hM n).hom = DirectSum.lof R ℕ (fun i ↦ M i) n := rfl

private noncomputable def directSumDesc {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    {N : BDFModuleCat.{v} 𝒜} (f : ∀ n : ℕ, M n ⟶ N) :
    gammaFiniteNatDirectSumObj hM ⟶ N :=
  BDFModuleCat.ofHom (DirectSum.toModule R ℕ N fun n ↦ (f n).hom)
    (isHomogeneous_directSum_toModule fun n ↦ (f n).isHomogeneous)

@[simp] private theorem hom_directSumDesc {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    {N : BDFModuleCat.{v} 𝒜} (f : ∀ n : ℕ, M n ⟶ N) :
    (directSumDesc hM f).hom = DirectSum.toModule R ℕ N (fun n ↦ (f n).hom) := rfl

@[reassoc (attr := simp)]
private theorem directSumIn_comp_directSumDesc {M : ℕ → BDFModuleCat.{v} 𝒜}
    (hM : IsGammaFiniteSeq M) {N : BDFModuleCat.{v} 𝒜} (f : ∀ n : ℕ, M n ⟶ N) (n : ℕ) :
    directSumIn hM n ≫ directSumDesc hM f = f n := by
  ext x
  simp

private theorem hom_directSumDesc_eq_zero {M : ℕ → BDFModuleCat.{v} 𝒜} (hM : IsGammaFiniteSeq M)
    {N P : BDFModuleCat.{v} 𝒜} {f : ∀ n : ℕ, M n ⟶ N} {g : N ⟶ P}
    (h : ∀ n : ℕ, f n ≫ g = 0) : directSumDesc hM f ≫ g = 0 := by
  refine BDFModuleCat.hom_ext <| DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun x ↦ ?_
  have hn := LinearMap.congr_fun (congrArg BDFModuleCat.Hom.hom (h n)) x
  simpa using hn

private theorem directSum_eq_sum_support_lof {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]
    [∀ n, DecidableEq (M n)] [∀ n, Module R (M n)] (x : ⨁ n : ℕ, M n) :
    x = ∑ n ∈ x.support, DirectSum.lof R ℕ M n (x n) := by
  conv_lhs => rw [← DirectSum.sum_support_of x]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [DirectSum.lof_eq_of]

private theorem directSum_toModule_apply_eval {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]
    [∀ n, DecidableEq (M n)] [∀ n, Module R (M n)] {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ n : ℕ, M n →ₗ[R] P) (y : ⨁ n : ℕ, M n) :
    DirectSum.toModule R ℕ P g y = ∑ n ∈ y.support, g n (y n) := by
  conv_lhs => rw [directSum_eq_sum_support_lof (R := R) y, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ DirectSum.toModule_lof R n (y n)

/-- Alternating direct-sum decomposition in `G0BDF 𝒜`: for any `Γ`-finite exact resolution
`⋯ → C_2 → C_1 → C_0 → M → 0` in `CanonicalBDFModuleCat 𝒜`,
`[M] = [⨁ n, C_{2n}] - [⨁ n, C_{2n + 1}]`. -/
theorem AbelianK0.of_eq_even_sub_odd_of_gammaFinite {M : CanonicalBDFModuleCat 𝒜}
    (C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) (hC : IsGammaFiniteComplex C)
    (aug : C.X 0 ⟶ M) (hsurj : Function.Surjective aug.hom)
    (hex0 : Function.Exact (C.d 1 0).hom aug.hom)
    (hex : ∀ n : ℕ, Function.Exact (C.d (n + 2) (n + 1)).hom (C.d (n + 1) n).hom) :
    (TauCeti.AbelianK0.of M : G0BDF 𝒜) =
      TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.even) -
        TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.odd) := by
  classical
  let E := gammaFiniteNatDirectSumObj hC.even
  let O := gammaFiniteNatDirectSumObj hC.odd
  let φComp : ∀ n : ℕ, C.X (2 * n) ⟶ M ⊞ O
    | 0 => aug ≫ (biprod.inl : M ⟶ M ⊞ O)
    | m + 1 =>
      C.d (2 * (m + 1)) (2 * m + 1) ≫ directSumIn hC.odd m ≫ (biprod.inr : O ⟶ M ⊞ O)
  let φ : E ⟶ M ⊞ O := directSumDesc hC.even φComp
  let ψComp : ∀ m : ℕ, C.X (2 * m + 1) ⟶ E :=
    fun m ↦ C.d (2 * m + 1) (2 * m) ≫ directSumIn hC.even m
  let ψ : M ⊞ O ⟶ E := (biprod.snd : M ⊞ O ⟶ O) ≫ directSumDesc hC.odd ψComp
  have hφψ : φ ≫ ψ = 0 := by
    refine hom_directSumDesc_eq_zero hC.even fun n ↦ ?_
    rcases n with _ | m
    · dsimp [φComp, ψ]
      rw [Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero]
    · dsimp [φComp, ψ]
      rw [Category.assoc, Category.assoc, biprod.inr_snd_assoc, directSumIn_comp_directSumDesc]
      dsimp [ψComp]
      rw [← Category.assoc, C.d_comp_d, zero_comp]
  have hψφ : ψ ≫ φ = 0 := by
    dsimp [ψ]
    rw [Category.assoc]
    have hcomp : directSumDesc hC.odd ψComp ≫ φ = 0 := by
      refine hom_directSumDesc_eq_zero hC.odd fun m ↦ ?_
      dsimp [ψComp, φ]
      rcases m with _ | k
      · rw [Category.assoc, directSumIn_comp_directSumDesc]
        dsimp [φComp]
        rw [← Category.assoc]
        have h0 : C.d 1 0 ≫ aug = 0 :=
          BDFModuleCat.hom_ext <| LinearMap.ext fun x ↦ hex0.apply_apply_eq_zero x
        rw [h0, zero_comp]
      · rw [Category.assoc, directSumIn_comp_directSumDesc]
        dsimp [φComp]
        rw [← Category.assoc, C.d_comp_d, zero_comp]
    rw [hcomp, comp_zero]
  have hex_φψ : Function.Exact φ.hom ψ.hom := by
    intro y
    refine ⟨fun hy0 ↦ ?_, fun ⟨e, he⟩ ↦ by
      rw [← he, ← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, hφψ, BDFModuleCat.hom_zero,
        LinearMap.zero_apply]⟩
    let m : M := (biprod.fst : M ⊞ O ⟶ M).hom y
    let o : O := (biprod.snd : M ⊞ O ⟶ O).hom y
    have hy_decomp : (biprod.inl : M ⟶ M ⊞ O).hom m + (biprod.inr : O ⟶ M ⊞ O).hom o = y := by
      change (((biprod.fst : M ⊞ O ⟶ M) ≫ biprod.inl +
        (biprod.snd : M ⊞ O ⟶ O) ≫ biprod.inr)).hom y = y
      rw [biprod.total, BDFModuleCat.hom_id, LinearMap.id_apply]
    have hψo : (directSumDesc hC.odd ψComp).hom o = 0 := by
      simpa [ψ, o] using hy0
    have ho_ker : ∀ k : ℕ, (C.d (2 * k + 1) (2 * k)).hom (o k) = 0 := fun k ↦ by
      have hsum : (directSumDesc hC.odd ψComp).hom o =
          ∑ n ∈ o.support, DirectSum.lof R ℕ (fun i ↦ C.X (2 * i)) n
            ((C.d (2 * n + 1) (2 * n)).hom (o n)) := by
        rw [hom_directSumDesc, directSum_toModule_apply_eval]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [ψComp]
      have hk := congrArg (DirectSum.component R ℕ (fun i ↦ C.X (2 * i)) k) (hsum.symm.trans hψo)
      rw [map_sum, map_zero] at hk
      have hterm : ∀ n ∈ o.support,
          DirectSum.component R ℕ (fun i ↦ C.X (2 * i)) k
            (DirectSum.lof R ℕ (fun i ↦ C.X (2 * i)) n
              ((C.d (2 * n + 1) (2 * n)).hom (o n))) =
            if n = k then (C.d (2 * k + 1) (2 * k)).hom (o k) else 0 := fun n _ ↦ by
        change (DirectSum.lof R ℕ (fun i ↦ C.X (2 * i)) n
          ((C.d (2 * n + 1) (2 * n)).hom (o n))) k = _
        rw [DirectSum.lof_eq_of]
        split_ifs with hnk
        · subst hnk; simp [DirectSum.of_eq_same]
        · exact DirectSum.of_eq_of_ne n k _ (Ne.symm hnk)
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hk
      by_cases hks : k ∈ o.support
      · simpa [hks] using hk
      · rw [DFinsupp.notMem_support_iff.mp hks, map_zero]
    obtain ⟨e₀, he₀⟩ := hsurj m
    have he_succ_ex : ∀ k : ℕ, ∃ e' : C.X (2 * (k + 1)),
        (C.d (2 * (k + 1)) (2 * k + 1)).hom e' = o k := fun k ↦
      (hex (2 * k) (o k)).mp (ho_ker k)
    choose eSucc heSucc using he_succ_ex
    let e : E := DirectSum.lof R ℕ (fun i ↦ C.X (2 * i)) 0 e₀ +
      ∑ k ∈ o.support, DirectSum.lof R ℕ (fun i ↦ C.X (2 * i)) (k + 1) (eSucc k)
    refine ⟨e, ?_⟩
    rw [← hy_decomp]
    simp only [e, map_add, map_sum]
    rw [hom_directSumDesc]
    have h0 : (DirectSum.toModule R ℕ ↥(M ⊞ O) fun n ↦ (φComp n).hom)
        (DirectSum.lof R ℕ (fun i ↦ C.X (2 * i)) 0 e₀) = (biprod.inl : M ⟶ M ⊞ O).hom m := by
      rw [DirectSum.toModule_lof]
      simp [φComp, he₀]
    have hsum : (∑ k ∈ o.support, (DirectSum.toModule R ℕ ↥(M ⊞ O) fun n ↦ (φComp n).hom)
        (DirectSum.lof R ℕ (fun i ↦ C.X (2 * i)) (k + 1) (eSucc k))) =
        (biprod.inr : O ⟶ M ⊞ O).hom o := by
      conv_rhs => rw [directSum_eq_sum_support_lof (R := R) o, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [DirectSum.toModule_lof]
      simp [φComp, heSucc k]
    rw [h0, hsum]
  have hex_ψφ : Function.Exact ψ.hom φ.hom := by
    intro e
    refine ⟨fun he0 ↦ ?_, fun ⟨y, hy⟩ ↦ by
      rw [← hy, ← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, hψφ, BDFModuleCat.hom_zero,
        LinearMap.zero_apply]⟩
    have hf : ∀ n : ℕ, (φComp n).hom (e n) =
        if n = 0 then (biprod.inl : M ⟶ M ⊞ O).hom (aug.hom (e 0))
        else (biprod.inr : O ⟶ M ⊞ O).hom (DirectSum.lof R ℕ (fun i ↦ C.X (2 * i + 1)) (n - 1)
          ((C.d (2 * n) (2 * (n - 1) + 1)).hom (e n))) := fun n ↦ by
      rcases n with _ | k <;> simp [φComp]
    let tail : O := ∑ n ∈ e.support.erase 0,
      DirectSum.lof R ℕ (fun i ↦ C.X (2 * i + 1)) (n - 1)
        ((C.d (2 * n) (2 * (n - 1) + 1)).hom (e n))
    have hφe : φ.hom e = (biprod.inl : M ⟶ M ⊞ O).hom (aug.hom (e 0)) +
        (biprod.inr : O ⟶ M ⊞ O).hom tail := by
      rw [hom_directSumDesc, directSum_toModule_apply_eval]
      by_cases h0 : 0 ∈ e.support
      · rw [← Finset.add_sum_erase _ _ h0, hf 0, ite_eq_left rfl, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hf n, ite_eq_right (Finset.ne_of_mem_erase hn)]
      · have he0_val : e 0 = 0 := DFinsupp.notMem_support_iff.mp h0
        rw [← Finset.erase_eq_of_notMem h0, he0_val, map_zero, map_zero, zero_add, map_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := fun h ↦ h0 (h ▸ (Finset.mem_erase.mp hn).2)
        rw [hf n, ite_eq_right hn0]
    have hfst_inl : (biprod.fst : M ⊞ O ⟶ M).hom ((biprod.inl : M ⟶ M ⊞ O).hom (aug.hom (e 0))) =
        aug.hom (e 0) := by
      rw [← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, biprod.inl_fst, BDFModuleCat.hom_id,
        LinearMap.id_apply]
    have hfst_inr : (biprod.fst : M ⊞ O ⟶ M).hom ((biprod.inr : O ⟶ M ⊞ O).hom tail) = 0 := by
      rw [← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, biprod.inr_fst, BDFModuleCat.hom_zero,
        LinearMap.zero_apply]
    have hsnd_inl : (biprod.snd : M ⊞ O ⟶ O).hom ((biprod.inl : M ⟶ M ⊞ O).hom (aug.hom (e 0))) =
        0 := by
      rw [← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, biprod.inl_snd, BDFModuleCat.hom_zero,
        LinearMap.zero_apply]
    have hsnd_inr : (biprod.snd : M ⊞ O ⟶ O).hom ((biprod.inr : O ⟶ M ⊞ O).hom tail) = tail := by
      rw [← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, biprod.inr_snd, BDFModuleCat.hom_id,
        LinearMap.id_apply]
    have hfst : aug.hom (e 0) = 0 := by
      have h1 := congrArg (biprod.fst : M ⊞ O ⟶ M).hom he0
      rw [hφe, map_add, map_zero, hfst_inl, hfst_inr, add_zero] at h1
      exact h1
    have hsnd : tail = 0 := by
      have h1 := congrArg (biprod.snd : M ⊞ O ⟶ O).hom he0
      rw [hφe, map_add, map_zero, hsnd_inl, hsnd_inr, zero_add] at h1
      exact h1
    have he_ker : ∀ k : ℕ, (C.d (2 * (k + 1)) (2 * k + 1)).hom (e (k + 1)) = 0 := fun k ↦ by
      have hk := congrArg (DirectSum.component R ℕ (fun i ↦ C.X (2 * i + 1)) k) hsnd
      dsimp only [tail] at hk
      rw [map_sum, map_zero] at hk
      have hterm : ∀ n ∈ e.support.erase 0,
          DirectSum.component R ℕ (fun i ↦ C.X (2 * i + 1)) k
            (DirectSum.lof R ℕ (fun i ↦ C.X (2 * i + 1)) (n - 1)
              ((C.d (2 * n) (2 * (n - 1) + 1)).hom (e n))) =
            if n = k + 1 then (C.d (2 * (k + 1)) (2 * k + 1)).hom (e (k + 1)) else 0 := by
        intro n hn
        have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hn
        change (DirectSum.lof R ℕ (fun i ↦ C.X (2 * i + 1)) (n - 1)
          ((C.d (2 * n) (2 * (n - 1) + 1)).hom (e n))) k = _
        rw [DirectSum.lof_eq_of]
        by_cases hnk : n = k + 1
        · subst hnk; simp [DirectSum.of_eq_same]
        · have hsub_ne : n - 1 ≠ k := by omega
          rw [ite_eq_right hnk, DirectSum.of_eq_of_ne (n - 1) k _ hsub_ne.symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hk
      by_cases hmem : k + 1 ∈ e.support.erase 0
      · simpa [hmem] using hk
      · have hnot : k + 1 ∉ e.support :=
          fun hs ↦ hmem (Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, hs⟩)
        rw [DFinsupp.notMem_support_iff.mp hnot, map_zero]
    obtain ⟨o₀, ho₀⟩ := (hex0 (e 0)).mp hfst
    have ho_succ_ex : ∀ k : ℕ, ∃ o' : C.X (2 * (k + 1) + 1),
        (C.d (2 * (k + 1) + 1) (2 * (k + 1))).hom o' = e (k + 1) := fun k ↦
      (hex (2 * k + 1) (e (k + 1))).mp (he_ker k)
    choose oSucc hoSucc using ho_succ_ex
    let oChoice : ∀ n : ℕ, C.X (2 * n + 1)
      | 0 => o₀
      | k + 1 => oSucc k
    let o : O := ∑ n ∈ e.support, DirectSum.lof R ℕ (fun i ↦ C.X (2 * i + 1)) n (oChoice n)
    refine ⟨(biprod.inr : O ⟶ M ⊞ O).hom o, ?_⟩
    have hψy : ψ.hom ((biprod.inr : O ⟶ M ⊞ O).hom o) = (directSumDesc hC.odd ψComp).hom o := by
      rw [← LinearMap.comp_apply, ← BDFModuleCat.hom_comp]
      dsimp only [ψ]
      rw [← Category.assoc, biprod.inr_snd, Category.id_comp]
    rw [hψy, hom_directSumDesc, map_sum]
    conv_rhs => rw [directSum_eq_sum_support_lof (R := R) e]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [DirectSum.toModule_lof]
    rcases n with _ | k
    · simp [ψComp, oChoice, ho₀]
    · simp [ψComp, oChoice, hoSucc k]
  let ψ' : M ⊞ O ⟶ kernel φ := kernel.lift φ ψ hψφ
  have hφψ' : φ ≫ ψ' = 0 := by
    rw [← cancel_mono (kernel.ι φ), Category.assoc, kernel.lift_ι, hφψ, zero_comp]
  let c : cokernel φ ⟶ kernel φ := cokernel.desc φ ψ' hφψ'
  have hc_inj : Function.Injective c.hom := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hsurj_pi : Function.Surjective (cokernel.π φ).hom :=
      (BDFModuleCat.epi_iff_surjective (cokernel.π φ)).mp inferInstance
    obtain ⟨y, rfl⟩ := hsurj_pi z
    have hψy0 : ψ.hom y = 0 := by
      have h1 : (kernel.ι φ).hom (c.hom ((cokernel.π φ).hom y)) = 0 := by
        rw [LinearMap.mem_ker.mp hz, map_zero]
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← BDFModuleCat.hom_comp,
        ← BDFModuleCat.hom_comp, cokernel.π_desc_assoc, kernel.lift_ι] at h1
    obtain ⟨e, rfl⟩ := (hex_φψ y).mp hψy0
    rw [← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, cokernel.condition, BDFModuleCat.hom_zero,
      LinearMap.zero_apply]
  have hc_surj : Function.Surjective c.hom := by
    intro w
    let e : E := (kernel.ι φ).hom w
    have hφe : φ.hom e = 0 := by
      dsimp [e]
      rw [← LinearMap.comp_apply, ← BDFModuleCat.hom_comp, kernel.condition, BDFModuleCat.hom_zero,
        LinearMap.zero_apply]
    obtain ⟨y, hy⟩ := (hex_ψφ e).mp hφe
    refine ⟨(cokernel.π φ).hom y, ?_⟩
    have hinj_ι : Function.Injective (kernel.ι φ).hom :=
      (BDFModuleCat.mono_iff_injective (kernel.ι φ)).mp inferInstance
    apply hinj_ι
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← BDFModuleCat.hom_comp,
      ← BDFModuleCat.hom_comp, cokernel.π_desc_assoc, kernel.lift_ι]
    exact hy
  have : IsIso c := (BDFModuleCat.isIso_iff_bijective c).mpr ⟨hc_inj, hc_surj⟩
  have hker_cok := TauCeti.AbelianK0.of_sub_of_eq_of_kernel_sub_of_cokernel φ
  rw [TauCeti.AbelianK0.of_congr (asIso c).symm, sub_self, TauCeti.AbelianK0.of_biprod] at hker_cok
  have hM : TauCeti.AbelianK0.of E - (TauCeti.AbelianK0.of M + TauCeti.AbelianK0.of O) = 0 :=
    hker_cok
  have hM' : TauCeti.AbelianK0.of M = TauCeti.AbelianK0.of E - TauCeti.AbelianK0.of O := by
    rw [← sub_eq_zero]
    calc (TauCeti.AbelianK0.of M : G0BDF 𝒜) - (TauCeti.AbelianK0.of E - TauCeti.AbelianK0.of O)
        = -(TauCeti.AbelianK0.of E - (TauCeti.AbelianK0.of M + TauCeti.AbelianK0.of O)) := by abel
      _ = 0 := by rw [hM, neg_zero]
  exact hM'

/-- Specialization of `AbelianK0.of_eq_even_sub_odd_of_gammaFinite` to a `BDFFreeResolution`. -/
theorem BDFFreeResolution.abelianK0_eq_even_sub_odd {M : CanonicalBDFModuleCat 𝒜}
    (res : BDFFreeResolution M) (hres : IsGammaFiniteComplex res.complex) :
    (TauCeti.AbelianK0.of M : G0BDF 𝒜) =
      TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hres.even) -
        TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hres.odd) :=
  AbelianK0.of_eq_even_sub_odd_of_gammaFinite res.complex hres res.aug res.surjective_aug
    res.exact_zero res.exact_succ

end GammaFiniteResolutionK0

/-! ### The `Z^G`-Adic Filtration and Topology on `G0BDF` (Section 12.1) -/

section ZG0AdicTopology

universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R]

/-- The filtration subgroup `Z^G_U` of `G0BDF 𝒜` generated by classes `[M]` of BDF modules whose
graded support is disjoint from `(-∞, U] = coneIicSet (imageMonoid 𝒜) U.val`. -/
noncomputable def zSubmoduleG0 (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (U : FinsetConeDir (imageMonoid 𝒜)) : Submodule ℤ (G0BDF 𝒜) :=
  (AddSubgroup.closure
    {x : G0BDF 𝒜 | ∃ M : CanonicalBDFModuleCat 𝒜,
      (∀ g : Γ, (∃ u ∈ U.val, coneLE (imageMonoid 𝒜) g u) → M.piece g = ⊥) ∧
        x = TauCeti.AbelianK0.of M}).toIntSubmodule

theorem zSubmoduleG0_def (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (U : FinsetConeDir (imageMonoid 𝒜)) :
    zSubmoduleG0 𝒜 U =
      (AddSubgroup.closure
        {x : G0BDF 𝒜 | ∃ M : CanonicalBDFModuleCat 𝒜,
          (∀ g : Γ, (∃ u ∈ U.val, coneLE (imageMonoid 𝒜) g u) → M.piece g = ⊥) ∧
            x = TauCeti.AbelianK0.of M}).toIntSubmodule := by
  rfl

theorem mem_zSubmoduleG0_iff (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (U : FinsetConeDir (imageMonoid 𝒜)) (x : G0BDF 𝒜) :
    x ∈ zSubmoduleG0 𝒜 U ↔
      x ∈ AddSubgroup.closure
        {y : G0BDF 𝒜 | ∃ M : CanonicalBDFModuleCat 𝒜,
          (∀ g : Γ, (∃ u ∈ U.val, coneLE (imageMonoid 𝒜) g u) → M.piece g = ⊥) ∧
            y = TauCeti.AbelianK0.of M} :=
  Iff.rfl

/-- If every piece `M.piece g` for `g ∈ (-∞, U]` vanishes, then `[M] ∈ zSubmoduleG0 𝒜 U`. -/
theorem of_mem_zSubmoduleG0 (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (U : FinsetConeDir (imageMonoid 𝒜)) {M : CanonicalBDFModuleCat 𝒜}
    (hM : ∀ g : Γ, (∃ u ∈ U.val, coneLE (imageMonoid 𝒜) g u) → M.piece g = ⊥) :
    (TauCeti.AbelianK0.of M : G0BDF 𝒜) ∈ zSubmoduleG0 𝒜 U :=
  AddSubgroup.subset_closure ⟨M, hM, rfl⟩

/-- Any subobject `N ⟶ M` (`Mono f`) of a module vanishing on `(-∞, U]` also has
`[N] ∈ zSubmoduleG0 𝒜 U`. -/
theorem of_mem_zSubmoduleG0_of_mono (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (U : FinsetConeDir (imageMonoid 𝒜)) {N M : CanonicalBDFModuleCat 𝒜} (f : N ⟶ M) [Mono f]
    (hM : ∀ g : Γ, (∃ u ∈ U.val, coneLE (imageMonoid 𝒜) g u) → M.piece g = ⊥) :
    (TauCeti.AbelianK0.of N : G0BDF 𝒜) ∈ zSubmoduleG0 𝒜 U := by
  refine of_mem_zSubmoduleG0 𝒜 U fun g hg ↦ ?_
  have hinj : Function.Injective f.hom := (BDFModuleCat.mono_iff_injective f).mp inferInstance
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hfx : f.hom x ∈ M.piece g := BDFModuleCat.map_mem f hx
  rw [hM g hg, Submodule.mem_bot] at hfx
  exact hinj (by simpa using hfx)

/-- The assignment `U ↦ zSubmoduleG0 𝒜 U` is order-reversing (`Antitone`) on
`FinsetConeDir (imageMonoid 𝒜)`. -/
theorem zSubmoduleG0_antitone (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    Antitone (zSubmoduleG0 𝒜) := by
  intro U U' hUU'
  change (zSubmoduleG0 𝒜 U').toAddSubgroup ≤ (zSubmoduleG0 𝒜 U).toAddSubgroup
  rw [zSubmoduleG0_def, zSubmoduleG0_def]
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨M, hM, rfl⟩
  refine AddSubgroup.subset_closure ⟨M, fun g ⟨u, huU, hgu⟩ ↦ ?_, rfl⟩
  obtain ⟨u', huU', huu'⟩ := hUU' u huU
  exact hM g ⟨u', huU', coneLE_trans (imageMonoid 𝒜) hgu huu'⟩

/-- The `Z^G`-adic directed filtration `U ↦ Z^G_U` on `G0BDF 𝒜`. -/
noncomputable def zG0AdicFiltration (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    DirectedFiltration ℤ (G0BDF 𝒜) (FinsetConeDir (imageMonoid 𝒜)) where
  nonempty := inferInstance
  directed := inferInstance
  submod := zSubmoduleG0 𝒜
  antitone := zSubmoduleG0_antitone 𝒜

theorem zG0AdicFiltration_submod (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    (zG0AdicFiltration 𝒜).submod = zSubmoduleG0 𝒜 := by rfl

@[simp] theorem zG0AdicFiltration_apply (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (U : FinsetConeDir (imageMonoid 𝒜)) : zG0AdicFiltration 𝒜 U = zSubmoduleG0 𝒜 U := by rfl

/-- The `Z^G`-adic linear topology on `G0BDF 𝒜` induced by `zG0AdicFiltration 𝒜`. -/
@[instance_reducible]
noncomputable def zG0AdicTopology (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    TopologicalSpace (G0BDF 𝒜) :=
  (zG0AdicFiltration 𝒜).adicTopology

theorem zG0AdicTopology_def (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    zG0AdicTopology 𝒜 = (zG0AdicFiltration 𝒜).adicTopology := by rfl

theorem isTopologicalAddGroup_zG0AdicTopology (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    @IsTopologicalAddGroup (G0BDF 𝒜) (zG0AdicTopology 𝒜) _ :=
  isTopologicalAddGroup_adicTopology (zG0AdicFiltration 𝒜)

theorem hasSum_zG0AdicTopology_iff (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    {A : Type*} {f : A → G0BDF 𝒜} {x : G0BDF 𝒜} :
    @HasSum (G0BDF 𝒜) A _ (zG0AdicTopology 𝒜) f x (SummationFilter.unconditional A) ↔
      ∀ U : FinsetConeDir (imageMonoid 𝒜), ∃ B : Finset A, ∀ C : Finset A, B ⊆ C →
        x - ∑ c ∈ C, f c ∈ zSubmoduleG0 𝒜 U :=
  hasSum_adicTopology_iff (zG0AdicFiltration 𝒜)

section PDCFContinuity
variable (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]

/-- Under `g0BDFToBDFSeries 𝒜 : G0BDF 𝒜 →+ BDFSeries (imageMonoid 𝒜)`, the filtration submodule
`zSubmoduleG0 𝒜 U` maps into `zSubmodule (imageMonoid 𝒜) U`. -/
theorem map_zSubmoduleG0_le_zSubmodule (U : FinsetConeDir (imageMonoid 𝒜)) {x : G0BDF 𝒜}
    (hx : x ∈ zSubmoduleG0 𝒜 U) : g0BDFToBDFSeries 𝒜 x ∈ zSubmodule (imageMonoid 𝒜) U := by
  have hle : (zSubmoduleG0 𝒜 U).toAddSubgroup ≤
      (zSubmodule (imageMonoid 𝒜) U).toAddSubgroup.comap (g0BDFToBDFSeries 𝒜) := by
    rw [zSubmoduleG0_def]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨M, hM, rfl⟩
    change g0BDFToBDFSeries 𝒜 (TauCeti.AbelianK0.of M) ∈ zSubmodule (imageMonoid 𝒜) U
    rw [g0BDFToBDFSeries_of, BDFModuleCat.kSeries_eq_hilbertSeries_mul_inv, mul_comm,
      ← coneSeries_smul_eq_mul]
    refine (zSubmodule (imageMonoid 𝒜) U).smul_mem (hilbertSeriesRegularInv 𝒜) ?_
    rw [mem_zSubmodule_iff]
    intro g hg
    rw [BDFModuleCat.hilbertSeries_apply, hM g hg, finrank_bot, Nat.cast_zero]
  exact hle hx

/-- Continuity of `g0BDFToBDFSeries 𝒜` from `(G0BDF 𝒜, zG0AdicTopology 𝒜)` to
`(BDFSeries (imageMonoid 𝒜), zAdicTopology (imageMonoid 𝒜))`. -/
theorem continuous_g0BDFToBDFSeries :
    @Continuous (G0BDF 𝒜) (BDFSeries (imageMonoid 𝒜))
      (zG0AdicTopology 𝒜) (zAdicTopology (imageMonoid 𝒜)) (g0BDFToBDFSeries 𝒜) := by
  rw [zG0AdicTopology_def, zAdicTopology_def]
  exact continuous_addMonoidHom_adicTopology (zG0AdicFiltration 𝒜)
    (zAdicFiltration (imageMonoid 𝒜)) (g0BDFToBDFSeries 𝒜)
    fun U ↦ ⟨U, fun _ hx ↦ mem_zAdicFiltration_submod_iff.mpr
      (map_zSubmoduleG0_le_zSubmodule 𝒜 U hx)⟩

/-- `g0BDFToBDFSeries 𝒜` preserves unconditional convergent series from `zG0AdicTopology 𝒜` to
`zAdicTopology (imageMonoid 𝒜)`. -/
theorem hasSum_map_g0BDFToBDFSeries {A : Type*} {f : A → G0BDF 𝒜} {x : G0BDF 𝒜}
    (hf : @HasSum (G0BDF 𝒜) A _ (zG0AdicTopology 𝒜) f x (SummationFilter.unconditional A)) :
    @HasSum (BDFSeries (imageMonoid 𝒜)) A _ (zAdicTopology (imageMonoid 𝒜))
      (fun a ↦ g0BDFToBDFSeries 𝒜 (f a)) (g0BDFToBDFSeries 𝒜 x)
      (SummationFilter.unconditional A) := by
  rw [hasSum_zG0AdicTopology_iff] at hf
  rw [hasSum_zAdicTopology_iff]
  intro U
  obtain ⟨B, hB⟩ := hf ⟨U⟩
  refine ⟨B, fun C hBC g hg ↦ ?_⟩
  have hmem := (mem_zSubmodule_iff.mp (map_zSubmoduleG0_le_zSubmodule 𝒜 ⟨U⟩ (hB C hBC))) g hg
  rw [map_sub, map_sum, BDFSeries.sub_apply, sub_eq_zero] at hmem
  exact hmem.symm

/-- Whenever `g0BDFToBDFSeries 𝒜` is injective, `zG0AdicTopology 𝒜` is Hausdorff. -/
theorem t2Space_zG0AdicTopology_of_injective
    (hinj : Function.Injective (g0BDFToBDFSeries 𝒜)) :
    @T2Space (G0BDF 𝒜) (zG0AdicTopology 𝒜) := by
  rw [zG0AdicTopology_def, t2Space_adicTopology_iff_iInf_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  rw [Submodule.mem_bot]
  apply hinj
  rw [map_zero]
  have hseries : g0BDFToBDFSeries 𝒜 x ∈
      ⨅ U : FinsetConeDir (imageMonoid 𝒜), zSubmodule (imageMonoid 𝒜) U :=
    (Submodule.mem_iInf _).mpr fun U ↦ map_zSubmoduleG0_le_zSubmodule 𝒜 U (hx U)
  rwa [iInf_zSubmodule_eq_bot, Submodule.mem_bot] at hseries

end PDCFContinuity
end ZG0AdicTopology

/-! ### Convergence of `Γ`-Finite Complexes and Their Homology (Section 12.1, Lemma 28) -/

section GammaFiniteConvergence

universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]

private theorem isZero_of_subsingleton (M : CanonicalBDFModuleCat 𝒜) [Subsingleton M] :
    Limits.IsZero M :=
  ⟨fun _ ↦ ⟨⟨0⟩, fun _ ↦ BDFModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    simp only [Subsingleton.elim x 0, map_zero]⟩,
   fun _ ↦ ⟨⟨0⟩, fun _ ↦ BDFModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩⟩

private noncomputable def prodObjIsoBiprod (M N : CanonicalBDFModuleCat 𝒜) :
    BDFModuleCat.prodObj M N ≅ M ⊞ N :=
  (Limits.IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit M N)
    (BDFModuleCat.prodBinaryFanIsLimit M N)).symm

private noncomputable def gammaFiniteNatDirectSumSplitIso
    {M : ℕ → CanonicalBDFModuleCat 𝒜} (hM : IsGammaFiniteSeq M) (K : Finset ℕ) :
    gammaFiniteNatDirectSumObj hM ≅
      BDFModuleCat.prodObj (gammaFiniteDirectSumObj hM (K : Set ℕ))
        (gammaFiniteDirectSumObj hM {n : ℕ | n ∉ K}) := by
  classical
  let A := (K : Set ℕ)
  let B := {n : ℕ | n ∉ K}
  let fwd₁ : (⨁ n : ℕ, M n) →ₗ[R] ⨁ i : A, M i.1 :=
    DirectSum.toModule R ℕ _ fun n ↦ if hn : n ∈ K then DirectSum.lof R A (fun i ↦ M i.1) ⟨n, hn⟩
      else 0
  let fwd₂ : (⨁ n : ℕ, M n) →ₗ[R] ⨁ i : B, M i.1 :=
    DirectSum.toModule R ℕ _ fun n ↦ if hn : n ∈ K then 0
      else DirectSum.lof R B (fun i ↦ M i.1) ⟨n, hn⟩
  let fwd : (⨁ n : ℕ, M n) →ₗ[R] (⨁ i : A, M i.1) × (⨁ i : B, M i.1) := fwd₁.prod fwd₂
  let bwd₁ : (⨁ i : A, M i.1) →ₗ[R] ⨁ n : ℕ, M n :=
    DirectSum.toModule R A _ fun i ↦ DirectSum.lof R ℕ (fun n ↦ M n) i.1
  let bwd₂ : (⨁ i : B, M i.1) →ₗ[R] ⨁ n : ℕ, M n :=
    DirectSum.toModule R B _ fun i ↦ DirectSum.lof R ℕ (fun n ↦ M n) i.1
  let bwd : (⨁ i : A, M i.1) × (⨁ i : B, M i.1) →ₗ[R] ⨁ n : ℕ, M n := bwd₁.coprod bwd₂
  have hleft : bwd.comp fwd = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun m ↦ ?_
    change bwd₁ (fwd₁ (DirectSum.lof R ℕ (fun i ↦ M i) n m)) +
      bwd₂ (fwd₂ (DirectSum.lof R ℕ (fun i ↦ M i) n m)) = DirectSum.lof R ℕ (fun i ↦ M i) n m
    dsimp only [fwd₁, fwd₂, bwd₁, bwd₂]
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    by_cases hn : n ∈ K
    · simp [hn]
    · simp [hn]
  have hright : fwd.comp bwd = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · change fwd₁ (bwd₁ x + bwd₂ y) = x
      rw [map_add]
      have h1 : fwd₁.comp bwd₁ = LinearMap.id :=
        DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
          dsimp only [fwd₁, bwd₁]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
            DirectSum.toModule_lof]
          simp
      have h2 : fwd₁.comp bwd₂ = 0 :=
        DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
          dsimp only [fwd₁, bwd₂]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
            DirectSum.toModule_lof]
          have hi : i.1 ∉ K := i.2
          simp [hi]
      rw [← LinearMap.comp_apply, h1, ← LinearMap.comp_apply, h2, LinearMap.id_apply,
        LinearMap.zero_apply, add_zero]
    · change fwd₂ (bwd₁ x + bwd₂ y) = y
      rw [map_add]
      have h1 : fwd₂.comp bwd₁ = 0 :=
        DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
          dsimp only [fwd₂, bwd₁]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
            DirectSum.toModule_lof]
          have hi : i.1 ∈ K := i.2
          simp [hi]
      have h2 : fwd₂.comp bwd₂ = LinearMap.id :=
        DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
          dsimp only [fwd₂, bwd₂]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
            DirectSum.toModule_lof]
          have hi : i.1 ∉ K := i.2
          simp [hi]
      rw [← LinearMap.comp_apply, h1, ← LinearMap.comp_apply, h2, LinearMap.zero_apply,
        LinearMap.id_apply, zero_add]
  refine BDFModuleCat.isoMk (LinearEquiv.ofLinearMap fwd bwd hright hleft) fun g x hx ↦ ?_
  rw [BDFModuleCat.prodObj_piece, mem_prodPieces_iff]
  have hhom₁ : TauCeti.LinearMap.IsHomogeneous fwd₁ (gammaFiniteNatDirectSumObj hM).piece
      (gammaFiniteDirectSumObj hM A).piece 0 := by
    refine isHomogeneous_directSum_toModule fun n ↦ ?_
    by_cases hn : n ∈ K
    · rw [dite_eq_left hn]
      exact isHomogeneous_directSum_lof (fun i : A ↦ (M i.1).piece) ⟨n, hn⟩
    · rw [dite_eq_right hn]
      exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
  have hhom₂ : TauCeti.LinearMap.IsHomogeneous fwd₂ (gammaFiniteNatDirectSumObj hM).piece
      (gammaFiniteDirectSumObj hM B).piece 0 := by
    refine isHomogeneous_directSum_toModule fun n ↦ ?_
    by_cases hn : n ∈ K
    · rw [dite_eq_left hn]
      exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
    · rw [dite_eq_right hn]
      exact isHomogeneous_directSum_lof (fun i : B ↦ (M i.1).piece) ⟨n, hn⟩
  exact ⟨(isHomogeneous_zero_iff.mp hhom₁) g x hx, (isHomogeneous_zero_iff.mp hhom₂) g x hx⟩

private noncomputable def castHom {M : ℕ → CanonicalBDFModuleCat 𝒜} {i j : ℕ} (h : i = j) :
    M i ⟶ M j :=
  h ▸ 𝟙 (M i)

private theorem castHom_rfl {M : ℕ → CanonicalBDFModuleCat 𝒜} (i : ℕ) :
    castHom (M := M) (rfl : i = i) = 𝟙 (M i) := rfl

private noncomputable def gammaFiniteDirectSumInsertIso
    {M : ℕ → CanonicalBDFModuleCat 𝒜} (hM : IsGammaFiniteSeq M) {a : ℕ} {s : Finset ℕ}
    (ha : a ∉ s) :
    gammaFiniteDirectSumObj hM ((insert a s : Finset ℕ) : Set ℕ) ≅
      BDFModuleCat.prodObj (M a) (gammaFiniteDirectSumObj hM (s : Set ℕ)) := by
  classical
  let A := ((insert a s : Finset ℕ) : Set ℕ)
  let B := (s : Set ℕ)
  let fwd₁ : (⨁ i : A, M i.1) →ₗ[R] M a :=
    DirectSum.toModule R A (M a) fun i ↦ if h : i.1 = a then (castHom h).hom else 0
  let fwd₂ : (⨁ i : A, M i.1) →ₗ[R] ⨁ j : B, M j.1 :=
    DirectSum.toModule R A _ fun i ↦ if h : i.1 ∈ s then DirectSum.lof R B (fun j ↦ M j.1) ⟨i.1, h⟩
      else 0
  let fwd : (⨁ i : A, M i.1) →ₗ[R] M a × (⨁ j : B, M j.1) := fwd₁.prod fwd₂
  let bwd₁ : M a →ₗ[R] ⨁ i : A, M i.1 :=
    DirectSum.lof R A (fun i ↦ M i.1) ⟨a, by simp [A]⟩
  let bwd₂ : (⨁ j : B, M j.1) →ₗ[R] ⨁ i : A, M i.1 :=
    DirectSum.toModule R B _ fun j ↦
      DirectSum.lof R A (fun i ↦ M i.1) ⟨j.1, by simp [A, B, j.2]⟩
  let bwd : M a × (⨁ j : B, M j.1) →ₗ[R] ⨁ i : A, M i.1 := bwd₁.coprod bwd₂
  have hleft : bwd.comp fwd = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ ?_
    change bwd₁ (fwd₁ (DirectSum.lof R A (fun j ↦ M j.1) i m)) +
      bwd₂ (fwd₂ (DirectSum.lof R A (fun j ↦ M j.1) i m)) =
        DirectSum.lof R A (fun j ↦ M j.1) i m
    dsimp only [fwd₁, fwd₂, bwd₁, bwd₂]
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    have hi : i.1 = a ∨ i.1 ∈ s := Finset.mem_insert.mp i.2
    rcases hi with hia | his
    · rcases i with ⟨i, hi_mem⟩
      dsimp only at hia
      subst hia
      simp [ha, castHom_rfl]
    · have hne : i.1 ≠ a := fun h ↦ ha (h ▸ his)
      simp [hne, his]
  have hright : fwd.comp bwd = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · change fwd₁ (bwd₁ x + bwd₂ y) = x
      rw [map_add]
      have h1 : fwd₁.comp bwd₁ = LinearMap.id := LinearMap.ext fun m ↦ by
        dsimp only [fwd₁, bwd₁]
        rw [LinearMap.comp_apply, DirectSum.toModule_lof, dite_eq_left rfl, castHom_rfl,
          BDFModuleCat.hom_id, LinearMap.id_apply]
      have h2 : fwd₁.comp bwd₂ = 0 :=
        DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ by
          dsimp only [fwd₁, bwd₂]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
            DirectSum.toModule_lof]
          have hne : j.1 ≠ a := fun h ↦ ha (h ▸ j.2)
          simp [hne]
      rw [← LinearMap.comp_apply, h1, ← LinearMap.comp_apply, h2, LinearMap.id_apply,
        LinearMap.zero_apply, add_zero]
    · change fwd₂ (bwd₁ x + bwd₂ y) = y
      rw [map_add]
      have h1 : fwd₂.comp bwd₁ = 0 := LinearMap.ext fun m ↦ by
        dsimp only [fwd₂, bwd₁]
        rw [LinearMap.comp_apply, DirectSum.toModule_lof]
        simp [ha]
      have h2 : fwd₂.comp bwd₂ = LinearMap.id :=
        DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ by
          dsimp only [fwd₂, bwd₂]
          rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
            DirectSum.toModule_lof]
          simp
      rw [← LinearMap.comp_apply, h1, ← LinearMap.comp_apply, h2, LinearMap.zero_apply,
        LinearMap.id_apply, zero_add]
  refine BDFModuleCat.isoMk (LinearEquiv.ofLinearMap fwd bwd hright hleft) fun g x hx ↦ ?_
  rw [BDFModuleCat.prodObj_piece, mem_prodPieces_iff]
  have hhom₁ : TauCeti.LinearMap.IsHomogeneous fwd₁
      (gammaFiniteDirectSumObj hM A).piece (M a).piece 0 := by
    refine isHomogeneous_directSum_toModule fun i ↦ ?_
    by_cases hia : i.1 = a
    · rw [dite_eq_left hia]
      exact (castHom hia).isHomogeneous
    · rw [dite_eq_right hia]
      exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
  have hhom₂ : TauCeti.LinearMap.IsHomogeneous fwd₂
      (gammaFiniteDirectSumObj hM A).piece (gammaFiniteDirectSumObj hM B).piece 0 := by
    refine isHomogeneous_directSum_toModule fun i ↦ ?_
    by_cases his : i.1 ∈ s
    · rw [dite_eq_left his]
      exact isHomogeneous_directSum_lof (fun j : B ↦ (M j.1).piece) ⟨i.1, his⟩
    · rw [dite_eq_right his]
      exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
  exact ⟨(isHomogeneous_zero_iff.mp hhom₁) g x hx, (isHomogeneous_zero_iff.mp hhom₂) g x hx⟩

private theorem abelianK0_gammaFiniteDirectSum_finset
    {M : ℕ → CanonicalBDFModuleCat 𝒜} (hM : IsGammaFiniteSeq M) (K : Finset ℕ) :
    (TauCeti.AbelianK0.of (gammaFiniteDirectSumObj hM (K : Set ℕ)) : G0BDF 𝒜) =
      ∑ n ∈ K, TauCeti.AbelianK0.of (M n) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : IsEmpty ((∅ : Finset ℕ) : Set ℕ) := by simp
    have : Subsingleton (gammaFiniteDirectSumObj hM ((∅ : Finset ℕ) : Set ℕ)) :=
      ⟨fun x y ↦ DFinsupp.ext fun i ↦ isEmptyElim i⟩
    exact TauCeti.AbelianK0.of_eq_zero_of_isZero (isZero_of_subsingleton _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      TauCeti.AbelianK0.of_congr (gammaFiniteDirectSumInsertIso hM ha),
      TauCeti.AbelianK0.of_congr (prodObjIsoBiprod (M a) _), TauCeti.AbelianK0.of_biprod, ih]

private theorem abelianK0_gammaFiniteNatDirectSumObj_sub_finset
    {M : ℕ → CanonicalBDFModuleCat 𝒜} (hM : IsGammaFiniteSeq M) (K : Finset ℕ) :
    (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hM) : G0BDF 𝒜) -
        ∑ n ∈ K, TauCeti.AbelianK0.of (M n) =
      TauCeti.AbelianK0.of (gammaFiniteDirectSumObj hM {n : ℕ | n ∉ K}) := by
  rw [TauCeti.AbelianK0.of_congr (gammaFiniteNatDirectSumSplitIso hM K),
    TauCeti.AbelianK0.of_congr (prodObjIsoBiprod _ _), TauCeti.AbelianK0.of_biprod,
    abelianK0_gammaFiniteDirectSum_finset hM K]
  abel

/-- Unconditional convergence of complex terms: for any `Γ`-finite chain complex `C` in
`CanonicalBDFModuleCat 𝒜`, the alternating series `∑ i, (-1)^i [C_i]` converges unconditionally
in `zG0AdicTopology 𝒜` to `[⨁ n, C_{2n}] - [⨁ n, C_{2n + 1}]`. -/
theorem hasSum_alternating_of_isGammaFiniteComplex
    {C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ} (hC : IsGammaFiniteComplex C) :
    @HasSum (G0BDF 𝒜) ℕ _ (zG0AdicTopology 𝒜)
      (fun i ↦ ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (C.X i))
      (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.even) -
        TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.odd))
      (SummationFilter.unconditional ℕ) := by
  classical
  rw [hasSum_zG0AdicTopology_iff]
  intro U
  obtain ⟨N, hN⟩ := hC.eventually_coneIicSet_piece_eq_bot U.val
  refine ⟨Finset.range N, fun S hBS ↦ ?_⟩
  let SEven := S.filter Even
  let SOdd := S.filter Odd
  let KEven := (Finset.range (S.sup id + 1)).filter (fun n ↦ 2 * n ∈ S)
  let KOdd := (Finset.range (S.sup id + 1)).filter (fun n ↦ 2 * n + 1 ∈ S)
  have hS_split : (∑ i ∈ S, ((-1 : ℤ) ^ i) • (TauCeti.AbelianK0.of (C.X i) : G0BDF 𝒜)) =
      (∑ i ∈ SEven, ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (C.X i)) +
        (∑ i ∈ SOdd, ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (C.X i)) := by
    have hunion : SEven ∪ SOdd = S := by
      ext i
      simp only [SEven, SOdd, Finset.mem_union, Finset.mem_filter]
      rcases Nat.even_or_odd i with h | h
      · exact ⟨fun h' ↦ h'.elim And.left And.left, fun hi ↦ Or.inl ⟨hi, h⟩⟩
      · exact ⟨fun h' ↦ h'.elim And.left And.left, fun hi ↦ Or.inr ⟨hi, h⟩⟩
    have hdisj : Disjoint SEven SOdd := Finset.disjoint_filter.mpr fun i _ he ho ↦
      (Nat.not_odd_iff_even.mpr he) ho
    rw [← Finset.sum_union hdisj, hunion]
  have hEven_eq : (∑ i ∈ SEven, ((-1 : ℤ) ^ i) • (TauCeti.AbelianK0.of (C.X i) : G0BDF 𝒜)) =
      ∑ n ∈ KEven, TauCeti.AbelianK0.of (C.X (2 * n)) := by
    refine Finset.sum_bij (fun i _ ↦ i / 2) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiS, hiE⟩ := Finset.mem_filter.mp hi
      have hle : i / 2 ≤ S.sup id := (Nat.div_le_self i 2).trans (Finset.le_sup (f := id) hiS)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rwa [Nat.two_mul_div_two_of_even hiE]
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      rw [← Nat.two_mul_div_two_of_even h1, ← Nat.two_mul_div_two_of_even h2, heq]
    · intro n hn
      obtain ⟨_, hnS⟩ := Finset.mem_filter.mp hn
      refine ⟨2 * n, Finset.mem_filter.mpr ⟨hnS, even_two_mul n⟩, by omega⟩
    · intro i hi
      have hiE := (Finset.mem_filter.mp hi).2
      rcases hiE with ⟨n, rfl⟩
      have hpow : (-1 : ℤ) ^ (n + n) = 1 := Even.neg_one_pow ⟨n, rfl⟩
      rw [hpow, one_smul]
      congr 2
      omega
  have hOdd_eq : (∑ i ∈ SOdd, ((-1 : ℤ) ^ i) • (TauCeti.AbelianK0.of (C.X i) : G0BDF 𝒜)) =
      -(∑ n ∈ KOdd, TauCeti.AbelianK0.of (C.X (2 * n + 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ ↦ i / 2) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiS, hiO⟩ := Finset.mem_filter.mp hi
      have hle : i / 2 ≤ S.sup id := (Nat.div_le_self i 2).trans (Finset.le_sup (f := id) hiS)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      obtain ⟨n, rfl⟩ := hiO
      simpa [show (2 * n + 1) / 2 = n by omega] using hiS
    · intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨n₁, rfl⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨n₂, rfl⟩ := (Finset.mem_filter.mp hi₂).2
      have hd : n₁ = n₂ := by simpa [show (2 * n₁ + 1) / 2 = n₁ by omega,
        show (2 * n₂ + 1) / 2 = n₂ by omega] using heq
      rw [hd]
    · intro n hn
      obtain ⟨_, hnS⟩ := Finset.mem_filter.mp hn
      refine ⟨2 * n + 1, Finset.mem_filter.mpr ⟨hnS, ⟨n, rfl⟩⟩, by omega⟩
    · intro i hi
      obtain ⟨n, rfl⟩ := (Finset.mem_filter.mp hi).2
      have hpow : (-1 : ℤ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
      rw [hpow, neg_one_smul]
      congr 3
      omega
  have hdiff_eq : (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.even) -
        TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.odd) : G0BDF 𝒜) -
      ∑ i ∈ S, ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (C.X i) =
      TauCeti.AbelianK0.of (gammaFiniteDirectSumObj hC.even {n : ℕ | n ∉ KEven}) -
        TauCeti.AbelianK0.of (gammaFiniteDirectSumObj hC.odd {n : ℕ | n ∉ KOdd}) := by
    rw [hS_split, hEven_eq, hOdd_eq]
    rw [← abelianK0_gammaFiniteNatDirectSumObj_sub_finset hC.even KEven,
      ← abelianK0_gammaFiniteNatDirectSumObj_sub_finset hC.odd KOdd]
    abel
  rw [hdiff_eq]
  refine (zSubmoduleG0 𝒜 U).sub_mem (of_mem_zSubmoduleG0 𝒜 U fun g hg ↦ ?_)
    (of_mem_zSubmoduleG0 𝒜 U fun g hg ↦ ?_)
  · rw [gammaFiniteDirectSumObj_piece, directSumPieces_eq_bot_iff]
    rintro ⟨n, hn⟩
    have hnS : 2 * n ∉ S := fun hmem ↦ hn <| by
      have hle : n ≤ S.sup id := (by omega : n ≤ 2 * n).trans (Finset.le_sup (f := id) hmem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
    have hnN : N ≤ 2 * n := by
      by_contra hlt
      exact hnS (hBS (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
    exact hN (2 * n) hnN g hg
  · rw [gammaFiniteDirectSumObj_piece, directSumPieces_eq_bot_iff]
    rintro ⟨n, hn⟩
    have hnS : 2 * n + 1 ∉ S := fun hmem ↦ hn <| by
      have hle : n ≤ S.sup id := (by omega : n ≤ 2 * n + 1).trans (Finset.le_sup (f := id) hmem)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
    have hnN : N ≤ 2 * n + 1 := by
      by_contra hlt
      exact hnS (hBS (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
    exact hN (2 * n + 1) hnN g hg

private theorem abelianK0_X_eq_homology_add_images
    (C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) (j : ℕ) :
    (TauCeti.AbelianK0.of (C.X j) : G0BDF 𝒜) =
      TauCeti.AbelianK0.of (C.homology j) +
        TauCeti.AbelianK0.of (Abelian.image (C.d (j + 1) j)) +
        TauCeti.AbelianK0.of (Abelian.image (C.d j ((ComplexShape.down ℕ).next j))) := by
  have hcyc : C.cycles j ≅ kernel (C.d j ((ComplexShape.down ℕ).next j)) :=
    IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel j ((ComplexShape.down ℕ).next j) rfl)
      (limit.isLimit (parallelPair (C.d j ((ComplexShape.down ℕ).next j)) 0))
  have hhom : C.homology j ≅ cokernel (C.toCycles (j + 1) j) :=
    IsColimit.coconePointUniqueUpToIso (C.homologyIsCokernel (j + 1) j (ChainComplex.prev ℕ j))
      (colimit.isColimit (parallelPair (C.toCycles (j + 1) j) 0))
  have him_toCycles : (TauCeti.AbelianK0.of (Abelian.image (C.toCycles (j + 1) j)) : G0BDF 𝒜) =
      TauCeti.AbelianK0.of (Abelian.image (C.d (j + 1) j)) := by
    have h1 := TauCeti.AbelianK0.of_eq_of_kernel_add_of_coimage (C.toCycles (j + 1) j)
    have h2 := TauCeti.AbelianK0.of_eq_of_kernel_add_of_coimage
      (C.toCycles (j + 1) j ≫ C.iCycles j)
    have hk : (TauCeti.AbelianK0.of (kernel (C.toCycles (j + 1) j ≫ C.iCycles j)) : G0BDF 𝒜) =
        TauCeti.AbelianK0.of (kernel (C.toCycles (j + 1) j)) :=
      TauCeti.AbelianK0.of_congr (kernelCompMono (C.toCycles (j + 1) j) (C.iCycles j))
    rw [hk] at h2
    have hcoim : (TauCeti.AbelianK0.of (Abelian.coimage (C.toCycles (j + 1) j)) : G0BDF 𝒜) =
        TauCeti.AbelianK0.of (Abelian.coimage (C.toCycles (j + 1) j ≫ C.iCycles j)) :=
      add_left_cancel (h1.symm.trans h2)
    rw [TauCeti.AbelianK0.of_congr (Abelian.coimageIsoImage (C.toCycles (j + 1) j)),
      TauCeti.AbelianK0.of_congr (Abelian.coimageIsoImage (C.toCycles (j + 1) j ≫ C.iCycles j)),
      C.toCycles_i (j + 1) j] at hcoim
    exact hcoim
  have hX := TauCeti.AbelianK0.of_eq_of_kernel_add_of_coimage
    (C.d j ((ComplexShape.down ℕ).next j))
  have hZ := TauCeti.AbelianK0.of_eq_of_image_add_of_cokernel (C.toCycles (j + 1) j)
  rw [← TauCeti.AbelianK0.of_congr hcyc,
    TauCeti.AbelianK0.of_congr (Abelian.coimageIsoImage (C.d j ((ComplexShape.down ℕ).next j)))]
    at hX
  rw [him_toCycles, ← TauCeti.AbelianK0.of_congr hhom] at hZ
  rw [hX, hZ]
  abel

private theorem abelianK0_image_d_zero (C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) :
    (TauCeti.AbelianK0.of (Abelian.image (C.d 0 ((ComplexShape.down ℕ).next 0))) : G0BDF 𝒜) =
      0 := by
  have hd0 : C.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
    C.shape 0 ((ComplexShape.down ℕ).next 0) (by simp)
  rw [hd0]
  have h0 := TauCeti.AbelianK0.of_eq_of_kernel_add_of_coimage
    (0 : C.X 0 ⟶ C.X ((ComplexShape.down ℕ).next 0))
  rw [TauCeti.AbelianK0.of_congr kernelZeroIsoSource,
    TauCeti.AbelianK0.of_congr (Abelian.coimageIsoImage _)] at h0
  exact left_eq_add.mp h0

/-- Exact finite telescoping homology identity in `G0BDF 𝒜`: for every chain complex `C` and
every `m : ℕ`, `∑ j < m + 1, (-1)^j ([C_j] - [H_j(C)]) = (-1)^m [im(d_{m + 1, m})]`. -/
theorem abelianK0_sum_X_sub_homology (C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ j) • (TauCeti.AbelianK0.of (C.X j) - TauCeti.AbelianK0.of (C.homology j)) =
      ((-1 : ℤ) ^ m) • (TauCeti.AbelianK0.of (Abelian.image (C.d (m + 1) m)) : G0BDF 𝒜) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_smul, one_smul,
      abelianK0_X_eq_homology_add_images C 0, abelianK0_image_d_zero C, add_zero]
    abel
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, abelianK0_X_eq_homology_add_images C (m + 1),
      show (ComplexShape.down ℕ).next (m + 1) = m from ChainComplex.next_nat_succ m]
    have hpow : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by ring
    rw [hpow, neg_smul, neg_smul, smul_sub, smul_add, smul_add]
    abel

/-- Unconditional convergence of homology terms: for any `Γ`-finite chain complex `C` in
`CanonicalBDFModuleCat 𝒜`, the alternating series `∑ i, (-1)^i [H_i(C)]` converges unconditionally
in `zG0AdicTopology 𝒜` to `[⨁ n, C_{2n}] - [⨁ n, C_{2n + 1}]`. -/
theorem hasSum_homology_alternating_of_isGammaFiniteComplex
    {C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ} (hC : IsGammaFiniteComplex C) :
    @HasSum (G0BDF 𝒜) ℕ _ (zG0AdicTopology 𝒜)
      (fun i ↦ ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (C.homology i))
      (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.even) -
        TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.odd))
      (SummationFilter.unconditional ℕ) := by
  classical
  have hdiff : @HasSum (G0BDF 𝒜) ℕ _ (zG0AdicTopology 𝒜)
      (fun i ↦ ((-1 : ℤ) ^ i) •
        (TauCeti.AbelianK0.of (C.X i) - TauCeti.AbelianK0.of (C.homology i)))
      0 (SummationFilter.unconditional ℕ) := by
    rw [hasSum_zG0AdicTopology_iff]
    intro U
    obtain ⟨N, hN⟩ := hC.eventually_coneIicSet_piece_eq_bot U.val
    refine ⟨Finset.range (N + 1), fun S hBS ↦ ?_⟩
    rw [zero_sub]
    refine (zSubmoduleG0 𝒜 U).neg_mem ?_
    have hS_eq : S = Finset.range (N + 1) ∪ (S \ Finset.range (N + 1)) :=
      (Finset.union_sdiff_of_subset hBS).symm
    have hdisj : Disjoint (Finset.range (N + 1)) (S \ Finset.range (N + 1)) :=
      disjoint_sdiff_self_right
    rw [hS_eq, Finset.sum_union hdisj, abelianK0_sum_X_sub_homology C N]
    refine (zSubmoduleG0 𝒜 U).add_mem ?_ (Submodule.sum_mem _ fun j hj ↦ ?_)
    · refine Submodule.smul_mem _ _ ?_
      exact of_mem_zSubmoduleG0_of_mono 𝒜 U (Abelian.image.ι (C.d (N + 1) N))
        (hN N le_rfl)
    · have hjN : N ≤ j := by
        have hnot : j ∉ Finset.range (N + 1) := (Finset.mem_sdiff.mp hj).2
        rw [Finset.mem_range] at hnot
        omega
      refine Submodule.smul_mem _ _ ((zSubmoduleG0 𝒜 U).sub_mem ?_ ?_)
      · exact of_mem_zSubmoduleG0 𝒜 U (hN j hjN)
      · exact of_mem_zSubmoduleG0 𝒜 U fun g hg ↦
          BDFModuleCat.homology_piece_eq_bot_of_X_piece_eq_bot C j g (hN j hjN g hg)
  rw [hasSum_zG0AdicTopology_iff]
  intro U
  obtain ⟨B₁, hB₁⟩ := (hasSum_zG0AdicTopology_iff 𝒜).mp
    (hasSum_alternating_of_isGammaFiniteComplex hC) U
  obtain ⟨B₂, hB₂⟩ := (hasSum_zG0AdicTopology_iff 𝒜).mp hdiff U
  refine ⟨B₁ ∪ B₂, fun S hS ↦ ?_⟩
  have h1 := hB₁ S (Finset.subset_union_left.trans hS)
  have h2 := hB₂ S (Finset.subset_union_right.trans hS)
  rw [zero_sub] at h2
  have heq : (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.even) -
        TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.odd) : G0BDF 𝒜) -
      ∑ i ∈ S, ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (C.homology i) =
      (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.even) -
        TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj hC.odd) -
        ∑ i ∈ S, ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (C.X i)) -
      (-∑ i ∈ S, ((-1 : ℤ) ^ i) • (TauCeti.AbelianK0.of (C.X i) -
        TauCeti.AbelianK0.of (C.homology i))) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [heq]
  exact (zSubmoduleG0 𝒜 U).sub_mem h1 h2

end GammaFiniteConvergence

/-! ### Convergence of Graded `Tor` Alternating Sum (Section 12.1, Lemma 29) -/

section GradedTorConvergence

universe uk uΓ uR
variable {k : Type uk} [Field k] {Γ : Type uΓ} [DecidableEq Γ] [AddCommGroup Γ]
  {R : Type uR} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
  [IsPDCFAlgebra 𝒜]

/-- Bundled double direct sum `⨁ p : ℕ × ℕ, M (a p.1) ⊗_R N (b p.2)` in `CanonicalBDFModuleCat 𝒜`
for strictly monotone index maps `a, b : ℕ → ℕ`. -/
noncomputable abbrev doubleTensorSumObj {M N : ℕ → CanonicalBDFModuleCat 𝒜}
    (hM : IsGammaFiniteSeq M) (hN : IsGammaFiniteSeq N)
    {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b) : CanonicalBDFModuleCat 𝒜 :=
  doubleTensorDirectSumObj hM hN (fun p : ℕ × ℕ ↦ (a p.1, b p.2))
    fun _ _ h ↦ Prod.ext (ha.injective (congrArg Prod.fst h))
      (hb.injective (congrArg Prod.snd h))

/-- Strict monotonicity of the even index subsequence `n ↦ 2 * n`. -/
theorem strictMono_evenSeq : StrictMono (fun n : ℕ ↦ 2 * n) := fun _ _ h ↦ by
  dsimp only
  omega

/-- Strict monotonicity of the odd index subsequence `n ↦ 2 * n + 1`. -/
theorem strictMono_oddSeq : StrictMono (fun n : ℕ ↦ 2 * n + 1) := fun _ _ h ↦ by
  dsimp only
  omega

private theorem exact_directSum_lmap {A B C : ℕ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    {f : ∀ i, A i →ₗ[R] B i} {g : ∀ i, B i →ₗ[R] C i}
    (hex : ∀ i : ℕ, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  classical
  intro y
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ DFinsupp.ext fun i ↦ by
    rw [← hx, DirectSum.lmap_apply, DirectSum.lmap_apply, DirectSum.zero_apply]
    exact (hex i (f i (x i))).mpr ⟨x i, rfl⟩⟩
  have hyi : ∀ i : ℕ, ∃ a : A i, f i a = y i := fun i ↦ (hex i (y i)).mp <| by
    have h0 := congrArg (fun z : ⨁ j : ℕ, C j ↦ z i) hy
    simpa [DirectSum.lmap_apply] using h0
  choose a ha using hyi
  refine ⟨∑ i ∈ y.support, DirectSum.lof R ℕ A i (a i), ?_⟩
  rw [map_sum]
  conv_rhs => rw [directSum_eq_sum_support_lof (R := R) y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DirectSum.lmap_lof, ha i]

private noncomputable def columnSumIsoDoubleTensor
    {M : ℕ → CanonicalBDFModuleCat 𝒜} (hM : IsGammaFiniteSeq M)
    {N : ℕ → CanonicalBDFModuleCat 𝒜} (hN : IsGammaFiniteSeq N)
    {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b) :
    gammaFiniteNatDirectSumObj
        ((isGammaFiniteSeq_columnSumTensorSeq hM hN a ha.injective).comp_strictMono hb) ≅
      doubleTensorSumObj hM hN ha hb := by
  classical
  let F := fun j : ℕ ↦ ⨁ i : ℕ, (M (a i)) ⊗[R] (N (b j))
  let T := fun p : ℕ × ℕ ↦ (M (a p.1)) ⊗[R] (N (b p.2))
  let fwd : (⨁ j : ℕ, F j) →ₗ[R] ⨁ p : ℕ × ℕ, T p :=
    DirectSum.toModule R ℕ _ fun j ↦ DirectSum.toModule R ℕ _ fun i ↦
      DirectSum.lof R (ℕ × ℕ) T (i, j)
  let bwd : (⨁ p : ℕ × ℕ, T p) →ₗ[R] ⨁ j : ℕ, F j :=
    DirectSum.toModule R (ℕ × ℕ) _ fun p ↦
      (DirectSum.lof R ℕ F p.2).comp (DirectSum.lof R ℕ (fun i ↦ T (i, p.2)) p.1)
  have hleft : bwd.comp fwd = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun j ↦ DirectSum.linearMap_ext R fun i ↦
      LinearMap.ext fun x ↦ ?_
    dsimp only [fwd, bwd]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
    rfl
  have hright : fwd.comp bwd = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ ?_
    dsimp only [fwd, bwd]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof,
      DirectSum.toModule_lof]
  refine BDFModuleCat.isoMk (LinearEquiv.ofLinearMap fwd bwd hright hleft) fun g x hx ↦ ?_
  have hhom : TauCeti.LinearMap.IsHomogeneous fwd
      (gammaFiniteNatDirectSumObj
        ((isGammaFiniteSeq_columnSumTensorSeq hM hN a ha.injective).comp_strictMono hb)).piece
      (doubleTensorSumObj hM hN ha hb).piece 0 :=
    isHomogeneous_directSum_toModule fun j ↦ isHomogeneous_directSum_toModule fun i ↦
      isHomogeneous_directSum_lof (fun p : ℕ × ℕ ↦ tensorPieces 𝒜 (M (a p.1)).piece
        (N (b p.2)).piece) (i, j)
  exact (isHomogeneous_zero_iff.mp hhom) g x hx

omit [IsPDCFAlgebra 𝒜] in
private theorem abelianK0_columnSum_eq_doubleTensor_sub
    {M N : CanonicalBDFModuleCat 𝒜} (resM : BDFFreeResolution M)
    (hM : IsGammaFiniteComplex resM.complex) (resN : BDFFreeResolution N)
    (hN : IsGammaFiniteComplex resN.complex) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj
        ((isGammaFiniteComplex_tensorRightChainComplex hM N).comp_strictMono hφ)) : G0BDF 𝒜) =
      TauCeti.AbelianK0.of (doubleTensorSumObj hM hN hφ strictMono_evenSeq) -
        TauCeti.AbelianK0.of (doubleTensorSumObj hM hN hφ strictMono_oddSeq) := by
  let X := columnSumTensorSeq hM resN.complex.X φ hφ.injective
  let diff : ∀ j : ℕ, X (j + 1) ⟶ X j := fun j ↦
    BDFModuleCat.ofHom
      (DirectSum.lmap fun i ↦ TensorProduct.map LinearMap.id (resN.complex.d (j + 1) j).hom)
      (isHomogeneous_directSum_lmap fun i ↦ isHomogeneous_tensorProduct_map 𝒜
        (TauCeti.LinearMap.isHomogeneous_id (resM.complex.X (φ i)).piece)
        (resN.complex.d (j + 1) j).isHomogeneous)
  have hsq : ∀ j : ℕ, diff (j + 1) ≫ diff j = 0 := fun j ↦ by
    refine BDFModuleCat.hom_ext <| DirectSum.linearMap_ext R fun i ↦ TensorProduct.ext' fun x y ↦ ?_
    have hd := congrArg (fun f : resN.complex.X (j + 2) ⟶ resN.complex.X j ↦ f.hom y)
      (resN.complex.d_comp_d (j + 2) (j + 1) j)
    simp only [BDFModuleCat.hom_comp, LinearMap.comp_apply, BDFModuleCat.hom_zero,
      LinearMap.zero_apply] at hd
    change (DirectSum.lmap fun i ↦ TensorProduct.map LinearMap.id (resN.complex.d (j + 1) j).hom)
      ((DirectSum.lmap fun i ↦ TensorProduct.map LinearMap.id (resN.complex.d (j + 2) (j + 1)).hom)
        (DirectSum.lof R ℕ (fun i ↦ ↑(resM.complex.X (φ i)) ⊗[R] ↑(resN.complex.X (j + 2))) i
          (x ⊗ₜ[R] y))) = 0
    rw [DirectSum.lmap_lof, TensorProduct.map_tmul, DirectSum.lmap_lof, TensorProduct.map_tmul,
      LinearMap.id_apply, hd, TensorProduct.tmul_zero, map_zero]
  let C : ChainComplex (CanonicalBDFModuleCat 𝒜) ℕ := ChainComplex.of X diff hsq
  have hC_gamma : IsGammaFiniteComplex C := isGammaFiniteSeq_columnSumTensorSeq hM hN φ hφ.injective
  have hd : ∀ j : ℕ, C.d (j + 1) j = diff j := ChainComplex.of_d X diff
  let Tgt := gammaFiniteNatDirectSumObj
    ((isGammaFiniteComplex_tensorRightChainComplex hM N).comp_strictMono hφ)
  let aug : C.X 0 ⟶ Tgt :=
    BDFModuleCat.ofHom
      (DirectSum.lmap fun i ↦ TensorProduct.map LinearMap.id resN.aug.hom)
      (isHomogeneous_directSum_lmap fun i ↦ isHomogeneous_tensorProduct_map 𝒜
        (TauCeti.LinearMap.isHomogeneous_id (resM.complex.X (φ i)).piece) resN.aug.isHomogeneous)
  have hsurj : Function.Surjective aug.hom :=
    (DirectSum.lmap_surjective _).mpr fun i ↦
      LinearMap.lTensor_surjective (resM.complex.X (φ i)) resN.surjective_aug
  have hex0 : Function.Exact (C.d 1 0).hom aug.hom := by
    rw [hd 0]
    refine exact_directSum_lmap fun i ↦ ?_
    have _ : Module.Flat R (resM.complex.X (φ i)) := (resM.isFree (φ i)).moduleFlat
    exact Module.Flat.lTensor_exact (resM.complex.X (φ i)) resN.exact_zero
  have hex : ∀ j : ℕ, Function.Exact (C.d (j + 2) (j + 1)).hom (C.d (j + 1) j).hom := fun j ↦ by
    rw [hd (j + 1), hd j]
    refine exact_directSum_lmap fun i ↦ ?_
    have _ : Module.Flat R (resM.complex.X (φ i)) := (resM.isFree (φ i)).moduleFlat
    exact Module.Flat.lTensor_exact (resM.complex.X (φ i)) (resN.exact_succ j)
  have hK0 := AbelianK0.of_eq_even_sub_odd_of_gammaFinite C hC_gamma aug hsurj hex0 hex
  rw [TauCeti.AbelianK0.of_congr (columnSumIsoDoubleTensor hM hN hφ strictMono_evenSeq),
    TauCeti.AbelianK0.of_congr (columnSumIsoDoubleTensor hM hN hφ strictMono_oddSeq)] at hK0
  exact hK0

/-- For BDF modules `M, N` admitting `Γ`-finite BDF free resolutions `resM` (`F_•`) and `resN`
(`G_•`), the alternating series `∑ i, (-1)^i [Tor_i^R(M, N)]` converges unconditionally in
`zG0AdicTopology 𝒜` to
`[(⨁_{i,j} F_{2i} ⊗_R G_{2j}) ⊞ (⨁_{i,j} F_{2i+1} ⊗_R G_{2j+1})] -`
`[(⨁_{i,j} F_{2i+1} ⊗_R G_{2j}) ⊞ (⨁_{i,j} F_{2i} ⊗_R G_{2j+1})]`. -/
theorem hasSum_bdfTor_alternating_of_gammaFinite
    {M N : CanonicalBDFModuleCat 𝒜} (resM : BDFFreeResolution M)
    (hM : IsGammaFiniteComplex resM.complex) (resN : BDFFreeResolution N)
    (hN : IsGammaFiniteComplex resN.complex) :
    @HasSum (G0BDF 𝒜) ℕ _ (zG0AdicTopology 𝒜)
      (fun i ↦ ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (bdfTorObj 𝒜 i M N))
      (TauCeti.AbelianK0.of
          (doubleTensorSumObj hM hN strictMono_evenSeq strictMono_evenSeq ⊞
            doubleTensorSumObj hM hN strictMono_oddSeq strictMono_oddSeq) -
        TauCeti.AbelianK0.of
          (doubleTensorSumObj hM hN strictMono_oddSeq strictMono_evenSeq ⊞
            doubleTensorSumObj hM hN strictMono_evenSeq strictMono_oddSeq))
      (SummationFilter.unconditional ℕ) := by
  have hhom := hasSum_homology_alternating_of_isGammaFiniteComplex
    (isGammaFiniteComplex_tensorRightChainComplex hM N)
  have heq_tor : (fun i : ℕ ↦ ((-1 : ℤ) ^ i) •
        (TauCeti.AbelianK0.of ((tensorRightChainComplex resM.complex N).homology i) : G0BDF 𝒜)) =
      fun i : ℕ ↦ ((-1 : ℤ) ^ i) • TauCeti.AbelianK0.of (bdfTorObj 𝒜 i M N) := funext fun i ↦ by
    rw [TauCeti.AbelianK0.of_congr (bdfTorObjIsoHomology resM N i).symm]
  have heq_target : (TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj
        (isGammaFiniteComplex_tensorRightChainComplex hM N).even) -
      TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj
        (isGammaFiniteComplex_tensorRightChainComplex hM N).odd) : G0BDF 𝒜) =
      TauCeti.AbelianK0.of
          (doubleTensorSumObj hM hN strictMono_evenSeq strictMono_evenSeq ⊞
            doubleTensorSumObj hM hN strictMono_oddSeq strictMono_oddSeq) -
        TauCeti.AbelianK0.of
          (doubleTensorSumObj hM hN strictMono_oddSeq strictMono_evenSeq ⊞
            doubleTensorSumObj hM hN strictMono_evenSeq strictMono_oddSeq) := by
    have hE := abelianK0_columnSum_eq_doubleTensor_sub resM hM resN hN strictMono_evenSeq
    have hO := abelianK0_columnSum_eq_doubleTensor_sub resM hM resN hN strictMono_oddSeq
    rw [TauCeti.AbelianK0.of_biprod, TauCeti.AbelianK0.of_biprod]
    change TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj
        ((isGammaFiniteComplex_tensorRightChainComplex hM N).comp_strictMono strictMono_evenSeq)) -
      TauCeti.AbelianK0.of (gammaFiniteNatDirectSumObj
        ((isGammaFiniteComplex_tensorRightChainComplex hM N).comp_strictMono strictMono_oddSeq)) = _
    rw [hE, hO]
    abel
  rwa [heq_tor, heq_target] at hhom

end GradedTorConvergence

end Papers.arxiv_2304_06932
