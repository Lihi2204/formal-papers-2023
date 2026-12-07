module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Topological properties of
   some classes of submodules", arXiv:2304.07692 (v1), https://arxiv.org/abs/2304.07692. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Spectral.Basic
public import PaperLib.RingTheory.FinitisticDimension.Perfect
public import Papers.arxiv_2304_07692.ConnectednessAndContinuity

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Papers.arxiv_2304_07692.Separation
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Formalized Counterexamples and Scope Discrepancies (`arXiv:2304.07692v1`)

This module provides compiling Lean counterexamples, universally quantified refutations, and
standing-hypothesis non-vacuity witnesses on genuine modules and commutative rings establishing the
exact scope of each source discrepancy documented in `README.md` (`## Formalization Notes`) for
Amartya Goswami, *Topological properties of some classes of submodules* (`arXiv:2304.07692v1`).

## Formalization notes

1. **Theorems 2.2, 2.3, and 2.17**:
   `not_compactSpace_of_maximalClass_subset_finsupp_nat_rat`,
   `not_compactSpace_properClass_finsupp_nat_rat`, and
   `not_spectralSpace_properClass_finsupp_nat_rat` show that for $M = \bigoplus_{n \in \mathbb{N}}
   \mathbb{Q}$ over $\mathbb{Q}$, any proper class $D$ containing $\mathrm{maximalClass}(\mathbb{Q},
   M)$ fails to have a quasi-compact structure space, and $\mathrm{properClass}(M)$ is not
   spectral.
2. **Theorem 2.2 (`fgProperClass`) and Corollary 2.4 (`extraordinaryClass`)**:
   `not_compactSpace_fgProperClass_mvPolynomial_nat_rat` gives a counterexample over
   $R = M = \mathbb{Q}[X_0, X_1, \dots]$ for finitely generated proper submodules, and
   `not_compactSpace_extraordinaryClass_two_gen_perfect` shows that over the commutative
   left-perfect ring $R = \mathbb{Q} \ltimes \bigoplus_{n \in \mathbb{N}} \mathbb{Q}$ and
   $M = R \times R$, the structure space of extraordinary submodules is not quasi-compact.
3. **Theorem 2.11 and Corollary 2.12**:
   `t1Space_and_not_subset_maximalClass_minPrimeClass_int` and
   `discreteTopology_minPrimeClass_int_and_not_isArtinian_int` treat $M = \mathbb{Z}$ over
   $\mathbb{Z}$ and $D = \mathrm{minPrimeClass}(\mathbb{Z}) = \{0\}$.
4. **Corollary 2.15(3) (`minimalAndPrimeClass` vs. `minPrimeClass`)**:
   `not_quasiSober_minimalAndPrimeClass_rat_prod` shows that for $M = \mathbb{Q} \times \mathbb{Q}$
   over $\mathbb{Q}$, `StructureSpace (minimalAndPrimeClass ℚ (ℚ × ℚ))` is not quasi-sober,
   whereas `minPrimeClass` is always quasi-sober (`quasiSober_minPrimeClass`).
5. **Proposition 2.24(2), Proposition 2.24(3), and Section 2 top-module remark**:
   `not_range_pullbackMap_eq_subbasisClosed_ker_int_zmod4` (via $\mathbb{Z} \twoheadrightarrow
   \mathbb{Z}/4\mathbb{Z}$) and `not_denseRange_pullbackMap_int` (via $\mathrm{id}_{\mathbb{Z}}$)
   witness the missing pushforward and $0 \in D'$ conditions, while
   `not_subbasisClosed_union_eq_inf_topModule` witnesses the need for $N, N' \in \mathcal{D}(M)$
   in $\mathcal{C}(N) \cup \mathcal{C}(N') = \mathcal{C}(N \cap N')$ for top modules.
6. **Universally quantified refutations and non-vacuity witnesses**:
   The final two sections refute the unguarded universal statements under all standing and local
   hypotheses and inhabit the repaired hypotheses on non-degenerate modules.
-/

public section

namespace Papers.arxiv_2304_07692

/-- Infinite-dimensional $\mathbb{Q}$-vector space $\bigoplus_{n \in \mathbb{N}} \mathbb{Q}$. -/
noncomputable abbrev InfRatVec := ℕ →₀ ℚ

/-- Polynomial ring $\mathbb{Q}[X_0, X_1, \dots]$ in countably infinitely many variables. -/
noncomputable abbrev InfPolyRing := MvPolynomial ℕ ℚ

end Papers.arxiv_2304_07692

end

public section

namespace Papers.arxiv_2304_07692

open Submodule Topology TopologicalSpace

/-! ### 1. Theorems 2.2, 2.3, and 2.17: Infinite-dimensional vector space over $\mathbb{Q}$ -/

section InfiniteDimCounterexample

private noncomputable def coordHyperplane (n : ℕ) : Submodule ℚ InfRatVec :=
  LinearMap.ker (Finsupp.lapply n : InfRatVec →ₗ[ℚ] ℚ)

private noncomputable def tailSubmodule (k : ℕ) : Submodule ℚ InfRatVec :=
  ⨅ n ≥ k, coordHyperplane n

private lemma mem_tailSubmodule_iff {k : ℕ} {f : InfRatVec} :
    f ∈ tailSubmodule k ↔ ∀ n ≥ k, f n = 0 := by
  simp only [tailSubmodule, Submodule.mem_iInf, coordHyperplane, LinearMap.mem_ker,
    Finsupp.lapply_apply]

private lemma coordHyperplane_isCoatom (k : ℕ) : IsCoatom (coordHyperplane k) := by
  refine ⟨fun htop ↦ ?_, fun U hlt ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hmem : Finsupp.single k (1 : ℚ) ∈ coordHyperplane k := htop.symm ▸ mem_top
    simp [coordHyperplane] at hmem
  · obtain ⟨u, huU, huk⟩ := IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
    have huk0 : u k ≠ 0 := by simpa [coordHyperplane] using huk
    have hdiff : x - (x k / u k) • u ∈ coordHyperplane k := by
      simp [coordHyperplane, huk0]
    have hx_eq : x = (x - (x k / u k) • u) + (x k / u k) • u := by simp
    rw [hx_eq]
    exact U.add_mem (hlt.le hdiff) (U.smul_mem _ huU)

private lemma tailSubmodule_mono {j k : ℕ} (hjk : j ≤ k) :
    tailSubmodule j ≤ tailSubmodule k := by
  intro f hf
  rw [mem_tailSubmodule_iff] at hf ⊢
  intro n hnk
  exact hf n (hjk.trans hnk)

private lemma tailSubmodule_le_coordHyperplane (k : ℕ) :
    tailSubmodule k ≤ coordHyperplane k :=
  fun _ hf ↦ (mem_tailSubmodule_iff.mp hf) k le_rfl

private lemma iSup_tailSubmodule_eq_top : (⨆ k : ℕ, tailSubmodule k) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let k := f.support.sup id + 1
  have hf : f ∈ tailSubmodule k := by
    rw [mem_tailSubmodule_iff]
    intro n hnk
    by_contra hne
    have hmem : n ∈ f.support := Finsupp.mem_support_iff.mpr hne
    have hle : n ≤ f.support.sup id := Finset.le_sup (f := id) hmem
    omega
  exact le_iSup tailSubmodule k hf

private lemma compactSpace_elim_iInter_empty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {C : ℕ → Set X} (hclosed : ∀ k, IsClosed (C k)) (hinter : (⋂ k, C k) = ∅) :
    ∃ F : Finset ℕ, (Set.univ : Set X) ⊆ ⋃ k ∈ F, (C k)ᶜ := by
  refine CompactSpace.isCompact_univ.elim_finite_subcover (fun k ↦ (C k)ᶜ)
    (fun k ↦ (hclosed k).isOpen_compl) fun L _ ↦ ?_
  have hnot : L ∉ ⋂ k, C k := hinter ▸ Set.notMem_empty L
  simp only [Set.mem_iInter, not_forall] at hnot
  obtain ⟨k, hk⟩ := hnot
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

/-- **Counterexample to unguarded Theorems 2.2 and 2.3**: for $M = \bigoplus_{n \in \mathbb{N}}
\mathbb{Q}$ over the field (hence left-perfect ring) $\mathbb{Q}$, any proper class $D$ containing
all maximal submodules has a non-quasi-compact structure space. Note that if $\top \in D$, then
$\mathcal{C}(N) = \emptyset \implies N = \top$ fails, whereas any class $D$ with $\top \notin D$
and $\mathrm{maximalClass}(\mathbb{Q}, M) \subseteq D$ fails to be quasi-compact. -/
theorem not_compactSpace_of_maximalClass_subset_finsupp_nat_rat
    {D : Set (Submodule ℚ InfRatVec)} (hmax : maximalClass ℚ InfRatVec ⊆ D)
    (hD : IsProperClass D) :
    ¬ CompactSpace (StructureSpace D) := by
  intro hcomp
  let C : ℕ → Set (StructureSpace D) :=
    fun k ↦ StructureSpace.subbasisClosed D (tailSubmodule k)
  have hinter : (⋂ k : ℕ, C k) = ∅ := by
    rw [StructureSpace.iInter_subbasisClosed, iSup_tailSubmodule_eq_top]
    exact hD.subbasisClosed_top
  obtain ⟨F, hF⟩ :=
    compactSpace_elim_iInter_empty (fun _ ↦ StructureSpace.isClosed_subbasisClosed _)
    hinter
  let K := F.sup id
  let L₀ : StructureSpace D := ⟨coordHyperplane K, hmax (coordHyperplane_isCoatom K)⟩
  have hL₀ : L₀ ∈ ⋃ k ∈ F, (C k)ᶜ := hF trivial
  simp only [Set.mem_iUnion, Set.mem_compl_iff] at hL₀
  obtain ⟨k, hkF, hknot⟩ := hL₀
  exact hknot ((tailSubmodule_mono (Finset.le_sup (f := id) hkF)).trans
    (tailSubmodule_le_coordHyperplane K))

/-- **Counterexample to unguarded Theorems 2.2 and 2.3**: for $M = \bigoplus_{n \in \mathbb{N}}
\mathbb{Q}$ over the field (hence left-perfect ring) $\mathbb{Q}$, the structure space of proper
submodules is not quasi-compact. -/
theorem not_compactSpace_properClass_finsupp_nat_rat :
    ¬ CompactSpace (StructureSpace (properClass ℚ InfRatVec)) :=
  not_compactSpace_of_maximalClass_subset_finsupp_nat_rat
    maximalClass_subset_properClass isProperClass_properClass

/-- **Counterexample to unguarded Theorem 2.17**: for $M = \bigoplus_{n \in \mathbb{N}} \mathbb{Q}$
over $\mathbb{Q}$, the structure space of proper submodules is not spectral. -/
theorem not_spectralSpace_properClass_finsupp_nat_rat :
    ¬ SpectralSpace (StructureSpace (properClass ℚ InfRatVec)) :=
  fun hspec ↦ not_compactSpace_properClass_finsupp_nat_rat hspec.toCompactSpace

end InfiniteDimCounterexample

/-! ### 2. Theorem 2.2: Finitely generated ideals of $\mathbb{Q}[X_0, X_1, \dots]$ -/

section MvPolynomialCounterexample

private noncomputable def initialVarsSubmodule (n : ℕ) : Submodule InfPolyRing InfPolyRing :=
  Submodule.span InfPolyRing (((Finset.range (n + 1)).image MvPolynomial.X : Finset InfPolyRing) :
    Set InfPolyRing)

private lemma initialVarsSubmodule_fg (n : ℕ) : (initialVarsSubmodule n).FG :=
  ⟨(Finset.range (n + 1)).image MvPolynomial.X, rfl⟩

private lemma initialVarsSubmodule_ne_top (n : ℕ) : initialVarsSubmodule n ≠ ⊤ := by
  intro htop
  have h1 : (1 : InfPolyRing) ∈ initialVarsSubmodule n := htop.symm ▸ mem_top
  let ev0 : InfPolyRing →ₐ[ℚ] ℚ := MvPolynomial.aeval fun _ : ℕ ↦ (0 : ℚ)
  have h0 : ev0 (1 : InfPolyRing) = 0 := by
    refine Submodule.span_induction (fun p hp ↦ ?_) (by simp)
      (fun a b _ _ iha ihb ↦ by simp [iha, ihb]) (fun r a _ iha ↦ by simp [iha]) h1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    simp [ev0]
  simp at h0

private lemma iInter_initialVarsSubmodule_empty :
    (⋂ n : ℕ, StructureSpace.subbasisClosed (fgProperClass InfPolyRing InfPolyRing)
      (initialVarsSubmodule n)) = ∅ := by
  ext L
  simp only [Set.mem_iInter, StructureSpace.mem_subbasisClosed_iff,
    Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨G, hG⟩ := L.property.2
  let varBound (g : InfPolyRing) : ℕ := (g.support.biUnion Finsupp.support).sup id
  let N : ℕ := G.sup varBound
  refine ⟨N + 1, fun hle ↦ L.property.1 (eq_top_iff.mpr fun p _ ↦ ?_)⟩
  have hX_mem {i : ℕ} (hi : i ≤ N) : MvPolynomial.X i ∈ L.val :=
    hle (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)))
  have hcoeff0 : ∀ g ∈ G, g.coeff 0 = 0 := by
    intro g hgG
    by_cases h0 : (0 : ℕ →₀ ℕ) ∈ g.support
    · have hgL : g ∈ L.val := hG ▸ Submodule.subset_span (Finset.mem_coe.mpr hgG)
      have hrest : ∑ d ∈ g.support.erase 0, MvPolynomial.monomial d (g.coeff d) ∈ L.val := by
        refine Submodule.sum_mem L.val fun d hd ↦ ?_
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (Finset.ne_of_mem_erase hd)
        have hiN : i ≤ N := (Finset.le_sup (f := id)
          (Finset.mem_biUnion.mpr ⟨d, Finset.mem_of_mem_erase hd, hi⟩)).trans
            (Finset.le_sup (f := varBound) hgG)
        have hdi : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
          ext j
          by_cases hji : j = i
          · subst hji
            have hpos : 1 ≤ d j :=
              Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
            simp [Nat.add_sub_of_le hpos]
          · simp [hji]
        have hmul : MvPolynomial.monomial d (g.coeff d) =
            MvPolynomial.monomial (d - Finsupp.single i 1) (g.coeff d) * MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm, ← hdi, mul_one]
        rw [hmul, ← smul_eq_mul]
        exact L.val.smul_mem _ (hX_mem hiN)
      have hsum : g = MvPolynomial.C (g.coeff 0) +
          ∑ d ∈ g.support.erase 0, MvPolynomial.monomial d (g.coeff d) := by
        conv_lhs => rw [MvPolynomial.as_sum g, ← Finset.add_sum_erase _ _ h0]
        rfl
      have hCmem : MvPolynomial.C (g.coeff 0) ∈ L.val := by
        have hsub : g - ∑ d ∈ g.support.erase 0, MvPolynomial.monomial d (g.coeff d) ∈ L.val :=
          L.val.sub_mem hgL hrest
        nth_rw 1 [hsum] at hsub
        rwa [add_sub_cancel_right] at hsub
      by_contra hc0
      have h1mem : (1 : InfPolyRing) ∈ L.val := by
        have hsm := L.val.smul_mem (MvPolynomial.C (g.coeff 0)⁻¹) hCmem
        rwa [smul_eq_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hsm
      exact L.property.1 (eq_top_iff.mpr fun q _ ↦ by simpa using L.val.smul_mem q h1mem)
    · exact Finsupp.notMem_support_iff.mp h0
  have hX : MvPolynomial.X (N + 1) ∈ L.val :=
    hle (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨N + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)))
  let evalPt : ℕ → ℚ := fun i ↦ if i = N + 1 then 1 else 0
  have heval_L : MvPolynomial.eval evalPt (MvPolynomial.X (N + 1)) = 0 := by
    rw [← hG] at hX
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun a b _ _ iha ihb ↦ by simp [iha, ihb]) (fun r a _ iha ↦ by simp [iha]) hX
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hd (hcoeff0 g hg)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hle_i : i ≤ N := (Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨d, hd, hi⟩)).trans (Finset.le_sup (f := varBound) hg)
    have hne : i ≠ N + 1 := by omega
    have hdi_ne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [Finset.prod_eq_zero hi (by simp [evalPt, hne, hdi_ne]), mul_zero]
  simp [evalPt] at heval_L

/-- **Counterexample to unguarded Theorem 2.2**: for the cyclic (hence finitely generated)
module $M = R = \mathbb{Q}[X_0, X_1, \dots]$ over the non-Noetherian ring
$R = \mathbb{Q}[X_0, X_1, \dots]$, the structure space of finitely generated proper submodules
is not quasi-compact. -/
theorem not_compactSpace_fgProperClass_mvPolynomial_nat_rat :
    ¬ CompactSpace (StructureSpace (fgProperClass InfPolyRing InfPolyRing)) := by
  intro hcomp
  obtain ⟨F, hF⟩ := compactSpace_elim_iInter_empty
    (fun n ↦ StructureSpace.isClosed_subbasisClosed (D := fgProperClass InfPolyRing InfPolyRing)
      (initialVarsSubmodule n)) iInter_initialVarsSubmodule_empty
  let K := F.sup id
  let L₀ : StructureSpace (fgProperClass InfPolyRing InfPolyRing) :=
    ⟨initialVarsSubmodule K, ⟨initialVarsSubmodule_ne_top K, initialVarsSubmodule_fg K⟩⟩
  have hL₀ : L₀ ∈ ⋃ n ∈ F, (StructureSpace.subbasisClosed _ (initialVarsSubmodule n))ᶜ :=
    hF trivial
  simp only [Set.mem_iUnion, Set.mem_compl_iff] at hL₀
  obtain ⟨n, hnF, hknot⟩ := hL₀
  apply hknot
  change initialVarsSubmodule n ≤ initialVarsSubmodule K
  refine Submodule.span_mono fun p hp ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  have hik : i < K + 1 := Nat.lt_succ_of_le
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (Finset.le_sup (f := id) hnF))
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩)

end MvPolynomialCounterexample

/-! ### 3. Corollary 2.4: Extraordinary submodules of $R \times R$ over a perfect ring -/

section ExtraordinaryPerfectCounterexample

private noncomputable abbrev TSZE := TrivSqZeroExt ℚ InfRatVec

private noncomputable def tszeInv (x : TSZE) : TSZE :=
  TrivSqZeroExt.inl x.fst⁻¹ - TrivSqZeroExt.inr ((x.fst⁻¹ * x.fst⁻¹) • x.snd)

private lemma tszeInv_fst (x : TSZE) : (tszeInv x).fst = x.fst⁻¹ := by
  simp [tszeInv]

private lemma tszeInv_snd (x : TSZE) : (tszeInv x).snd = -((x.fst⁻¹ * x.fst⁻¹) • x.snd) := by
  simp [tszeInv]

private lemma tszeInv_mul {x : TSZE} (hx : x.fst ≠ 0) : tszeInv x * x = 1 := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one, tszeInv_fst, inv_mul_cancel₀ hx]
  · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one, tszeInv_fst, tszeInv_snd,
      op_smul_eq_smul, smul_neg, ← mul_smul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul,
      add_neg_cancel]

private lemma tsze_mem_jacobson_iff (x : TSZE) :
    x ∈ Ideal.jacobson (⊥ : Ideal TSZE) ↔ x.fst = 0 := by
  rw [Ideal.mem_jacobson_iff]
  refine ⟨fun hx ↦ ?_, fun hfst y ↦ ?_⟩
  · by_contra hfst
    obtain ⟨z, hz⟩ := hx (-tszeInv x)
    rw [Submodule.mem_bot, sub_eq_zero] at hz
    have hmul : z * (-tszeInv x) * x = -z := by
      calc z * (-tszeInv x) * x = z * -(tszeInv x * x) := by ring
        _ = z * -1 := by rw [tszeInv_mul hfst]
        _ = -z := mul_neg_one z
    rw [hmul, neg_add_cancel] at hz
    exact zero_ne_one hz
  · refine ⟨tszeInv (x * y + 1), ?_⟩
    have h1 : (x * y + 1).fst ≠ 0 := by simp [hfst]
    have hmul : tszeInv (x * y + 1) * y * x = tszeInv (x * y + 1) * (x * y + 1) -
        tszeInv (x * y + 1) := by ring
    rw [hmul, tszeInv_mul h1, sub_add_cancel, sub_self, Submodule.mem_bot]

private lemma isLeftPerfect_tsze : Ring.IsLeftPerfect TSZE := by
  let J := Ideal.jacobson (⊥ : Ideal TSZE)
  have hJtnil : J.IsTNilpotent := by
    rw [Ideal.isTNilpotent_iff]
    intro a ha
    refine ⟨2, ?_⟩
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    have h0 : (a 0).fst = 0 := (tsze_mem_jacobson_iff (a 0)).mp (ha 0)
    have h1 : (a 1).fst = 0 := (tsze_mem_jacobson_iff (a 1)).mp (ha 1)
    ext <;> simp [h0, h1]
  have hss : IsSemisimpleRing (TSZE ⧸ J) := by
    let f : TSZE →+* ℚ := (TrivSqZeroExt.fstHom ℚ ℚ InfRatVec).toRingHom
    have hf_surj : Function.Surjective f :=
      fun q ↦ ⟨TrivSqZeroExt.inl q, TrivSqZeroExt.fst_inl InfRatVec q⟩
    have hker : RingHom.ker f = J := by
      ext x
      rw [RingHom.mem_ker, tsze_mem_jacobson_iff]
      rfl
    let e : (TSZE ⧸ J) ≃+* ℚ :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
    exact RingEquiv.isSemisimpleRing e.symm
  have hpair : IsSemisimpleRing (TSZE ⧸ J) ∧ J.IsTNilpotent := ⟨hss, hJtnil⟩
  exact ((Ring.isLeftPerfect_tfae TSZE).out 1 5).mpr hpair

private noncomputable def extraSub (k : ℕ) : Submodule TSZE (TSZE × TSZE) where
  carrier := {p : TSZE × TSZE | p.1.fst = 0 ∧ (∀ n ≥ k, p.1.snd n = 0) ∧ p.2.fst = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq :=
    ⟨by simp [hp.1, hq.1], fun n hn ↦ by simp [hp.2.1 n hn, hq.2.1 n hn], by simp [hp.2.2, hq.2.2]⟩
  smul_mem' r {p} hp := by
    refine ⟨by simp [hp.1], fun n hn ↦ ?_, by simp [hp.2.2]⟩
    change (r * p.1).snd n = 0
    rw [TrivSqZeroExt.snd_mul, Finsupp.add_apply]
    have h1 : (r.fst • p.1.snd) n = 0 := by simp [hp.2.1 n hn]
    have h2 : (MulOpposite.op p.1.fst • r.snd) n = 0 := by simp [hp.1]
    rw [h1, h2, add_zero]

private lemma jj_mem_of_isPrime {P : Submodule TSZE (TSZE × TSZE)} (hP : P.IsPrime)
    {p : TSZE × TSZE} (hp1 : p.1.fst = 0) (hp2 : p.2.fst = 0) : p ∈ P := by
  have hcolon : ∀ r : TSZE, r.fst = 0 → r ∈ P.colon Set.univ := fun r hr ↦ by
    rw [mem_colon_univ_iff]
    intro m
    have hrr : r * r = 0 := by ext <;> simp [hr]
    have h0 : r • (r • m) ∈ P := by
      rw [← mul_smul, hrr, zero_smul]
      exact P.zero_mem
    rcases (isPrime_iff.mp hP).2 h0 with hm | hrp
    · exact hm
    · exact mem_colon_univ_iff.mp hrp m
  have h1 : p.1 • ((1 : TSZE), (0 : TSZE)) ∈ P := mem_colon_univ_iff.mp (hcolon p.1 hp1) (1, 0)
  have h2 : p.2 • ((0 : TSZE), (1 : TSZE)) ∈ P := mem_colon_univ_iff.mp (hcolon p.2 hp2) (0, 1)
  have hsum : p = p.1 • ((1 : TSZE), (0 : TSZE)) + p.2 • ((0 : TSZE), (1 : TSZE)) := by
    ext <;> simp
  rw [hsum]
  exact P.add_mem h1 h2

private lemma extraSub_mem_extraordinaryClass (k : ℕ) :
    extraSub k ∈ extraordinaryClass TSZE (TSZE × TSZE) := by
  refine ⟨fun htop ↦ ?_, fun L K hL hK hLK ↦ ?_⟩
  · have hmem : ((1 : TSZE), (0 : TSZE)) ∈ extraSub k := htop.symm ▸ mem_top
    have h1 : (1 : TSZE).fst = 0 := hmem.1
    simp at h1
  · exfalso
    let m₀ : TSZE × TSZE := (TrivSqZeroExt.inr (Finsupp.single k (1 : ℚ)), 0)
    have hm₀_mem : ∀ {N : Submodule TSZE (TSZE × TSZE)}, IsPrimeInter N → m₀ ∈ N := by
      rintro N ⟨_, S, hS, rfl⟩
      exact mem_sInf.mpr fun P hP ↦ jj_mem_of_isPrime (hS P hP) (by simp [m₀]) (by simp [m₀])
    have hm₀N : m₀ ∈ extraSub k := hLK ⟨hm₀_mem hL, hm₀_mem hK⟩
    have h0 : m₀.1.snd k = 0 := hm₀N.2.1 k le_rfl
    simp [m₀] at h0

private noncomputable def extraCoatom1 : Submodule TSZE (TSZE × TSZE) where
  carrier := {p : TSZE × TSZE | p.1.fst = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change (p + q).1.fst = 0
    rw [Prod.fst_add, TrivSqZeroExt.fst_add, hp, hq, add_zero]
  smul_mem' r {p} hp := by
    change (r • p).1.fst = 0
    rw [Prod.smul_fst, smul_eq_mul, TrivSqZeroExt.fst_mul, hp, mul_zero]

private noncomputable def extraCoatom2 : Submodule TSZE (TSZE × TSZE) where
  carrier := {p : TSZE × TSZE | p.2.fst = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change (p + q).2.fst = 0
    rw [Prod.snd_add, TrivSqZeroExt.fst_add, hp, hq, add_zero]
  smul_mem' r {p} hp := by
    change (r • p).2.fst = 0
    rw [Prod.smul_snd, smul_eq_mul, TrivSqZeroExt.fst_mul, hp, mul_zero]

private noncomputable def extraCoatom3 : Submodule TSZE (TSZE × TSZE) where
  carrier := {p : TSZE × TSZE | p.1.fst = p.2.fst}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change (p + q).1.fst = (p + q).2.fst
    rw [Prod.fst_add, Prod.snd_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, hp, hq]
  smul_mem' r {p} hp := by
    change (r • p).1.fst = (r • p).2.fst
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, hp]

private lemma tszeProd_eq_top_of_basis {U : Submodule TSZE (TSZE × TSZE)}
    (h10 : ((1 : TSZE), (0 : TSZE)) ∈ U) (h01 : ((0 : TSZE), (1 : TSZE)) ∈ U) : U = ⊤ :=
  eq_top_iff.mpr fun p _ ↦ by
    have hp_eq : p = p.1 • ((1 : TSZE), (0 : TSZE)) + p.2 • ((0 : TSZE), (1 : TSZE)) := by
      ext <;> simp
    rw [hp_eq]
    exact U.add_mem (U.smul_mem p.1 h10) (U.smul_mem p.2 h01)

private lemma extraCoatom1_isCoatom : IsCoatom extraCoatom1 := by
  refine ⟨fun htop ↦ ?_, fun U hlt ↦ eq_top_iff.mpr fun p _ ↦ ?_⟩
  · have h1 : (1 : TSZE).fst = 0 := (htop.symm ▸ mem_top : ((1 : TSZE), (0 : TSZE)) ∈ extraCoatom1)
    simp at h1
  · obtain ⟨u, huU, hu1⟩ := IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
    have hu1' : u.1.fst ≠ 0 := hu1
    have h0u2 : ((0 : TSZE), u.2) ∈ extraCoatom1 := by change (0 : TSZE).fst = 0; simp
    have hu10 : (u.1, (0 : TSZE)) ∈ U := by
      convert U.sub_mem huU (hlt.le h0u2) using 1
      ext <;> simp
    have h10 : ((1 : TSZE), (0 : TSZE)) ∈ U := by
      convert U.smul_mem (tszeInv u.1) hu10 using 1
      exact Prod.ext (by rw [Prod.smul_fst, smul_eq_mul, tszeInv_mul hu1']) (by simp)
    have h0p2 : ((0 : TSZE), p.2) ∈ extraCoatom1 := by change (0 : TSZE).fst = 0; simp
    have hp_eq : p = p.1 • ((1 : TSZE), (0 : TSZE)) + ((0 : TSZE), p.2) := by ext <;> simp
    rw [hp_eq]
    exact U.add_mem (U.smul_mem p.1 h10) (hlt.le h0p2)

private lemma extraCoatom2_isCoatom : IsCoatom extraCoatom2 := by
  refine ⟨fun htop ↦ ?_, fun U hlt ↦ eq_top_iff.mpr fun p _ ↦ ?_⟩
  · have h1 : (1 : TSZE).fst = 0 := (htop.symm ▸ mem_top : ((0 : TSZE), (1 : TSZE)) ∈ extraCoatom2)
    simp at h1
  · obtain ⟨u, huU, hu2⟩ := IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
    have hu2' : u.2.fst ≠ 0 := hu2
    have hu10 : (u.1, (0 : TSZE)) ∈ extraCoatom2 := by change (0 : TSZE).fst = 0; simp
    have h0u2 : ((0 : TSZE), u.2) ∈ U := by
      convert U.sub_mem huU (hlt.le hu10) using 1
      ext <;> simp
    have h01 : ((0 : TSZE), (1 : TSZE)) ∈ U := by
      convert U.smul_mem (tszeInv u.2) h0u2 using 1
      exact Prod.ext (by simp) (by rw [Prod.smul_snd, smul_eq_mul, tszeInv_mul hu2'])
    have hp10 : (p.1, (0 : TSZE)) ∈ extraCoatom2 := by change (0 : TSZE).fst = 0; simp
    have hp_eq : p = (p.1, (0 : TSZE)) + p.2 • ((0 : TSZE), (1 : TSZE)) := by ext <;> simp
    rw [hp_eq]
    exact U.add_mem (hlt.le hp10) (U.smul_mem p.2 h01)

private lemma extraCoatom3_isCoatom : IsCoatom extraCoatom3 := by
  refine ⟨fun htop ↦ ?_, fun U hlt ↦ ?_⟩
  · have h : (1 : TSZE).fst = (0 : TSZE).fst :=
      (htop.symm ▸ mem_top : ((1 : TSZE), (0 : TSZE)) ∈ extraCoatom3)
    simp at h
  · obtain ⟨u, huU, hu3⟩ := IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
    have hne : (u.1 - u.2).fst ≠ 0 := fun h0 ↦ hu3 (sub_eq_zero.mp (by simpa using h0))
    have hdiff : (u.1 - u.2, (0 : TSZE)) ∈ U := by
      convert U.sub_mem huU (hlt.le (rfl : (u.2, u.2) ∈ extraCoatom3)) using 1
      ext <;> simp
    have h10 : ((1 : TSZE), (0 : TSZE)) ∈ U := by
      convert U.smul_mem (tszeInv (u.1 - u.2)) hdiff using 1
      exact Prod.ext (by rw [Prod.smul_fst, smul_eq_mul, tszeInv_mul hne]) (by simp)
    have h01 : ((0 : TSZE), (1 : TSZE)) ∈ U := by
      convert U.sub_mem (hlt.le (rfl : ((1 : TSZE), (1 : TSZE)) ∈ extraCoatom3)) h10 using 1
      ext <;> simp
    exact tszeProd_eq_top_of_basis h10 h01

/-- **Counterexample to unguarded Corollary 2.4**: for $R = \mathbb{Q} \ltimes \bigoplus_{n \in
\mathbb{N}} \mathbb{Q}$ (a commutative left-perfect ring) and the finitely generated module
$M = R \times R$, the structure space of extraordinary submodules is not quasi-compact. -/
theorem not_compactSpace_extraordinaryClass_two_gen_perfect :
    let R := TrivSqZeroExt ℚ InfRatVec
    let M := R × R
    Ring.IsLeftPerfect R ∧ Module.Finite R M ∧
      ¬ CompactSpace (StructureSpace (extraordinaryClass R M)) := by
  refine ⟨isLeftPerfect_tsze, inferInstance, fun hcomp ↦ ?_⟩
  let D := extraordinaryClass TSZE (TSZE × TSZE)
  let C : ℕ → Set (StructureSpace D) := fun k ↦ StructureSpace.subbasisClosed D (extraSub k)
  have hinter : (⋂ k : ℕ, C k) = ∅ := by
    ext L
    simp only [Set.mem_iInter, C, StructureSpace.mem_subbasisClosed_iff,
      Set.mem_empty_iff_false, iff_false]
    intro hL
    have hinf : extraCoatom1 ⊓ extraCoatom2 ≤ L.val := fun ⟨p1, p2⟩ ⟨hp1, hp2⟩ ↦
      hL (p1.snd.support.sup id + 1) ⟨hp1, fun n hnk ↦ by
        by_contra hne
        have hle : n ≤ p1.snd.support.sup id :=
          Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        omega, hp2⟩
    have hP1 := IsPrimeInter.of_isCoatom extraCoatom1_isCoatom
    have hP2 := IsPrimeInter.of_isCoatom extraCoatom2_isCoatom
    have hP3 := IsPrimeInter.of_isCoatom extraCoatom3_isCoatom
    rcases L.property.2 hP1 hP2 hinf with h1L | h2L
    · have hLeq : L.val = extraCoatom1 := ((lt_or_eq_of_le h1L).resolve_left
        fun hlt ↦ L.property.ne_top (extraCoatom1_isCoatom.2 L.val hlt)).symm
      rcases L.property.2 hP2 hP3 (hLeq ▸ fun _ ⟨hp2, hp3⟩ ↦ hp3.trans hp2) with h2 | h3
      · have hmem : ((1 : TSZE), (0 : TSZE)) ∈ extraCoatom1 :=
          hLeq ▸ h2 (by change (0 : TSZE).fst = 0; simp)
        exact one_ne_zero (hmem : (1 : TSZE).fst = 0)
      · have hmem : ((1 : TSZE), (1 : TSZE)) ∈ extraCoatom1 := hLeq ▸ h3 rfl
        exact one_ne_zero (hmem : (1 : TSZE).fst = 0)
    · have hLeq : L.val = extraCoatom2 := ((lt_or_eq_of_le h2L).resolve_left
        fun hlt ↦ L.property.ne_top (extraCoatom2_isCoatom.2 L.val hlt)).symm
      rcases L.property.2 hP1 hP3 (hLeq ▸ fun _ ⟨hp1, hp3⟩ ↦ hp3.symm.trans hp1) with h1 | h3
      · have hmem : ((0 : TSZE), (1 : TSZE)) ∈ extraCoatom2 :=
          hLeq ▸ h1 (by change (0 : TSZE).fst = 0; simp)
        exact one_ne_zero (hmem : (1 : TSZE).fst = 0)
      · have hmem : ((1 : TSZE), (1 : TSZE)) ∈ extraCoatom2 := hLeq ▸ h3 rfl
        exact one_ne_zero (hmem : (1 : TSZE).fst = 0)
  obtain ⟨F, hF⟩ := compactSpace_elim_iInter_empty
    (fun _ ↦ StructureSpace.isClosed_subbasisClosed _) hinter
  let L₀ : StructureSpace D := ⟨extraSub (F.sup id), extraSub_mem_extraordinaryClass (F.sup id)⟩
  have hL₀ : L₀ ∈ ⋃ k ∈ F, (C k)ᶜ := hF trivial
  simp only [Set.mem_iUnion, Set.mem_compl_iff] at hL₀
  obtain ⟨k, hkF, hknot⟩ := hL₀
  exact hknot fun p hp ↦ ⟨hp.1, fun n hnK ↦ hp.2.1 n ((Finset.le_sup (f := id) hkF).trans hnK),
    hp.2.2⟩

end ExtraordinaryPerfectCounterexample

/-! ### 4. Theorem 2.11 and Corollary 2.12: Minimal prime submodules of $\mathbb{Z}$ -/

section IntMinPrimeCounterexample

private lemma isPrime_bot_int : (⊥ : Submodule ℤ ℤ).IsPrime := by
  rw [isPrime_iff]
  refine ⟨bot_ne_top, fun {r m} hrm ↦ ?_⟩
  rw [Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at hrm
  rcases hrm with rfl | rfl
  · exact Or.inr (by simp)
  · exact Or.inl ((Submodule.mem_bot ℤ).mpr rfl)

/-- For $M = \mathbb{Z}$ over $\mathbb{Z}$, `StructureSpace (minPrimeClass ℤ ℤ)` is a singleton
(and hence $T_1$ and discrete). -/
theorem subsingleton_minPrimeClass_int :
    Subsingleton (StructureSpace (minPrimeClass ℤ ℤ)) where
  allEq P Q := by
    apply StructureSpace.ext
    have hP : (⊥ : Submodule ℤ ℤ) = P.val := P.property.eq_of_le isPrime_bot_int bot_le
    have hQ : (⊥ : Submodule ℤ ℤ) = Q.val := Q.property.eq_of_le isPrime_bot_int bot_le
    exact hP.symm.trans hQ

/-- **Counterexample to unguarded Theorem 2.11**: `StructureSpace (minPrimeClass ℤ ℤ)` is $T_1$,
yet $\mathrm{minPrimeClass}(\mathbb{Z}) \not\subseteq \mathrm{maximalClass}(\mathbb{Z})$. -/
theorem t1Space_and_not_subset_maximalClass_minPrimeClass_int :
    T1Space (StructureSpace (minPrimeClass ℤ ℤ)) ∧
      ¬ (minPrimeClass ℤ ℤ ⊆ maximalClass ℤ ℤ) := by
  have : Subsingleton (StructureSpace (minPrimeClass ℤ ℤ)) := subsingleton_minPrimeClass_int
  refine ⟨inferInstance, fun hsub ↦ ?_⟩
  have hbot_min : (⊥ : Submodule ℤ ℤ) ∈ minPrimeClass ℤ ℤ :=
    ⟨isPrime_bot_int, fun _ _ hle ↦ (le_bot_iff.mp hle).ge⟩
  have hbot_max : IsCoatom (⊥ : Submodule ℤ ℤ) := hsub hbot_min
  let twoZ : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
  have hbot_lt_twoZ : (⊥ : Submodule ℤ ℤ) < twoZ := by
    refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have h2 : (2 : ℤ) ∈ (⊥ : Submodule ℤ ℤ) := heq ▸ Submodule.mem_span_singleton_self (2 : ℤ)
    simp at h2
  have htwoZ_top : twoZ = ⊤ := hbot_max.2 twoZ hbot_lt_twoZ
  have h1 : (1 : ℤ) ∈ twoZ := htwoZ_top.symm ▸ mem_top
  rw [Submodule.mem_span_singleton] at h1
  obtain ⟨k, hk⟩ := h1
  rw [smul_eq_mul] at hk
  omega

/-- **Counterexample to unguarded Corollary 2.12**: `StructureSpace (minPrimeClass ℤ ℤ)` has the
discrete topology and $\mathbb{Z}$ is a Noetherian $\mathbb{Z}$-module, yet $\mathbb{Z}$ is not
an Artinian $\mathbb{Z}$-module. -/
theorem discreteTopology_minPrimeClass_int_and_not_isArtinian_int :
    DiscreteTopology (StructureSpace (minPrimeClass ℤ ℤ)) ∧ ¬ IsArtinian ℤ ℤ := by
  have : Subsingleton (StructureSpace (minPrimeClass ℤ ℤ)) := subsingleton_minPrimeClass_int
  refine ⟨inferInstance, fun hart ↦ ?_⟩
  let S : Set (Submodule ℤ ℤ) := Set.range fun n : ℕ ↦ Submodule.span ℤ {((2 : ℤ) ^ n)}
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := WellFounded.has_min hart S ⟨_, 0, rfl⟩
  have hlt : Submodule.span ℤ {((2 : ℤ) ^ (n + 1))} < Submodule.span ℤ {((2 : ℤ) ^ n)} := by
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨(2 : ℤ), by rw [smul_eq_mul, mul_comm, ← pow_succ]⟩
    · have hmem : (2 : ℤ) ^ n ∈ Submodule.span ℤ {((2 : ℤ) ^ (n + 1))} :=
        heq ▸ Submodule.mem_span_singleton_self _
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨k, hk⟩ := hmem
      rw [smul_eq_mul, pow_succ] at hk
      have hpos : (0 : ℤ) < (2 : ℤ) ^ n := pow_pos (by norm_num) n
      have h1 : 2 * k = 1 := mul_left_cancel₀ hpos.ne' (by linarith)
      omega
  exact hmin _ ⟨n + 1, rfl⟩ hlt

end IntMinPrimeCounterexample

/-! ### 5. Corollary 2.15(3): Minimal-and-prime submodules of $\mathbb{Q} \times \mathbb{Q}$ -/

section MinimalAndPrimeSobrietyCounterexample

private noncomputable def ratLine (c : ℚ) : Submodule ℚ (ℚ × ℚ) :=
  Submodule.span ℚ {((1 : ℚ), c)}

private lemma mem_ratLine_iff {c : ℚ} {x : ℚ × ℚ} :
    x ∈ ratLine c ↔ x.2 = x.1 * c := by
  rw [ratLine, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ by subst ha; simp, fun h ↦ ⟨x.1, Prod.ext (by simp) (by simp [h])⟩⟩

private lemma ratLine_ne_bot (c : ℚ) : ratLine c ≠ ⊥ := by
  intro hbot
  have hmem : ((1 : ℚ), c) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) :=
    hbot ▸ Submodule.mem_span_singleton_self _
  simp at hmem

private lemma ratLine_isAtom (c : ℚ) : IsAtom (ratLine c) := by
  refine ⟨ratLine_ne_bot c, fun K hK ↦ eq_bot_iff.mpr fun x hxK ↦ ?_⟩
  have hxL : x.2 = x.1 * c := mem_ratLine_iff.mp (hK.le hxK)
  by_cases hx1 : x.1 = 0
  · rw [hx1, zero_mul] at hxL
    exact (Submodule.mem_bot ℚ).mpr (Prod.ext hx1 hxL)
  · exfalso
    apply hK.ne
    refine le_antisymm hK.le fun y hyL ↦ ?_
    have hy2 : y.2 = y.1 * c := mem_ratLine_iff.mp hyL
    have hy_eq : y = (y.1 / x.1) • x := by
      ext
      · simp [div_mul_cancel₀ _ hx1]
      · simp only [Prod.smul_snd, smul_eq_mul, hy2, hxL]
        field_simp [hx1]
    rw [hy_eq]
    exact K.smul_mem _ hxK

private lemma ratLine_isCoatom (c : ℚ) : IsCoatom (ratLine c) := by
  refine ⟨fun htop ↦ ?_, fun U hU ↦ eq_top_iff.mpr fun y _ ↦ ?_⟩
  · have hmem : ((0 : ℚ), (1 : ℚ)) ∈ ratLine c := htop.symm ▸ mem_top
    rw [mem_ratLine_iff] at hmem
    simp at hmem
  · obtain ⟨u, huU, huL⟩ := IsConcreteLE.not_le_iff_exists.mp hU.not_ge
    have hne : u.2 - u.1 * c ≠ 0 := sub_ne_zero.mpr (mt mem_ratLine_iff.mpr huL)
    have hdiff : ((0 : ℚ), u.2 - u.1 * c) ∈ U := by
      convert U.sub_mem huU (hU.le (mem_ratLine_iff.mpr (by simp : (u.1, u.1 * c).2 = u.1 * c)))
        using 1
      ext <;> simp
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ U := by
      convert U.smul_mem (u.2 - u.1 * c)⁻¹ hdiff using 1
      ext <;> simp [hne]
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ U := by
      convert U.sub_mem (hU.le (mem_ratLine_iff.mpr (by simp : ((1 : ℚ), c).2 = 1 * c)))
        (U.smul_mem c h01) using 1
      ext <;> simp
    have hy_eq : y = y.1 • ((1 : ℚ), (0 : ℚ)) + y.2 • ((0 : ℚ), (1 : ℚ)) := by
      ext <;> simp
    rw [hy_eq]
    exact U.add_mem (U.smul_mem _ h10) (U.smul_mem _ h01)

private lemma ratLine_mem_minimalAndPrimeClass (c : ℚ) :
    ratLine c ∈ minimalAndPrimeClass ℚ (ℚ × ℚ) :=
  ⟨⟨(ratLine_isCoatom c).1, ratLine_isAtom c⟩, IsPrime.of_isCoatom (ratLine_isCoatom c)⟩

private lemma le_ratLine_subsingleton {N : Submodule ℚ (ℚ × ℚ)} (hN : N ≠ ⊥) :
    {c : ℚ | N ≤ ratLine c}.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have h1 : x.2 = x.1 * c₁ := mem_ratLine_iff.mp (hc₁ hxN)
  have h2 : x.2 = x.1 * c₂ := mem_ratLine_iff.mp (hc₂ hxN)
  have hx1 : x.1 ≠ 0 := fun h ↦ hx0 (Prod.ext (by simp [h]) (by simp [h1, h]))
  exact mul_left_cancel₀ hx1 (h1.symm.trans h2)

private lemma finite_ratLine_of_isClosed_ne_univ
    {E : Set (StructureSpace (minimalAndPrimeClass ℚ (ℚ × ℚ)))}
    (hE : IsClosed E) (hE_ne : E ≠ Set.univ) :
    {c : ℚ | (⟨ratLine c, ratLine_mem_minimalAndPrimeClass c⟩ :
      StructureSpace (minimalAndPrimeClass ℚ (ℚ × ℚ))) ∈ E}.Finite := by
  let D := minimalAndPrimeClass ℚ (ℚ × ℚ)
  have hex : ∃ K ∈ StructureSpace.closedBasis D, E ⊆ K ∧ K ≠ Set.univ := by
    by_contra hno
    apply hE_ne
    rw [StructureSpace.eq_sInter_closedBasis_of_isClosed hE]
    exact Set.sInter_eq_univ.mpr fun K hK ↦ by_contra fun hKne ↦ hno ⟨K, hK.1, hK.2, hKne⟩
  obtain ⟨K, ⟨s, rfl⟩, hEK, hK_ne⟩ := hex
  have hbot_not : (⊥ : Submodule ℚ (ℚ × ℚ)) ∉ s := by
    intro hbot
    apply hK_ne
    refine Set.eq_univ_of_forall fun L ↦ Set.mem_iUnion.mpr ⟨⊥, Set.mem_iUnion.mpr ⟨hbot, ?_⟩⟩
    exact (StructureSpace.subbasisClosed_bot (D := D)).symm ▸ Set.mem_univ L
  have hfin_each : ∀ N ∈ s, {c : ℚ | N ≤ ratLine c}.Finite := fun N hNs ↦
    (le_ratLine_subsingleton fun hbot ↦ hbot_not (hbot ▸ hNs)).finite
  refine (s.finite_toSet.biUnion hfin_each).subset fun c hc ↦ ?_
  have hcK := hEK hc
  simp only [Set.mem_iUnion, StructureSpace.mem_subbasisClosed_iff] at hcK
  obtain ⟨N, hNs, hNc⟩ := hcK
  exact Set.mem_biUnion hNs hNc

/-- **Counterexample to unguarded Corollary 2.15(3)**: for $R = \mathbb{Q}$ and
$M = \mathbb{Q} \times \mathbb{Q}$, the structure space of submodules that are both minimal and
prime is not quasi-sober (whereas `StructureSpace (minPrimeClass ℚ (ℚ × ℚ))` is quasi-sober). -/
theorem not_quasiSober_minimalAndPrimeClass_rat_prod :
    ¬ QuasiSober (StructureSpace (minimalAndPrimeClass ℚ (ℚ × ℚ))) := by
  let D := minimalAndPrimeClass ℚ (ℚ × ℚ)
  have hirr : IsIrreducible (StructureSpace.subbasisClosed D (⊥ : Submodule ℚ (ℚ × ℚ))) := by
    rw [StructureSpace.subbasisClosed_bot]
    refine ⟨⟨⟨ratLine 0, ratLine_mem_minimalAndPrimeClass 0⟩, trivial⟩,
      isPreirreducible_iff_isClosed_union_isClosed.mpr fun E₁ E₂ hE₁ hE₂ huniv ↦ ?_⟩
    by_contra hnot
    rw [not_or] at hnot
    have hfin : ({c : ℚ | (⟨ratLine c, ratLine_mem_minimalAndPrimeClass c⟩ :
          StructureSpace D) ∈ E₁} ∪
        {c : ℚ | (⟨ratLine c, ratLine_mem_minimalAndPrimeClass c⟩ :
          StructureSpace D) ∈ E₂}).Finite :=
      (finite_ratLine_of_isClosed_ne_univ hE₁ (fun h ↦ hnot.1 (h ▸ le_rfl))).union
        (finite_ratLine_of_isClosed_ne_univ hE₂ (fun h ↦ hnot.2 (h ▸ le_rfl)))
    have hunivQ : ({c : ℚ | (⟨ratLine c, ratLine_mem_minimalAndPrimeClass c⟩ :
          StructureSpace D) ∈ E₁} ∪
        {c : ℚ | (⟨ratLine c, ratLine_mem_minimalAndPrimeClass c⟩ :
          StructureSpace D) ∈ E₂}) = Set.univ :=
      Set.eq_univ_of_forall fun c ↦ huniv trivial
    rw [hunivQ] at hfin
    exact Set.infinite_univ hfin
  have homega : omegaHull D (⊥ : Submodule ℚ (ℚ × ℚ)) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have h0 : x ∈ ratLine 0 := omegaHull_le_of_mem (ratLine_mem_minimalAndPrimeClass 0) bot_le hx
    have h1 : x ∈ ratLine 1 := omegaHull_le_of_mem (ratLine_mem_minimalAndPrimeClass 1) bot_le hx
    rw [mem_ratLine_iff] at h0 h1
    exact (Submodule.mem_bot ℚ).mpr
      (Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simp only [Prod.snd_zero]; linarith))
  intro hsober
  have hmem : omegaHull D (⊥ : Submodule ℚ (ℚ × ℚ)) ∈ D :=
    (quasiSober_iff_forall_omegaHull_mem D).mp hsober ⊥ hirr
  rw [homega] at hmem
  exact hmem.1.ne_bot rfl

end MinimalAndPrimeSobrietyCounterexample

/-! ### 6. Proposition 2.24(2) and (3): Surjective quotient and dense-range counterexamples -/

section PullbackCounterexamples

private lemma span_int_ne_top {n : ℤ} (hn : n = 2 ∨ n = 4) :
    Submodule.span ℤ {n} ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℤ) ∈ Submodule.span ℤ {n} := htop.symm ▸ mem_top
  rw [Submodule.mem_span_singleton] at h1
  obtain ⟨k, hk⟩ := h1
  rw [smul_eq_mul] at hk
  rcases hn with rfl | rfl <;> omega

/-- **Counterexample to unguarded Proposition 2.24(2)**: for the surjective quotient map
$\phi : \mathbb{Z} \twoheadrightarrow \mathbb{Z}/4\mathbb{Z}$,
$D = \mathrm{properClass}(\mathbb{Z})$, and
$D' = \mathrm{maximalClass}(\mathbb{Z}/4\mathbb{Z})$, $\phi$ satisfies the contraction
property while $\mathrm{range}(\phi_!) \neq \mathcal{C}(\ker \phi)$. -/
theorem not_range_pullbackMap_eq_subbasisClosed_ker_int_zmod4 :
    let fourZ : Submodule ℤ ℤ := Submodule.span ℤ {(4 : ℤ)}
    let φ : ℤ →ₗ[ℤ] (ℤ ⧸ fourZ) := fourZ.mkQ
    let D := properClass ℤ ℤ
    let D' := maximalClass ℤ (ℤ ⧸ fourZ)
    ∃ hφ : HasContractionProperty D D' φ,
      Set.range (pullbackMap D D' φ hφ) ≠
        StructureSpace.subbasisClosed D (LinearMap.ker φ) := by
  intro fourZ φ D D'
  have hφ : HasContractionProperty D D' φ := fun L' hL' ↦
    (mem_properClass_comap_mkQ_iff (N := fourZ)).mpr (maximalClass_subset_properClass hL')
  refine ⟨hφ, fun heq ↦ ?_⟩
  have h4ne : fourZ ≠ ⊤ := span_int_ne_top (Or.inr rfl)
  have hker : LinearMap.ker φ = fourZ := Submodule.ker_mkQ fourZ
  have hmem : (⟨fourZ, h4ne⟩ : StructureSpace D) ∈
      StructureSpace.subbasisClosed D (LinearMap.ker φ) := by
    rw [hker]
    exact (le_rfl : fourZ ≤ fourZ)
  rw [← heq] at hmem
  obtain ⟨L', hL'⟩ := hmem
  have hcomap : L'.val.comap φ = fourZ := congrArg StructureSpace.val hL'
  have hL'bot : L'.val = ⊥ := by
    rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective fourZ) L'.val, hcomap]
    ext y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective fourZ y
    simp only [Submodule.mem_map, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_bot]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦
        (Submodule.Quotient.mk_eq_zero fourZ).mp
          (hzx.symm.trans ((Submodule.Quotient.mk_eq_zero fourZ).mpr hz)),
      fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hbot_max : IsCoatom (⊥ : Submodule ℤ (ℤ ⧸ fourZ)) := hL'bot ▸ L'.property
  let twoQ : Submodule ℤ (ℤ ⧸ fourZ) := Submodule.span ℤ {fourZ.mkQ (2 : ℤ)}
  have hbot_lt_twoQ : (⊥ : Submodule ℤ (ℤ ⧸ fourZ)) < twoQ := by
    refine lt_of_le_of_ne bot_le fun h0 ↦ ?_
    have h2 : fourZ.mkQ (2 : ℤ) ∈ (⊥ : Submodule ℤ (ℤ ⧸ fourZ)) :=
      h0 ▸ Submodule.mem_span_singleton_self _
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton] at h2
    obtain ⟨k, hk⟩ := h2
    rw [smul_eq_mul] at hk
    omega
  have htwoQ_top : twoQ = ⊤ := hbot_max.2 twoQ hbot_lt_twoQ
  have h1 : fourZ.mkQ (1 : ℤ) ∈ twoQ := htwoQ_top.symm ▸ mem_top
  rw [Submodule.mem_span_singleton] at h1
  obtain ⟨k, hk⟩ := h1
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hk
  obtain ⟨m, hm⟩ := hk
  simp only [smul_eq_mul] at hm
  omega

/-- **Counterexample to unguarded Proposition 2.24(3)**: for $\phi = \mathrm{id}_{\mathbb{Z}}$,
$D = \mathrm{properClass}(\mathbb{Z})$, and $D' = \{2\mathbb{Z}\}$, $\ker \phi = 0 \le
\bigcap_{L \in D} L$, yet $\phi_!(D') = \{2\mathbb{Z}\}$ is not dense in
$\mathcal{D}(\mathbb{Z})$. -/
theorem not_denseRange_pullbackMap_int :
    let twoZ : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
    let φ : ℤ →ₗ[ℤ] ℤ := LinearMap.id
    let D := properClass ℤ ℤ
    let D' : Set (Submodule ℤ ℤ) := {twoZ}
    ∃ hφ : HasContractionProperty D D' φ,
      LinearMap.ker φ ≤ sInf D ∧ ¬ DenseRange (pullbackMap D D' φ hφ) := by
  intro twoZ φ D D'
  have hφ : HasContractionProperty D D' φ := by
    rintro L' rfl
    exact span_int_ne_top (Or.inl rfl)
  refine ⟨hφ, by simp [φ], fun hdense ↦ ?_⟩
  have hsub : Set.range (pullbackMap D D' φ hφ) ⊆ StructureSpace.subbasisClosed D twoZ := by
    rintro _ ⟨⟨L', rfl⟩, rfl⟩
    exact (le_rfl : twoZ ≤ twoZ)
  have hcl : closure (Set.range (pullbackMap D D' φ hφ)) ⊆
      StructureSpace.subbasisClosed D twoZ :=
    (StructureSpace.isClosed_subbasisClosed twoZ).closure_subset_iff.mpr hsub
  rw [hdense.closure_range] at hcl
  have hbot : (⟨⊥, bot_ne_top⟩ : StructureSpace D) ∈ StructureSpace.subbasisClosed D twoZ :=
    hcl trivial
  have h2 : (2 : ℤ) ∈ (⊥ : Submodule ℤ ℤ) := hbot (Submodule.mem_span_singleton_self (2 : ℤ))
  simp at h2

end PullbackCounterexamples

/-! ### 7. Top-module intersection remark (`main.tex:136`) -/

section TopModuleCounterexample

private lemma span_two_int_ne_top : Ideal.span {(2 : ℤ)} ≠ ⊤ :=
  span_int_ne_top (Or.inl rfl)

private lemma one_mk_zmod2_ne_zero :
    (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (1 : ℤ)) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem] at h
  exact span_two_int_ne_top (Ideal.eq_top_iff_one _ |>.mpr h)

private lemma zmod2_elem_eq_zero_or_one (x : ℤ ⧸ Ideal.span {(2 : ℤ)}) :
    x = 0 ∨ x = Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (1 : ℤ) := by
  obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨k / 2, by omega⟩
  · right
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-(k / 2), by omega⟩

private lemma zmod2_rat_prod_isPrime_P1 :
    let twoZ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    ((⊤ : Submodule ℤ (ℤ ⧸ twoZ)).prod (⊥ : Submodule ℤ ℚ)).IsPrime := by
  intro twoZ
  refine Submodule.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {r m} hrm ↦ ?_⟩
  · have hmem : ((0 : ℤ ⧸ twoZ), (1 : ℚ)) ∈
        (⊤ : Submodule ℤ (ℤ ⧸ twoZ)).prod (⊥ : Submodule ℤ ℚ) := htop.symm ▸ mem_top
    simp at hmem
  · have h2 : (r : ℚ) * m.2 = 0 := by
      simpa [zsmul_eq_mul] using (Submodule.mem_prod.mp hrm).2
    rcases mul_eq_zero.mp h2 with hr | hm2
    · have hr0 : r = 0 := Int.cast_eq_zero.mp hr
      subst hr0
      right
      rw [Submodule.mem_colon_univ_iff]
      intro x
      simp
    · left
      exact Submodule.mem_prod.mpr ⟨trivial, by simpa using hm2⟩

private lemma zmod2_rat_prod_isPrime_P2 :
    let twoZ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    ((⊥ : Submodule ℤ (ℤ ⧸ twoZ)).prod (⊤ : Submodule ℤ ℚ)).IsPrime := by
  intro twoZ
  refine Submodule.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {r m} hrm ↦ ?_⟩
  · have hmem : (Ideal.Quotient.mk twoZ (1 : ℤ), (0 : ℚ)) ∈
        (⊥ : Submodule ℤ (ℤ ⧸ twoZ)).prod (⊤ : Submodule ℤ ℚ) := htop.symm ▸ mem_top
    simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true] at hmem
    exact one_mk_zmod2_ne_zero hmem
  · simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true,
      Prod.smul_fst] at hrm ⊢
    rcases zmod2_elem_eq_zero_or_one m.1 with hm0 | hm1
    · exact Or.inl hm0
    · right
      rw [Submodule.mem_colon_univ_iff]
      intro x
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true,
        Prod.smul_fst]
      rcases zmod2_elem_eq_zero_or_one x.1 with hx0 | hx1
      · simp [hx0]
      · rw [hm1] at hrm
        rw [hx1, hrm]

private lemma zmod2_rat_prod_mem_primeClass_eq {P : Submodule ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) × ℚ)}
    (hP : P ∈ primeClass ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) × ℚ)) :
    P = (⊤ : Submodule ℤ _).prod (⊥ : Submodule ℤ ℚ) ∨
      P = (⊥ : Submodule ℤ _).prod (⊤ : Submodule ℤ ℚ) := by
  let twoZ : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let oneZ : ℤ ⧸ twoZ := Ideal.Quotient.mk twoZ (1 : ℤ)
  by_cases hbot : P.colon Set.univ = ⊥
  · left
    have h2zero : (2 : ℤ) • (oneZ, (0 : ℚ)) = (0 : (ℤ ⧸ twoZ) × ℚ) := by
      ext
      · change Ideal.Quotient.mk twoZ ((2 : ℤ) * 1) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, mul_one]
        exact Ideal.subset_span rfl
      · simp
    have h2_not_colon : (2 : ℤ) ∉ P.colon Set.univ := by
      rw [hbot]
      simp
    have h10 : (oneZ, (0 : ℚ)) ∈ P :=
      (hP.mem_or_mem (h2zero ▸ P.zero_mem)).resolve_right h2_not_colon
    refine le_antisymm ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
      by_contra hy0
      have h0y : ((0 : ℤ ⧸ twoZ), y) ∈ P := by
        rcases zmod2_elem_eq_zero_or_one x with hx | hx
        · exact hx ▸ hxy
        · have hsub := P.sub_mem hxy h10
          rw [hx] at hsub
          simpa [oneZ, twoZ] using hsub
      have hrat : ∀ q : ℚ, ((0 : ℤ ⧸ twoZ), q) ∈ P := fun q ↦ by
        obtain ⟨a, b, hb, hab⟩ : ∃ a b : ℤ, b ≠ 0 ∧ (b : ℚ) * q = (a : ℚ) * y :=
          ⟨(q / y).num, (q / y).den, Int.natCast_ne_zero.mpr (q / y).den_nz, by
            calc ((q / y).den : ℚ) * q
                = ((q / y).den : ℚ) * ((q / y) * y) := by rw [div_mul_cancel₀ _ hy0]
              _ = ((q / y) * ((q / y).den : ℚ)) * y := by ring
              _ = ((q / y).num : ℚ) * y := by rw [Rat.mul_den_eq_num]⟩
        have hsm : b • ((0 : ℤ ⧸ twoZ), q) = a • ((0 : ℤ ⧸ twoZ), y) := by
          ext
          · simp
          · simp [zsmul_eq_mul, hab]
        have hbmem : b • ((0 : ℤ ⧸ twoZ), q) ∈ P := hsm ▸ P.smul_mem a h0y
        have hb_not : b ∉ P.colon Set.univ := by
          rw [hbot]
          simpa using hb
        exact (hP.mem_or_mem hbmem).resolve_right hb_not
      apply hP.ne_top
      rw [eq_top_iff]
      rintro ⟨u, v⟩ _
      have hu0 : (u, (0 : ℚ)) ∈ P := by
        rcases zmod2_elem_eq_zero_or_one u with hu | hu
        · exact hu ▸ P.zero_mem
        · exact hu ▸ h10
      simpa using P.add_mem hu0 (hrat v)
    · rintro ⟨x, y⟩ hmem
      have hy : y = 0 := (Submodule.mem_bot ℤ).mp (Submodule.mem_prod.mp hmem).2
      subst hy
      rcases zmod2_elem_eq_zero_or_one x with hx | hx
      · exact hx ▸ P.zero_mem
      · exact hx ▸ h10
  · right
    obtain ⟨n, hnP, hn0⟩ : ∃ n ∈ P.colon Set.univ, n ≠ 0 := by
      rw [eq_bot_iff, IsConcreteLE.not_le_iff_exists] at hbot
      obtain ⟨n, hnP, hn0⟩ := hbot
      exact ⟨n, hnP, by simpa using hn0⟩
    have h0q : ∀ q : ℚ, ((0 : ℤ ⧸ twoZ), q) ∈ P := fun q ↦ by
      have hmul : n • ((0 : ℤ ⧸ twoZ), (n : ℚ)⁻¹ * q) = ((0 : ℤ ⧸ twoZ), q) := by
        ext
        · simp
        · simp [zsmul_eq_mul, hn0]
      exact hmul ▸ Submodule.mem_colon_univ_iff.mp hnP _
    have h10_not : (oneZ, (0 : ℚ)) ∉ P := by
      intro h10
      apply hP.ne_top
      rw [eq_top_iff]
      rintro ⟨u, v⟩ _
      have hu0 : (u, (0 : ℚ)) ∈ P := by
        rcases zmod2_elem_eq_zero_or_one u with hu | hu
        · exact hu ▸ P.zero_mem
        · exact hu ▸ h10
      simpa using P.add_mem hu0 (h0q v)
    refine le_antisymm ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true]
      rcases zmod2_elem_eq_zero_or_one x with hx | hx
      · exact hx
      · have hsub := P.sub_mem hxy (h0q y)
        rw [hx] at hsub
        exact absurd (by simpa [oneZ, twoZ] using hsub) h10_not
    · rintro ⟨x, y⟩ hmem
      have hx : x = 0 := (Submodule.mem_bot ℤ).mp (Submodule.mem_prod.mp hmem).1
      subst hx
      exact h0q y

/-- **Counterexample to unguarded top-module intersection equality (`main.tex:136`)**: for the top
$\mathbb{Z}$-module $M = (\mathbb{Z}/2\mathbb{Z}) \times \mathbb{Q}$ (`IsTopModule ℤ M`), the
submodules $N = \langle(1, 1)\rangle$ and $N' = \langle(1, 2)\rangle$ satisfy
$\mathcal{C}(N) \cup \mathcal{C}(N') = \emptyset$, whereas $P_2 = \{0\} \times \mathbb{Q} \in
\mathcal{C}(N \sqcap N')$ (indeed $\mathcal{C}(N \sqcap N') = \{P_2\}$), so
$\mathcal{C}(N) \cup \mathcal{C}(N') \neq \mathcal{C}(N \sqcap N')$. -/
theorem not_subbasisClosed_union_eq_inf_topModule :
    let twoZ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let M := (ℤ ⧸ twoZ) × ℚ
    let N : Submodule ℤ M :=
      Submodule.span ℤ {(Ideal.Quotient.mk twoZ (1 : ℤ), (1 : ℚ))}
    let N' : Submodule ℤ M :=
      Submodule.span ℤ {(Ideal.Quotient.mk twoZ (1 : ℤ), (2 : ℚ))}
    IsTopModule ℤ M ∧
      StructureSpace.subbasisClosed (primeClass ℤ M) N ∪
          StructureSpace.subbasisClosed (primeClass ℤ M) N' ≠
        StructureSpace.subbasisClosed (primeClass ℤ M) (N ⊓ N') := by
  intro twoZ M N N'
  let P₁ : Submodule ℤ M := (⊤ : Submodule ℤ (ℤ ⧸ twoZ)).prod (⊥ : Submodule ℤ ℚ)
  let P₂ : Submodule ℤ M := (⊥ : Submodule ℤ (ℤ ⧸ twoZ)).prod (⊤ : Submodule ℤ ℚ)
  have hP₁ : P₁ ∈ primeClass ℤ M := zmod2_rat_prod_isPrime_P1
  have hP₂ : P₂ ∈ primeClass ℤ M := zmod2_rat_prod_isPrime_P2
  have htop : IsTopModule ℤ M := by
    intro A B
    let S := StructureSpace.subbasisClosed (primeClass ℤ M) A ∪
      StructureSpace.subbasisClosed (primeClass ℤ M) B
    have hcases : (⟨P₁, hP₁⟩ ∈ S ∧ ⟨P₂, hP₂⟩ ∈ S) ∨
        (⟨P₁, hP₁⟩ ∈ S ∧ ⟨P₂, hP₂⟩ ∉ S) ∨
        (⟨P₁, hP₁⟩ ∉ S ∧ ⟨P₂, hP₂⟩ ∈ S) ∨
        (⟨P₁, hP₁⟩ ∉ S ∧ ⟨P₂, hP₂⟩ ∉ S) := by tauto
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨⊥, Set.ext fun P ↦ ?_⟩
      simp only [StructureSpace.mem_subbasisClosed_iff, bot_le, iff_true]
      rcases zmod2_rat_prod_mem_primeClass_eq P.property with h | h
      · exact (StructureSpace.ext (show P.val =
          (⟨P₁, hP₁⟩ : StructureSpace (primeClass ℤ M)).val from h)) ▸ h1
      · exact (StructureSpace.ext (show P.val =
          (⟨P₂, hP₂⟩ : StructureSpace (primeClass ℤ M)).val from h)) ▸ h2
    · refine ⟨P₁, Set.ext fun P ↦ ?_⟩
      simp only [StructureSpace.mem_subbasisClosed_iff]
      rcases zmod2_rat_prod_mem_primeClass_eq P.property with h | h
      · have heq : P = ⟨P₁, hP₁⟩ := StructureSpace.ext h
        subst heq
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ h1⟩
      · have heq : P = ⟨P₂, hP₂⟩ := StructureSpace.ext h
        subst heq
        refine ⟨fun hmem ↦ absurd hmem h2, fun hle ↦ ?_⟩
        have h10 : (Ideal.Quotient.mk twoZ (1 : ℤ), (0 : ℚ)) ∈ P₁ :=
          Submodule.mem_prod.mpr ⟨trivial, rfl⟩
        exact absurd ((Submodule.mem_bot ℤ).mp (Submodule.mem_prod.mp (hle h10)).1)
          one_mk_zmod2_ne_zero
    · refine ⟨P₂, Set.ext fun P ↦ ?_⟩
      simp only [StructureSpace.mem_subbasisClosed_iff]
      rcases zmod2_rat_prod_mem_primeClass_eq P.property with h | h
      · have heq : P = ⟨P₁, hP₁⟩ := StructureSpace.ext h
        subst heq
        refine ⟨fun hmem ↦ absurd hmem h1, fun hle ↦ ?_⟩
        have h01 : ((0 : ℤ ⧸ twoZ), (1 : ℚ)) ∈ P₂ :=
          Submodule.mem_prod.mpr ⟨rfl, trivial⟩
        exact absurd ((Submodule.mem_bot ℤ).mp (Submodule.mem_prod.mp (hle h01)).2) one_ne_zero
      · have heq : P = ⟨P₂, hP₂⟩ := StructureSpace.ext h
        subst heq
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ h2⟩
    · refine ⟨⊤, Set.ext fun P ↦ ?_⟩
      simp only [StructureSpace.mem_subbasisClosed_iff, top_le_iff]
      rcases zmod2_rat_prod_mem_primeClass_eq P.property with h | h
      · have heq : P = ⟨P₁, hP₁⟩ := StructureSpace.ext h
        subst heq
        exact ⟨fun hmem ↦ absurd hmem h1, fun htopP ↦ absurd htopP hP₁.ne_top⟩
      · have heq : P = ⟨P₂, hP₂⟩ := StructureSpace.ext h
        subst heq
        exact ⟨fun hmem ↦ absurd hmem h2, fun htopP ↦ absurd htopP hP₂.ne_top⟩
  refine ⟨htop, fun heq ↦ ?_⟩
  have hinf_le : N ⊓ N' ≤ P₂ := by
    rintro ⟨x, y⟩ ⟨hxN, hxN'⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxN
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxN'
    have hy : (a : ℚ) = 2 * (b : ℚ) := by
      have ha2 : (a : ℚ) = y := by
        have h := congrArg Prod.snd ha
        rw [Prod.smul_snd, zsmul_eq_mul, mul_one] at h
        exact h
      have hb2 : (b : ℚ) * 2 = y := by
        have h := congrArg Prod.snd hb
        rw [Prod.smul_snd, zsmul_eq_mul] at h
        exact h
      linarith
    have hab : a = 2 * b := Int.cast_injective (α := ℚ) (by push_cast; exact hy)
    have hx1 : x = a • Ideal.Quotient.mk twoZ (1 : ℤ) :=
      (congrArg Prod.fst ha).symm
    have hx0 : x = 0 := by
      rw [hx1, hab]
      change Ideal.Quotient.mk twoZ ((2 * b : ℤ) * 1) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨b, by ring⟩
    exact Submodule.mem_prod.mpr ⟨(Submodule.mem_bot ℤ).mpr hx0, trivial⟩
  have hP₂_mem : (⟨P₂, hP₂⟩ : StructureSpace (primeClass ℤ M)) ∈
      StructureSpace.subbasisClosed (primeClass ℤ M) (N ⊓ N') := hinf_le
  rw [← heq] at hP₂_mem
  rcases hP₂_mem with hNP₂ | hN'P₂
  · exact one_mk_zmod2_ne_zero
      ((Submodule.mem_bot ℤ).mp (Submodule.mem_prod.mp (hNP₂ (Submodule.subset_span rfl))).1)
  · exact one_mk_zmod2_ne_zero
      ((Submodule.mem_bot ℤ).mp (Submodule.mem_prod.mp (hN'P₂ (Submodule.subset_span rfl))).1)

end TopModuleCounterexample

/-! ### 8. Universally Quantified Refutations of Unguarded Source Statements -/

section UniversallyQuantifiedRefutations

private lemma twoZ_isCoatom_int : IsCoatom (Submodule.span ℤ {(2 : ℤ)}) := by
  let twoZ : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
  refine ⟨span_int_ne_top (Or.inl rfl), fun U hlt ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨u, huU, hu2⟩ := IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
  have hu_not_mem : u ∉ twoZ := hu2
  rw [Submodule.mem_span_singleton] at hu_not_mem
  have hq2 : (u / 2) • (2 : ℤ) ∈ twoZ :=
    Submodule.smul_mem twoZ (u / 2) (Submodule.mem_span_singleton_self (2 : ℤ))
  have hmod : u - (u / 2) • (2 : ℤ) = 1 := by
    rw [smul_eq_mul]
    have hdiv := Int.mul_ediv_add_emod u 2
    rcases Int.emod_two_eq_zero_or_one u with h0 | h1
    · exact absurd ⟨u / 2, by rw [smul_eq_mul]; omega⟩ hu_not_mem
    · omega
  have h1U : (1 : ℤ) ∈ U := hmod ▸ U.sub_mem huU (hlt.le hq2)
  have hx_eq : x = x • (1 : ℤ) := by simp
  rw [hx_eq]
  exact U.smul_mem x h1U

/-- Refutation of unguarded Theorem 2.2: finite generation of $M$ alone does not
guarantee that `StructureSpace D` is quasi-compact for every proper class $D$. -/
theorem not_forall_compactSpace_of_moduleFinite :
    ¬ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
      (D : Set (Submodule R M)), IsProperClass D → CompactSpace (StructureSpace D)) :=
  fun h ↦ not_compactSpace_fgProperClass_mvPolynomial_nat_rat
    (h InfPolyRing InfPolyRing (fgProperClass InfPolyRing InfPolyRing) isProperClass_fgProperClass)

/-- Refutation of unguarded Theorem 2.3: assuming $R$ is left-perfect and
$\mathrm{maximalClass}(M) \subseteq D$ does not guarantee that `StructureSpace D` is quasi-compact
when $M$ is not finitely generated. -/
theorem not_forall_compactSpace_of_isLeftPerfect :
    ¬ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
      Ring.IsLeftPerfect R →
      ∀ (D : Set (Submodule R M)), IsProperClass D → maximalClass R M ⊆ D →
        CompactSpace (StructureSpace D)) := by
  intro h
  have hQ : Ring.IsLeftPerfect ℚ := Ring.IsLeftPerfect.of_isLocalRing_of_isTNilpotent
    ((IsLocalRing.maximalIdeal_eq_bot (R := ℚ)).symm ▸ Ideal.isTNilpotent_bot)
  exact not_compactSpace_properClass_finsupp_nat_rat
    (h ℚ InfRatVec hQ (properClass ℚ InfRatVec) isProperClass_properClass
      maximalClass_subset_properClass)

/-- Refutation of unguarded Theorem 2.11: `StructureSpace D` can be $T_1$ without
$D \subseteq \mathrm{maximalClass}(M)$. -/
theorem not_forall_t1Space_iff_subset_maximalClass :
    ¬ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
      (D : Set (Submodule R M)), IsProperClass D →
        (T1Space (StructureSpace D) ↔ D ⊆ maximalClass R M)) := by
  intro h
  obtain ⟨ht1, hnot⟩ := t1Space_and_not_subset_maximalClass_minPrimeClass_int
  exact hnot ((h ℤ ℤ (minPrimeClass ℤ ℤ) isProperClass_minPrimeClass).mp ht1)

/-- Refutation of unguarded Corollary 2.12: a Noetherian module can admit a discrete structure
space `StructureSpace D` (e.g. $D = \mathrm{minPrimeClass}(\mathbb{Z})$) without being Artinian. -/
theorem not_forall_isArtinian_of_isNoetherian_of_discreteTopology :
    ¬ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
      (D : Set (Submodule R M)), IsProperClass D → DiscreteTopology (StructureSpace D) →
        IsArtinian R M) := by
  intro h
  obtain ⟨hdisc, hnot⟩ := discreteTopology_minPrimeClass_int_and_not_isArtinian_int
  exact hnot (h ℤ ℤ (minPrimeClass ℤ ℤ) isProperClass_minPrimeClass hdisc)

/-- Refutation of unguarded Corollary 2.15(3) under the literal "minimal and prime" wording of
Definition 1.1 bullet 11 (`minimalAndPrimeClass`). -/
theorem not_forall_quasiSober_minimalAndPrimeClass :
    ¬ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
      QuasiSober (StructureSpace (minimalAndPrimeClass R M))) :=
  fun h ↦ not_quasiSober_minimalAndPrimeClass_rat_prod (h ℚ (ℚ × ℚ))

/-- Refutation of unguarded Theorem 2.17: `StructureSpace (properClass R M)` need
not be spectral when $M$ is not finitely generated. -/
theorem not_forall_spectralSpace_properClass :
    ¬ (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
      SpectralSpace (StructureSpace (properClass R M))) :=
  fun h ↦ not_spectralSpace_properClass_finsupp_nat_rat (h ℚ InfRatVec)

/-- Refutation of unguarded Proposition 2.24(2): surjectivity and the contraction
property do not imply $\mathcal{D}(M') \simeq_t \mathcal{C}(\ker \phi)$ without the pushforward
condition on $D$. -/
theorem not_forall_homeomorph_subbasisClosed_ker_of_surjective :
    ¬ (∀ (R M M' : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [AddCommGroup M'] [Module R M']
      (D : Set (Submodule R M)) (D' : Set (Submodule R M')),
      IsProperClass D → IsProperClass D' → D'.Nonempty →
      ∀ (φ : M →ₗ[R] M') (_hφ : HasContractionProperty D D' φ),
        Function.Surjective φ →
        Nonempty (StructureSpace D' ≃ₜ StructureSpace.subbasisClosed D (LinearMap.ker φ))) := by
  intro h
  let fourZ : Submodule ℤ ℤ := Submodule.span ℤ {(4 : ℤ)}
  let twoZ : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
  let φ : ℤ →ₗ[ℤ] (ℤ ⧸ fourZ) := fourZ.mkQ
  let D := properClass ℤ ℤ
  let D' := maximalClass ℤ (ℤ ⧸ fourZ)
  have h42 : fourZ ≤ twoZ := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have hmem : (2 : ℤ) • (2 : ℤ) ∈ twoZ := Submodule.smul_mem twoZ _ (mem_span_singleton_self 2)
    simpa [smul_eq_mul] using hmem
  have htwoQ_max : twoZ.map φ ∈ D' := (mem_maximalClass_map_mkQ_iff h42).mpr twoZ_isCoatom_int
  have hφ : HasContractionProperty D D' φ := fun L' hL' ↦
    (mem_properClass_comap_mkQ_iff (N := fourZ)).mpr (maximalClass_subset_properClass hL')
  obtain ⟨e⟩ := h ℤ ℤ (ℤ ⧸ fourZ) D D' isProperClass_properClass isProperClass_maximalClass
    ⟨twoZ.map φ, htwoQ_max⟩ φ hφ (Submodule.mkQ_surjective fourZ)
  have hsubD' : Subsingleton (StructureSpace D') := by
    refine ⟨fun L₁' L₂' ↦ StructureSpace.ext ?_⟩
    have hunique : ∀ L' ∈ D', L' = twoZ.map φ := by
      intro L' hL'
      have hmax : L'.comap φ ∈ maximalClass ℤ ℤ :=
        (mem_maximalClass_comap_mkQ_iff (N := fourZ)).mpr hL'
      have h4mem : (4 : ℤ) ∈ L'.comap φ :=
        (le_comap_mkQ fourZ L') (Submodule.mem_span_singleton_self 4)
      have h22 : (2 : ℤ) • (2 : ℤ) ∈ L'.comap φ := by simpa [smul_eq_mul] using h4mem
      have h2mem : (2 : ℤ) ∈ L'.comap φ := ((isPrime_iff.mp (IsPrime.of_isCoatom hmax)).2 h22).elim
        id fun h2c ↦ by simpa using mem_colon_univ_iff.mp h2c 1
      have heq : L'.comap φ = twoZ := ((lt_or_eq_of_le (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr h2mem))).resolve_left
        fun hlt ↦ hmax.1 (twoZ_isCoatom_int.2 _ hlt)).symm
      rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective fourZ) L', heq]
    exact (hunique L₁'.val L₁'.property).trans (hunique L₂'.val L₂'.property).symm
  have hker4 : LinearMap.ker φ ≤ fourZ := fun x hx ↦ by simpa [φ] using hx
  let x₁ : StructureSpace.subbasisClosed D (LinearMap.ker φ) :=
    ⟨⟨fourZ, span_int_ne_top (Or.inr rfl)⟩, hker4⟩
  let x₂ : StructureSpace.subbasisClosed D (LinearMap.ker φ) :=
    ⟨⟨twoZ, twoZ_isCoatom_int.1⟩, hker4.trans h42⟩
  have hval : fourZ = twoZ :=
    congrArg (fun x ↦ x.1.val) (e.symm.injective (Subsingleton.elim (e.symm x₁) (e.symm x₂)))
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    (show (2 : ℤ) ∈ fourZ from hval ▸ Submodule.mem_span_singleton_self (2 : ℤ))
  rw [smul_eq_mul] at hk
  omega

/-- Refutation of unguarded Proposition 2.24(3): $\ker \phi \le
\bigcap_{L \in D} L$ does not imply density of $\mathrm{range}(\phi_!)$ when $0 \notin D'$. -/
theorem not_forall_denseRange_pullbackMap_iff :
    ¬ (∀ (R M M' : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [AddCommGroup M'] [Module R M']
      (D : Set (Submodule R M)) (D' : Set (Submodule R M')),
      IsProperClass D → IsProperClass D' → D'.Nonempty →
      ∀ (φ : M →ₗ[R] M') (hφ : HasContractionProperty D D' φ),
        (DenseRange (pullbackMap D D' φ hφ) ↔ LinearMap.ker φ ≤ sInf D)) := by
  intro h
  let twoZ : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
  let D := properClass ℤ ℤ
  let D' : Set (Submodule ℤ ℤ) := {twoZ}
  have hD' : IsProperClass D' := fun htop ↦ span_int_ne_top (Or.inl rfl) (htop : ⊤ = twoZ).symm
  obtain ⟨hφ, hle, hnot⟩ := not_denseRange_pullbackMap_int
  exact hnot ((h ℤ ℤ ℤ D D' isProperClass_properClass hD' ⟨twoZ, rfl⟩ LinearMap.id hφ).mpr hle)

end UniversallyQuantifiedRefutations

/-! ### 9. Non-Vacuity Witnesses for Repaired Hypotheses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for repaired Theorem 2.2
(`compactSpace_of_moduleFinite_of_maximalClass_subset`), Corollary 2.4, and Theorem 2.17
(`spectralSpace_properClass_of_moduleFinite`) on $\mathbb{Z}/4\mathbb{Z}$. -/
theorem nonvacuity_moduleFinite_zmod_four :
    let R := ZMod 4
    let M := ZMod 4
    let D := properClass R M
    Nontrivial M ∧ Module.Finite R M ∧ IsProperClass D ∧
      maximalClass R M ⊆ D ∧ D.Nonempty := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  exact ⟨this, inferInstance, isProperClass_properClass, maximalClass_subset_properClass,
    ⟨(⊥ : Submodule (ZMod 4) (ZMod 4)), bot_ne_top⟩⟩

/-- Non-vacuity witness for repaired Theorem 2.3
(`compactSpace_self_of_isLeftPerfect_of_maximalClass_subset` and
`compactSpace_of_isLeftPerfect_of_moduleFinite_of_maximalClass_subset`) on $\mathbb{Z}/4\mathbb{Z}$.
-/
theorem nonvacuity_isLeftPerfect_zmod_four :
    let R := ZMod 4
    let M := ZMod 4
    let D := properClass R M
    Nontrivial M ∧ Ring.IsLeftPerfect R ∧ Module.Finite R M ∧
      IsProperClass D ∧ maximalClass R M ⊆ D ∧ D.Nonempty := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  exact ⟨this, Ring.isLeftPerfect_zmod_four, inferInstance, isProperClass_properClass,
    maximalClass_subset_properClass, ⟨(⊥ : Submodule (ZMod 4) (ZMod 4)), bot_ne_top⟩⟩

/-- Non-vacuity witness for repaired Theorem 2.6, Corollary 2.7, Theorem 2.11, Corollary 2.12, and
Corollary 2.19 on the non-degenerate Noetherian $\mathbb{Z}$-modules $\mathbb{Z}$ and
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem nonvacuity_isNoetherian_int :
    let R := ℤ
    let M := ℤ
    let D := primeClass R M
    Nontrivial M ∧ IsNoetherian R M ∧ IsCoatomic (Submodule R M) ∧
      IsProperClass D ∧ maximalClass R M ⊆ D ∧ D.Nonempty ∧
      (let M' := ZMod 2
       Nontrivial M' ∧ IsNoetherian R M' ∧
         DiscreteTopology (StructureSpace (primeClass R M'))) := by
  refine ⟨inferInstance, inferInstance, inferInstance, isProperClass_primeClass,
    maximalClass_subset_primeClass, ⟨⊥, isPrime_bot_int⟩, ⟨⟨0, 1, by decide⟩⟩, inferInstance, ?_⟩
  have : Subsingleton (StructureSpace (primeClass ℤ (ZMod 2))) := ⟨fun P Q ↦ by
    have eq_bot : ∀ R' : StructureSpace (primeClass ℤ (ZMod 2)), R'.val = ⊥ := fun R' ↦
      eq_bot_iff.mpr fun x hx ↦ by
        fin_cases x
        · exact Submodule.zero_mem _
        · exact absurd (eq_top_iff.mpr fun y _ ↦ by
            fin_cases y <;> [exact R'.val.zero_mem; exact hx]) R'.property.ne_top
    exact StructureSpace.ext ((eq_bot P).trans (eq_bot Q).symm)⟩
  exact inferInstance

/-- Non-vacuity witness for repaired Proposition 2.24(2)
(`homeomorphSubbasisClosedKerOfSurjective`) and Proposition 2.24(3)
(`denseRange_pullbackMap_iff`) on $\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$. -/
theorem nonvacuity_surjective_mkQ_int_zmod2 :
    let twoZ : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
    let φ : ℤ →ₗ[ℤ] (ℤ ⧸ twoZ) := twoZ.mkQ
    let D := properClass ℤ ℤ
    let D' := maximalClass ℤ (ℤ ⧸ twoZ)
    Nontrivial ℤ ∧ Nontrivial (ℤ ⧸ twoZ) ∧ IsProperClass D ∧ IsProperClass D' ∧
      HasContractionProperty D D' φ ∧ Function.Surjective φ ∧
      (∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D') ∧
      (⊥ : Submodule ℤ (ℤ ⧸ twoZ)) ∈ D' := by
  intro twoZ φ D D'
  have hbot_max : (⊥ : Submodule ℤ (ℤ ⧸ twoZ)) ∈ D' :=
    (mem_maximalClass_comap_mkQ_iff (N := twoZ)).mp (by
      simpa [Submodule.comap_bot, Submodule.ker_mkQ] using twoZ_isCoatom_int)
  have hnt : Nontrivial (ℤ ⧸ twoZ) := Submodule.Quotient.nontrivial_iff.mpr twoZ_isCoatom_int.1
  have hφ : HasContractionProperty D D' φ := fun _ hL' ↦
    (mem_properClass_comap_mkQ_iff (N := twoZ)).mpr (maximalClass_subset_properClass hL')
  refine ⟨inferInstance, hnt, isProperClass_properClass, isProperClass_maximalClass,
    hφ, Submodule.mkQ_surjective twoZ, fun L hLD hker ↦ ?_, hbot_max⟩
  have h2L : twoZ ≤ L := by rwa [Submodule.ker_mkQ] at hker
  have hLeq : L = twoZ :=
    ((lt_or_eq_of_le h2L).resolve_left fun hlt ↦ hLD (twoZ_isCoatom_int.2 L hlt)).symm
  rw [hLeq]
  have hmap_bot : twoZ.map φ = ⊥ :=
    eq_bot_iff.mpr fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (Submodule.Quotient.mk_eq_zero twoZ).mpr hx
  rwa [hmap_bot]

/-- Non-vacuity witness for `IsTopModule` and `IsTopModuleFor` on the non-degenerate module
$\mathbb{Z}$ over $\mathbb{Z}$. -/
theorem nonvacuity_isTopModule_int : IsTopModule ℤ ℤ := by
  intro N N'
  refine ⟨N ⊓ N', Set.ext fun P ↦ ?_⟩
  simp only [Set.mem_union, StructureSpace.mem_subbasisClosed_iff]
  refine ⟨fun h ↦ h.elim (fun hNP ↦ inf_le_left.trans hNP) (fun hNP' ↦ inf_le_right.trans hNP'),
    fun hinf ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
  obtain ⟨y, hyN', hyP⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
  have hxy_inf : x • y ∈ N ⊓ N' :=
    ⟨by rw [smul_eq_mul, mul_comm, ← smul_eq_mul]; exact N.smul_mem y hxN, N'.smul_mem x hyN'⟩
  rcases P.property.mem_or_mem (hinf hxy_inf) with hyP' | hxcolon
  · exact hyP hyP'
  · exact hxP (by simpa using Submodule.mem_colon_univ_iff.mp hxcolon 1)

end NonVacuityWitnesses

end Papers.arxiv_2304_07692
