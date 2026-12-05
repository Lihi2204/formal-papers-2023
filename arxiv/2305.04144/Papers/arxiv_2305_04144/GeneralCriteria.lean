module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.OperatorCalculus

/-!
# General Separable-Kernel Covariance Criteria (Theorem 2 and Corollaries 1–4)

This module formalizes the two-set Fubini kernel-equivalence engine, Theorem 2
(`\label{thmBothIntOPGenSeptedKernels}`), Remark 2 (`\label{RemOpDefInSameIntervalGenSepKernels}`),
and Corollaries 1–4 (affine, commutativity, monomial, and orthogonality covariance relations)
from Section 3 (`\label{SecRepreBothLI}`) of Djinja, Silvestrov, and Tumwesigye
(`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».sum_range_natDegree_poly_eq`,
  `Papers.«arxiv-2305.04144».coeff_zero_sum_monomial`: polynomial-sum coefficient helpers for
  translating arbitrary `Polynomial.aeval` identities to explicit degree-$n$ representations.
* `Papers.«arxiv-2305.04144».thmBothIntOPGenSeptedKernels_aeval`,
  `Papers.«arxiv-2305.04144».thmBothIntOPGenSeptedKernels`,
  `Papers.«arxiv-2305.04144».thmBothIntOPGenSeptedKernels_aeval_sameDomain`,
  `Papers.«arxiv-2305.04144».thmBothIntOPGenSeptedKernels_sameDomain`: 1-index kernel criteria
  characterizing $A B = B F(A)$ on arbitrary measurable domains $G_A, G_B$ and on $G_A = G_B = G$
  (generalizing Theorem 2 to include possibly zero operators and arbitrary `Fintype` index sets).
* `Papers.«arxiv-2305.04144».corBothIntOPGenSeptedKernelsAffine`,
  `Papers.«arxiv-2305.04144».corBothIntOPGenSeptedKernelsAffine_sameDomain`: affine covariance
  $A B = \delta_0 B + \delta_1 B A$.
* `Papers.«arxiv-2305.04144».corthmBothIntOpGensepKernellsCommutativityOnly`,
  `Papers.«arxiv-2305.04144».corthmBothIntOpGensepKernellsCommutativityOnly_sameDomain`:
  commutativity $A B = B A$.
* `Papers.«arxiv-2305.04144».corDiedroRelBothIntOPGenSeptedKernels`,
  `Papers.«arxiv-2305.04144».corDiedroRelBothIntOPGenSeptedKernels_sameDomain`: monomial covariance
  $A B = \delta B A^{d + 1}$ ($d \ge 0$, matching $A B = \delta B A^d$ for positive integers).
* `Papers.«arxiv-2305.04144».corDiedroRelBothIntOPGenSeptedKernelsOrtogonality`: orthogonality
  vanishing $A B = \delta B A^d = 0$.

## Source correspondence

* Section 3 (`\label{thmBothIntOPGenSeptedKernels}`): `thmBothIntOPGenSeptedKernels_aeval`,
  `thmBothIntOPGenSeptedKernels`.
* Section 3 (`\label{RemOpDefInSameIntervalGenSepKernels}`):
  `thmBothIntOPGenSeptedKernels_sameDomain`.
* Section 3 (unlabelled affine corollary): `corBothIntOPGenSeptedKernelsAffine`.
* Section 3 (`\label{CorthmBothIntOpGensepKernellsCommutativityOnly}`):
  `corthmBothIntOpGensepKernellsCommutativityOnly`.
* Section 3 (`\label{corDiedroRelBothIntOPGenSeptedKernels}`):
  `corDiedroRelBothIntOPGenSeptedKernels`.
* Section 3 (`\label{corDiedroRelBothIntOPGenSeptedKernelsOrtogonality}`):
  `corDiedroRelBothIntOPGenSeptedKernelsOrtogonality`.

## Formalization notes

All results in this module match the source statements, and Theorem 2 and Corollaries 1–4 are
stated without unnecessary nonzero hypotheses on $A, B$.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

section Helpers

private theorem aestronglyMeasurable_prod_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ ν : Measure X}
    {f g : ι → X → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : ∀ i, AEStronglyMeasurable (g i) ν) :
    AEStronglyMeasurable (fun p : X × X ↦ ∑ i : ι, f i p.1 * g i p.2) (μ.prod ν) := by
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have h1 : AEStronglyMeasurable (fun p : X × X ↦ f i p.1) (μ.prod ν) :=
    (hf i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : AEStronglyMeasurable (fun p : X × X ↦ g i p.2) (μ.prod ν) :=
    (hg i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (h1.mul h2).congr (Filter.Eventually.of_forall fun p ↦ Pi.mul_apply _ _ p)

private theorem ae_prod_restrict_sdiff_self {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : Set X) (P : X × X → Prop) :
    ∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G \ G))), P p := by
  simp [Filter.Eventually]

/-- Reindexing helper reducing a polynomial `∑ m ∈ range (n + 1), monomial m (δ m)` positive
degree coefficient sum to `Finset.range n`. -/
theorem sum_range_natDegree_poly_eq (n : ℕ) (δ term : ℕ → ℝ) :
    (∑ j ∈ Finset.range
        (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).natDegree,
      (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).coeff (j + 1) * term j) =
      ∑ j ∈ Finset.range n, δ (j + 1) * term j := by
  set F : ℝ[X] := ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)
  have hdeg : F.natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le (Finset.range (n + 1))
      (fun m ↦ Polynomial.monomial m (δ m)) fun m hm ↦
        (Polynomial.natDegree_monomial_le (δ m)).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [Finset.sum_subset (Finset.range_mono hdeg)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : j + 1 ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj))
    have hc : F.coeff (j + 1) = δ (j + 1) := by
      dsimp only [F]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single (j + 1)]
      · exact Finsupp.single_eq_same
      · intro m _ hm
        exact Finsupp.single_eq_of_ne hm.symm
      · intro hnot
        exact False.elim (hnot hj1)
    rw [hc]
  · intro j _ hjF
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (not_lt.mp (Finset.mem_range.not.mp hjF))), zero_mul]

/-- Constant coefficient of `∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)`. -/
theorem coeff_zero_sum_monomial (n : ℕ) (δ : ℕ → ℝ) :
    (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).coeff 0 = δ 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single 0]
  · exact Finsupp.single_eq_same
  · intro m _ hm
    exact Finsupp.single_eq_of_ne hm.symm
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private theorem sepIntOp_comp_eq_comp_aeval_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ)
    (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ)
    (heB : ∀ k, MemLp (eB k) q (μ.restrict G_B)) (F : ℝ[X]) :
    (sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB =
      sepIntOp G_B hbB heB ∘L Polynomial.aeval (sepIntOp G_A haA hcA) F) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        -(∑ k : ιB, F.coeff 0 * bB k p.1 * eB k p.2) +
          (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G_A (bB k) (cA m) * eB k p.2) =
        ∑ k : ιB, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA,
          F.coeff (j + 1) * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) p.2) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA,
          F.coeff (j + 1) * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ k : ιB, F.coeff 0 * bB k p.1 * eB k p.2) =
          (∑ k : ιB, ∑ m : ιA,
            pairingQ μ G_A (bB k) (cA m) * aA m p.1 * eB k p.2)) := by
  classical
  let coeffL : X → ιB → ℝ := fun t k ↦
    -(F.coeff 0 * bB k t) + ∑ m : ιA, aA m t * pairingQ μ G_A (bB k) (cA m)
  let coeffR : X → ιA → ℝ := fun t i ↦
    ∑ k : ιB, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA,
      if idx (Fin.last j) = i then
        F.coeff (j + 1) * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
          iterGamma μ G_A aA cA j idx
      else 0
  let lhsK : X → X → ℝ := fun t s ↦ ∑ k : ιB, coeffL t k * eB k s
  let rhsK : X → X → ℝ := fun t s ↦ ∑ i : ιA, coeffR t i * cA i s
  have hlhs_eq : ∀ t s, lhsK t s =
      -(∑ k : ιB, F.coeff 0 * bB k t * eB k s) +
        (∑ k : ιB, ∑ m : ιA, aA m t * pairingQ μ G_A (bB k) (cA m) * eB k s) := fun t s ↦ by
    simp only [lhsK, coeffL, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_mul, mul_assoc]
  have hrhs_eq : ∀ t s, rhsK t s =
      ∑ k : ιB, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA,
        F.coeff (j + 1) * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
          iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s := fun t s ↦ by
    simp only [rhsK, coeffR, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun idx _ ↦ by simp
  have hop_iff : (sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB =
      sepIntOp G_B hbB heB ∘L Polynomial.aeval (sepIntOp G_A haA hcA) F) ↔
      ∀ u : Lp ℝ p μ, ∀ᵐ t ∂μ, pairingQ μ G_B (lhsK t) u = pairingQ μ G_A (rhsK t) u := by
    rw [ContinuousLinearMap.ext_iff]; refine forall_congr' fun u ↦ ?_; rw [Lp.ext_iff]
    have hsub : ∀ᵐ t ∂μ,
        ((sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB) u : X → ℝ) t =
          ((sepIntOp G_B hbB heB ∘L Polynomial.aeval (sepIntOp G_A haA hcA) F) u : X → ℝ) t ↔
          pairingQ μ G_B (lhsK t) u = pairingQ μ G_A (rhsK t) u := by
      filter_upwards [coeFn_sepIntOp_comp haA hcA hbB heB u,
        coeFn_comp_aeval_sepIntOp haA hcA hbB heB F u] with t h1 h2
      rw [h1, h2]
      have hfn : lhsK t =
          (fun s ↦ ∑ m : ιA, ∑ k : ιB, aA m t * pairingQ μ G_A (cA m) (bB k) * eB k s) -
          (fun s ↦ F.coeff 0 * ∑ k : ιB, bB k t * eB k s) := by
        ext s; rw [Pi.sub_apply, hlhs_eq t s, Finset.mul_sum, Finset.sum_comm]
        simp_rw [pairingQ_comm μ G_A (cA _) (bB _), mul_assoc]; ring
      have hm1 : MemLp (fun s ↦ ∑ m : ιA, ∑ k : ιB,
          aA m t * pairingQ μ G_A (cA m) (bB k) * eB k s) q (μ.restrict G_B) := by
        convert memLp_finsetSum Finset.univ fun m _ ↦
          memLp_finsetSum Finset.univ fun k _ ↦
            (heB k).const_smul (aA m t * pairingQ μ G_A (cA m) (bB k))
      have hm2 : MemLp (fun s ↦ F.coeff 0 * ∑ k : ιB, bB k t * eB k s) q (μ.restrict G_B) := by
        convert (memLp_finsetSum Finset.univ fun k _ ↦
          (heB k).const_smul (bB k t)).const_smul (F.coeff 0)
      have hL := hfn ▸ pairingQ_sub_left μ G_B (pairingQ_integrableOn_lp μ G_B hm1 u)
        (pairingQ_integrableOn_lp μ G_B hm2 u)
      have hR : pairingQ μ G_A (rhsK t) u = pairingQ μ G_A (fun s ↦
          ∑ j ∈ Finset.range F.natDegree, ∑ k : ιB, ∑ idx : Fin (j + 1) → ιA,
            F.coeff (j + 1) * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
              iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s) u := by
        congr 1; ext s; rw [hrhs_eq t s, Finset.sum_comm]
      rw [hL, hR]; constructor <;> intro h <;> linarith
    exact ⟨fun h ↦ (h.and hsub).mono fun _ ⟨ht, hiff⟩ ↦ hiff.mp ht,
      fun h ↦ (h.and hsub).mono fun _ ⟨ht, hiff⟩ ↦ hiff.mpr ht⟩
  let e : (ιB ⊕ ιA) ≃ Fin (Fintype.card (ιB ⊕ ιA)) := Fintype.equivFin _
  let Φ : Lp ℝ p μ → Fin (Fintype.card (ιB ⊕ ιA)) → ℝ := fun u m ↦
    Sum.elim (fun k ↦ pairingQ μ G_B (eB k) u) (fun i ↦ pairingQ μ G_A (cA i) u) (e.symm m)
  have hae_swap :
      (∀ u : Lp ℝ p μ, ∀ᵐ t ∂μ, pairingQ μ G_B (lhsK t) u = pairingQ μ G_A (rhsK t) u) ↔
        ∀ᵐ t ∂μ, ∀ u : Lp ℝ p μ, pairingQ μ G_B (lhsK t) u = pairingQ μ G_A (rhsK t) u := by
    have h1 : ∀ t u, (∑ k : ιB, coeffL t k * Φ u (e (Sum.inl k))) = pairingQ μ G_B (lhsK t) u :=
      fun t u ↦ by
        rw [pairingQ_sum_mul_left μ G_B (coeffL t) heB u]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Φ]
    have h2 : ∀ t u, (∑ i : ιA, coeffR t i * Φ u (e (Sum.inr i))) = pairingQ μ G_A (rhsK t) u :=
      fun t u ↦ by
        rw [pairingQ_sum_mul_left μ G_A (coeffR t) hcA u]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Φ]
    simp_rw [← h1, ← h2]
    have hcontL : ∀ t, Continuous (fun v : Fin (Fintype.card (ιB ⊕ ιA)) → ℝ ↦
        ∑ k : ιB, coeffL t k * v (e (Sum.inl k))) := fun t ↦ by fun_prop
    have hcontR : ∀ t, Continuous (fun v : Fin (Fintype.card (ιB ⊕ ιA)) → ℝ ↦
        ∑ i : ιA, coeffR t i * v (e (Sum.inr i))) := fun t ↦ by fun_prop
    exact ⟨ae_forall_of_forall_ae_of_fin_coords hcontL hcontR, fun h u ↦ h.mono fun t ht ↦ ht u⟩
  have htwo :
      (∀ᵐ t ∂μ, ∀ u : Lp ℝ p μ, pairingQ μ G_B (lhsK t) u = pairingQ μ G_A (rhsK t) u) ↔
        (∀ᵐ t ∂μ, lhsK t =ᵐ[μ.restrict (G_A ∩ G_B)] rhsK t) ∧
        (∀ᵐ t ∂μ, rhsK t =ᵐ[μ.restrict (G_A \ (G_A ∩ G_B))] 0) ∧
        (∀ᵐ t ∂μ, lhsK t =ᵐ[μ.restrict (G_B \ (G_A ∩ G_B))] 0) := by
    have hpt : ∀ t,
        (∀ u : Lp ℝ p μ, pairingQ μ G_B (lhsK t) u = pairingQ μ G_A (rhsK t) u) ↔
          (lhsK t =ᵐ[μ.restrict (G_A ∩ G_B)] rhsK t) ∧
          (rhsK t =ᵐ[μ.restrict (G_A \ (G_A ∩ G_B))] 0) ∧
          (lhsK t =ᵐ[μ.restrict (G_B \ (G_A ∩ G_B))] 0) := fun t ↦ by
      have hmL : MemLp (lhsK t) q (μ.restrict G_B) := by
        simpa [lhsK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          memLp_finsetSum Finset.univ fun k _ ↦ (heB k).const_smul (coeffL t k)
      have hmR : MemLp (rhsK t) q (μ.restrict G_A) := by
        simpa [rhsK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          memLp_finsetSum Finset.univ fun i _ ↦ (hcA i).const_smul (coeffR t i)
      rw [lemma_allowInfSetsEqLp hGB hGA hmL hmR, Set.inter_comm G_B G_A]
      tauto
    simp_rw [hpt, Filter.eventually_and]
  have hmeasL : ∀ k : ιB, AEStronglyMeasurable (fun t ↦ coeffL t k) μ := fun k ↦
    ((hbB k).aestronglyMeasurable.const_mul _).neg.add
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
        (haA m).aestronglyMeasurable.mul_const _)
  have hmeasR : ∀ i : ιA, AEStronglyMeasurable (fun t ↦ coeffR t i) μ := fun i ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range F.natDegree) fun j _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun idx _ ↦ by
          by_cases hidx : idx (Fin.last j) = i
          · simp only [hidx, ↓reduceIte]
            exact (((hbB k).aestronglyMeasurable.const_mul _).mul_const _).mul_const _
          · simp only [hidx, ↓reduceIte]
            exact aestronglyMeasurable_const
  have hprod1 := (ae_eq_prod_iff_ae_ae (F₁ := lhsK) (F₂ := rhsK)
    (ν := μ.restrict (G_A ∩ G_B))
    (aestronglyMeasurable_prod_sum hmeasL fun k ↦
      (heB k).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.inter_subset_right le_rfl))
    (aestronglyMeasurable_prod_sum hmeasR fun i ↦
      (hcA i).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl))).symm
  have hprod2 := (ae_eq_prod_iff_ae_ae (F₁ := rhsK) (F₂ := 0)
    (ν := μ.restrict (G_A \ (G_A ∩ G_B)))
    (aestronglyMeasurable_prod_sum hmeasR fun i ↦
      (hcA i).aestronglyMeasurable.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl))
    aestronglyMeasurable_const).symm
  have hprod3 := (ae_eq_prod_iff_ae_ae (F₁ := lhsK) (F₂ := 0)
    (ν := μ.restrict (G_B \ (G_A ∩ G_B)))
    (aestronglyMeasurable_prod_sum hmeasL fun k ↦
      (heB k).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.sdiff_subset le_rfl))
    aestronglyMeasurable_const).symm
  simp only [Pi.zero_apply] at hprod2 hprod3
  rw [hop_iff, hae_swap, htwo, hprod1, hprod2, hprod3]
  refine and_congr (Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by
      change lhsK p.1 p.2 = rhsK p.1 p.2 ↔ _; rw [hlhs_eq, hrhs_eq]))
    (and_congr (Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by
      change rhsK p.1 p.2 = 0 ↔ _; rw [hrhs_eq]))
      (Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ ?_)))
  change lhsK p.1 p.2 = 0 ↔ _
  rw [hlhs_eq p.1 p.2]
  have hcomm : (∑ k : ιB, ∑ m : ιA, pairingQ μ G_A (bB k) (cA m) * aA m p.1 * eB k p.2) =
      ∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G_A (bB k) (cA m) * eB k p.2 :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hcomm]; constructor <;> intro h <;> linarith

end Helpers

/-! ### Theorem 2 and Remark 2: 1-index separable operator criteria -/

section TheoremTwo

/-- Characterization of `A ∘L B = B ∘L Polynomial.aeval A F` for 1-index separable integral
operators `sepIntOp` and an arbitrary polynomial `F : ℝ[X]`. -/
theorem thmBothIntOPGenSeptedKernels_aeval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ)
    (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ)
    (heB : ∀ k, MemLp (eB k) q (μ.restrict G_B)) (F : ℝ[X]) :
    (sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB =
      sepIntOp G_B hbB heB ∘L Polynomial.aeval (sepIntOp G_A haA hcA) F) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        -(∑ k : ιB, F.coeff 0 * bB k p.1 * eB k p.2) +
          (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G_A (bB k) (cA m) * eB k p.2) =
        ∑ k : ιB, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA,
          F.coeff (j + 1) * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) p.2) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA,
          F.coeff (j + 1) * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ k : ιB, F.coeff 0 * bB k p.1 * eB k p.2) =
          (∑ k : ιB, ∑ m : ιA,
            pairingQ μ G_A (bB k) (cA m) * aA m p.1 * eB k p.2)) :=
  sepIntOp_comp_eq_comp_aeval_iff hGA hGB haA hcA hbB heB F

/-- Characterization of `A ∘L B = B ∘L Polynomial.aeval A F` for 1-index separable integral
operators `sepIntOp` and `F(z) = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j)`. -/
theorem thmBothIntOPGenSeptedKernels {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ)
    (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ)
    (heB : ∀ k, MemLp (eB k) q (μ.restrict G_B)) (n : ℕ) (δ : ℕ → ℝ) :
    (sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB =
      sepIntOp G_B hbB heB ∘L Polynomial.aeval (sepIntOp G_A haA hcA)
        (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j))) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        -(∑ k : ιB, δ 0 * bB k p.1 * eB k p.2) +
          (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G_A (bB k) (cA m) * eB k p.2) =
        ∑ k : ιB, ∑ j ∈ Finset.range n, ∑ idx : Fin (j + 1) → ιA,
          δ (j + 1) * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) p.2) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ j ∈ Finset.range n, ∑ idx : Fin (j + 1) → ιA,
          δ (j + 1) * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ k : ιB, δ 0 * bB k p.1 * eB k p.2) =
          (∑ k : ιB, ∑ m : ιA,
            pairingQ μ G_A (bB k) (cA m) * aA m p.1 * eB k p.2)) := by
  rw [thmBothIntOPGenSeptedKernels_aeval hGA hGB haA hcA hbB heB]
  have hsum : ∀ t s : X,
      (∑ k : ιB, ∑ j ∈ Finset.range
          (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).natDegree,
        ∑ idx : Fin (j + 1) → ιA,
          (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).coeff (j + 1) *
            bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s) =
      ∑ k : ιB, ∑ j ∈ Finset.range n, ∑ idx : Fin (j + 1) → ιA,
        δ (j + 1) * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
          iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s := fun t s ↦ by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; exact sum_range_natDegree_poly_eq n δ _
  simp_rw [coeff_zero_sum_monomial, hsum]

/-- Same-domain specialization (`G_A = G_B = G`) of `thmBothIntOPGenSeptedKernels_aeval`. -/
theorem thmBothIntOPGenSeptedKernels_aeval_sameDomain {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] {G : Set X} (hG : MeasurableSet G)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G))
    (F : ℝ[X]) :
    (sepIntOp G haA hcA ∘L sepIntOp G hbB heB =
      sepIntOp G hbB heB ∘L Polynomial.aeval (sepIntOp G haA hcA) F) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
        -(∑ k : ιB, F.coeff 0 * bB k p.1 * eB k p.2) +
          (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G (bB k) (cA m) * eB k p.2) =
        ∑ k : ιB, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → ιA,
          F.coeff (j + 1) * bB k p.1 * pairingQ μ G (eB k) (aA (idx 0)) *
            iterGamma μ G aA cA j idx * cA (idx (Fin.last j)) p.2 := by
  rw [thmBothIntOPGenSeptedKernels_aeval hG hG haA hcA hbB heB F, Set.inter_self]
  simp only [ae_prod_restrict_sdiff_self, and_true]

/-- Same-domain specialization (`G_A = G_B = G`) of `thmBothIntOPGenSeptedKernels`. -/
theorem thmBothIntOPGenSeptedKernels_sameDomain {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] {G : Set X} (hG : MeasurableSet G)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G))
    (n : ℕ) (δ : ℕ → ℝ) :
    (sepIntOp G haA hcA ∘L sepIntOp G hbB heB =
      sepIntOp G hbB heB ∘L Polynomial.aeval (sepIntOp G haA hcA)
        (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j))) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
        -(∑ k : ιB, δ 0 * bB k p.1 * eB k p.2) +
          (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G (bB k) (cA m) * eB k p.2) =
        ∑ k : ιB, ∑ j ∈ Finset.range n, ∑ idx : Fin (j + 1) → ιA,
          δ (j + 1) * bB k p.1 * pairingQ μ G (eB k) (aA (idx 0)) *
            iterGamma μ G aA cA j idx * cA (idx (Fin.last j)) p.2 := by
  rw [thmBothIntOPGenSeptedKernels hG hG haA hcA hbB heB n δ, Set.inter_self]
  simp only [ae_prod_restrict_sdiff_self, and_true]

end TheoremTwo

/-! ### Corollaries 1–4: Affine, commutativity, monomial, and orthogonality criteria -/

section SpecialCorollaries

/-- Affine covariance relation `A ∘L B = δ₀ • B + δ₁ • (B ∘L A)`. -/
theorem corBothIntOPGenSeptedKernelsAffine {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ)
    (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ)
    (heB : ∀ k, MemLp (eB k) q (μ.restrict G_B)) (δ₀ δ₁ : ℝ) :
    (sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB =
      δ₀ • sepIntOp G_B hbB heB +
        δ₁ • (sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA)) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        -(∑ k : ιB, δ₀ * bB k p.1 * eB k p.2) +
          (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G_A (bB k) (cA m) * eB k p.2) =
        ∑ k : ιB, ∑ i₁ : ιA,
          δ₁ * bB k p.1 * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ p.2) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ i₁ : ιA,
          δ₁ * bB k p.1 * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ k : ιB, δ₀ * bB k p.1 * eB k p.2) =
          (∑ k : ιB, ∑ m : ιA,
            pairingQ μ G_A (bB k) (cA m) * aA m p.1 * eB k p.2)) := by
  have hop : sepIntOp G_B hbB heB ∘L
      Polynomial.aeval (sepIntOp G_A haA hcA) (Polynomial.C δ₀ + Polynomial.C δ₁ * Polynomial.X) =
      δ₀ • sepIntOp G_B hbB heB + δ₁ • (sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) := by
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hpoly : Polynomial.C δ₀ + Polynomial.C δ₁ * Polynomial.X =
      ∑ j ∈ Finset.range 2, Polynomial.monomial j (if j = 0 then δ₀ else δ₁) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.monomial_zero_left, Polynomial.C_mul_X_eq_monomial]
  rw [← hop, hpoly]
  have h := thmBothIntOPGenSeptedKernels hGA hGB haA hcA hbB heB 1
    (fun j ↦ if j = 0 then δ₀ else δ₁)
  have h1 : ∀ t s : X,
      (∑ k : ιB, ∑ j ∈ Finset.range 1, ∑ idx : Fin (j + 1) → ιA,
        (if j + 1 = 0 then δ₀ else δ₁) * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
          iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s) =
      ∑ k : ιB, ∑ i₁ : ιA, δ₁ * bB k t * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ s := fun t s ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_one]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ιA) _ _ fun idx ↦ by simp [Fin.last]
  simpa only [Fin.isValue, ↓reduceIte, h1] using h

/-- Same-domain specialization (`G_A = G_B = G`) of `corBothIntOPGenSeptedKernelsAffine`. -/
theorem corBothIntOPGenSeptedKernelsAffine_sameDomain {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] {G : Set X} (hG : MeasurableSet G)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G))
    (δ₀ δ₁ : ℝ) :
    (sepIntOp G haA hcA ∘L sepIntOp G hbB heB =
      δ₀ • sepIntOp G hbB heB +
        δ₁ • (sepIntOp G hbB heB ∘L sepIntOp G haA hcA)) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
        -(∑ k : ιB, δ₀ * bB k p.1 * eB k p.2) +
          (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G (bB k) (cA m) * eB k p.2) =
        ∑ k : ιB, ∑ i₁ : ιA,
          δ₁ * bB k p.1 * pairingQ μ G (eB k) (aA i₁) * cA i₁ p.2 := by
  rw [corBothIntOPGenSeptedKernelsAffine hG hG haA hcA hbB heB δ₀ δ₁, Set.inter_self]
  simp only [ae_prod_restrict_sdiff_self, and_true]

/-- Commutativity characterization `A ∘L B = B ∘L A` for 1-index separable operators. -/
theorem corthmBothIntOpGensepKernellsCommutativityOnly {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ)
    (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ)
    (heB : ∀ k, MemLp (eB k) q (μ.restrict G_B)) :
    (sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB =
      sepIntOp G_B hbB heB ∘L sepIntOp G_A haA hcA) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G_A (bB k) (cA m) * eB k p.2) =
          (∑ k : ιB, ∑ i₁ : ιA,
            bB k p.1 * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ p.2)) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ i₁ : ιA,
          bB k p.1 * pairingQ μ G_B (eB k) (aA i₁) * cA i₁ p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ m : ιA,
          pairingQ μ G_A (bB k) (cA m) * aA m p.1 * eB k p.2) = 0) := by
  have h := corBothIntOPGenSeptedKernelsAffine hGA hGB haA hcA hbB heB 0 1
  simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul, Finset.sum_const_zero,
    neg_zero] at h
  rw [h]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ eq_comm)))

/-- Same-domain specialization (`G_A = G_B = G`) of
`corthmBothIntOpGensepKernellsCommutativityOnly`. -/
theorem corthmBothIntOpGensepKernellsCommutativityOnly_sameDomain {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] {G : Set X} (hG : MeasurableSet G)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G)) :
    (sepIntOp G haA hcA ∘L sepIntOp G hbB heB =
      sepIntOp G hbB heB ∘L sepIntOp G haA hcA) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
        (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G (bB k) (cA m) * eB k p.2) =
          (∑ k : ιB, ∑ i₁ : ιA,
            bB k p.1 * pairingQ μ G (eB k) (aA i₁) * cA i₁ p.2) := by
  rw [corthmBothIntOpGensepKernellsCommutativityOnly hG hG haA hcA hbB heB, Set.inter_self]
  simp only [ae_prod_restrict_sdiff_self, and_true]

/-- Monomial covariance relation `A ∘L B = δ • (B ∘L A ^ (d + 1))`. -/
theorem corDiedroRelBothIntOPGenSeptedKernels {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ)
    (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ)
    (heB : ∀ k, MemLp (eB k) q (μ.restrict G_B)) (δ : ℝ) (d : ℕ) :
    (sepIntOp G_A haA hcA ∘L sepIntOp G_B hbB heB =
      δ • (sepIntOp G_B hbB heB ∘L (sepIntOp G_A haA hcA ^ (d + 1)))) ↔
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G_A (bB k) (cA m) * eB k p.2) =
          (∑ k : ιB, ∑ idx : Fin (d + 1) → ιA,
            δ * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
              iterGamma μ G_A aA cA d idx * cA (idx (Fin.last d)) p.2)) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ idx : Fin (d + 1) → ιA,
          δ * bB k p.1 * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA d idx * cA (idx (Fin.last d)) p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (∑ k : ιB, ∑ m : ιA,
          pairingQ μ G_A (bB k) (cA m) * aA m p.1 * eB k p.2) = 0) := by
  have hop : sepIntOp G_B hbB heB ∘L
      Polynomial.aeval (sepIntOp G_A haA hcA) (Polynomial.monomial (d + 1) δ) =
      δ • (sepIntOp G_B hbB heB ∘L (sepIntOp G_A haA hcA ^ (d + 1))) := by
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ContinuousLinearMap.comp_smul]
  have hpoly : Polynomial.monomial (d + 1) δ =
      ∑ j ∈ Finset.range (d + 2), Polynomial.monomial j (if j = d + 1 then δ else 0) := by
    rw [Finset.sum_eq_single_of_mem (d + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · simp
    · intro j _ hj; simp [hj]
  rw [← hop, hpoly]
  have h := thmBothIntOPGenSeptedKernels hGA hGB haA hcA hbB heB (d + 1)
    (fun j ↦ if j = d + 1 then δ else 0)
  have h1 : ∀ t s : X,
      (∑ k : ιB, ∑ j ∈ Finset.range (d + 1), ∑ idx : Fin (j + 1) → ιA,
        (if j + 1 = d + 1 then δ else 0) * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
          iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s) =
      ∑ k : ιB, ∑ idx : Fin (d + 1) → ιA,
        δ * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
          iterGamma μ G_A aA cA d idx * cA (idx (Fin.last d)) s := fun t s ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hite : ∀ j : ℕ,
        (∑ idx : Fin (j + 1) → ιA,
          (if j + 1 = d + 1 then δ else 0) * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
            iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s) =
        if j = d then
          ∑ idx : Fin (j + 1) → ιA,
            δ * bB k t * pairingQ μ G_B (eB k) (aA (idx 0)) *
              iterGamma μ G_A aA cA j idx * cA (idx (Fin.last j)) s
        else 0 := fun j ↦ by
      by_cases hjd : j = d
      · subst hjd; simp
      · simp [hjd]
    simp_rw [hite, Finset.sum_ite_eq']
    simp [Nat.lt_succ_self d]
  simp only [Nat.zero_ne_add_one, ↓reduceIte, zero_mul, Finset.sum_const_zero, neg_zero,
    zero_add, h1] at h
  rw [h]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ eq_comm)))

/-- Same-domain specialization (`G_A = G_B = G`) of `corDiedroRelBothIntOPGenSeptedKernels`. -/
theorem corDiedroRelBothIntOPGenSeptedKernels_sameDomain {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] {G : Set X} (hG : MeasurableSet G)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G))
    (δ : ℝ) (d : ℕ) :
    (sepIntOp G haA hcA ∘L sepIntOp G hbB heB =
      δ • (sepIntOp G hbB heB ∘L (sepIntOp G haA hcA ^ (d + 1)))) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
        (∑ k : ιB, ∑ m : ιA, aA m p.1 * pairingQ μ G (bB k) (cA m) * eB k p.2) =
          (∑ k : ιB, ∑ idx : Fin (d + 1) → ιA,
            δ * bB k p.1 * pairingQ μ G (eB k) (aA (idx 0)) *
              iterGamma μ G aA cA d idx * cA (idx (Fin.last d)) p.2) := by
  rw [corDiedroRelBothIntOPGenSeptedKernels hG hG haA hcA hbB heB δ d, Set.inter_self]
  simp only [ae_prod_restrict_sdiff_self, and_true]

/-- Orthogonality corollary: when `Q_G(b_k, c_m) = 0` and `Q_G(e_k, a_m) = 0` for all `k, m`,
`A ∘L B = δ • (B ∘L A ^ d) = 0` for all `δ : ℝ` and `d > 0`. -/
theorem corDiedroRelBothIntOPGenSeptedKernelsOrtogonality {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] {G : Set X} (hG : MeasurableSet G)
    {aA cA : ιA → X → ℝ} (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {bB eB : ιB → X → ℝ} (hbB : ∀ k, MemLp (bB k) p μ) (heB : ∀ k, MemLp (eB k) q (μ.restrict G))
    (hbc : ∀ k m, pairingQ μ G (bB k) (cA m) = 0)
    (hea : ∀ k m, pairingQ μ G (eB k) (aA m) = 0)
    (δ : ℝ) (d : ℕ) (hd : 0 < d) :
    (sepIntOp G haA hcA ∘L sepIntOp G hbB heB =
      δ • (sepIntOp G hbB heB ∘L (sepIntOp G haA hcA ^ d))) ∧
    (sepIntOp G haA hcA ∘L sepIntOp G hbB heB = 0) ∧
    (δ • (sepIntOp G hbB heB ∘L (sepIntOp G haA hcA ^ d)) = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hrel : sepIntOp G haA hcA ∘L sepIntOp G hbB heB =
      δ • (sepIntOp G hbB heB ∘L (sepIntOp G haA hcA ^ (m + 1))) := by
    rw [corDiedroRelBothIntOPGenSeptedKernels_sameDomain hG haA hcA hbB heB δ m]
    exact Filter.Eventually.of_forall fun p ↦ by simp [hbc, hea]
  have hab0 : sepIntOp G haA hcA ∘L sepIntOp G hbB heB = 0 := by
    ext u
    filter_upwards [coeFn_sepIntOp_comp haA hcA hbB heB u, Lp.coeFn_zero ℝ p μ] with t ht hz
    rw [ht, zero_apply, hz]; simp_rw [pairingQ_comm μ G (cA _) (bB _), hbc]
    simp [pairingQ_def]
  exact ⟨hrel, hab0, hrel.symm.trans hab0⟩

end SpecialCorollaries

end Papers.arxiv_2305_04144
