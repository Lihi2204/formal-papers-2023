module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02747.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Real

/-!
# Probabilistic and Counting Bounds for Defect Selection and Partition Functions

This module formalizes the four quantitative counting and probabilistic lemmas from Section 3 of
Patrick Arras and Felix Joos, *Independent Sets in Discrete Tori of Odd Sidelength*
(`arXiv:2310.02747`), proved under standard Lean axioms:

1. **Defect selection**: `indepSetCount_ge_of_maxDegree_sq_le` and `defect_selection`, showing that
   if $(\Delta(H) + 1) K^2 \le \varepsilon M$, then $i_k(H) \ge (1 - \varepsilon) M^k / k!$ for all
   $k \le K$.
2. **Binomial central window**: `binomialWindow` and `binomial_central_window`, bounding the tail of
   a symmetric $\mathrm{Bin}(y, 1/2)$ distribution outside $[y/2 - n\sqrt{y/4}, y/2 + n\sqrt{y/4}]$
   via Chebyshev's inequality.
3. **Poisson central window**: `poissonWindow` and `poisson_central_window`, bounding the tail of a
   $\mathrm{Poisson}(\lambda)$ distribution outside $[\lambda - n\sqrt{\lambda},
   \lambda + n\sqrt{\lambda}]$ via Chebyshev's inequality.
4. **Partition function estimate**: `estimate_partition_function`, applying `harris_pi_decreasing`
   to a $p$-biased product measure on $V(H)$ with $p = \lambda / (1 + \lambda)$.

## Main declarations

- `indepSetCount_ge_of_maxDegree_sq_le`, `defect_selection`, `defect_selection_of_isLittleO`.
- `binomialWindow`, `binomialWindow_def`, `mem_binomialWindow`, `binomialWindow_subset_range`,
  `binomial_central_window`.
- `poissonWindow`, `poissonWindow_def`, `mem_poissonWindow`, `poissonWindow_subset_Icc`,
  `poisson_central_window`.
- `estimate_partition_function`.

## Source correspondence

Corresponds to `indepsets_odd_tori.tex` (`arXiv:2310.02747`),
Section 3:
- `\label{lem: defect selection}`: `indepSetCount_ge_of_maxDegree_sq_le`, `defect_selection`,
  `defect_selection_of_isLittleO`.
- `\label{lem: binomial}`: `binomialWindow`, `binomial_central_window`.
- `\label{lem: Poisson}`: `poissonWindow`, `poisson_central_window`.
- `\label{lem: estimate partition function}`: `estimate_partition_function`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02747

/-! ### 1. Defect Selection in Bounded-Degree Graphs -/

section DefectSelection

private noncomputable def orderedIndepFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) (j : ℕ) : Finset (Fin j → V) := by
  classical
  exact Finset.univ.filter fun f ↦ Function.Injective f ∧ ∀ a b : Fin j, ¬ H.Adj (f a) (f b)

private lemma mem_orderedIndepFinset {V : Type*} [Fintype V] {H : SimpleGraph V} {j : ℕ}
    {f : Fin j → V} :
    f ∈ orderedIndepFinset H j ↔ Function.Injective f ∧ ∀ a b : Fin j, ¬ H.Adj (f a) (f b) := by
  classical simp [orderedIndepFinset]

private lemma card_orderedIndepFinset_le {V : Type*} [Fintype V] (H : SimpleGraph V) (k : ℕ) :
    (orderedIndepFinset H k).card ≤ k.factorial * H.indepSetCount k := by
  classical
  rw [H.indepSetCount_eq_card_indepSetFinset, mul_comm]
  have hmaps : ∀ f ∈ orderedIndepFinset H k, Finset.univ.image f ∈ H.indepSetFinset k := by
    intro f hf
    obtain ⟨hinj, hnon⟩ := mem_orderedIndepFinset.mp hf
    rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨fun u hu v hv _ hadj ↦ ?_, by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact hnon a b hadj
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ I ∈ H.indepSetFinset k,
      ((orderedIndepFinset H k).filter fun f ↦ Finset.univ.image f = I).card ≤ k.factorial := by
    intro I hI
    have hIcard : I.card = k := (SimpleGraph.mem_indepSetFinset_iff.mp hI).card_eq
    let S := (orderedIndepFinset H k).filter fun f ↦ Finset.univ.image f = I
    let toEquiv : ↥S → (Fin k ≃ ↥I) := fun f ↦
      have hf := Finset.mem_filter.mp f.2
      have hinj : Function.Injective f.1 := (mem_orderedIndepFinset.mp hf.1).1
      Equiv.ofBijective
        (fun i ↦ ⟨f.1 i, by rw [← hf.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), fun ⟨v, hv⟩ ↦ by
          rw [← hf.2, Finset.mem_image] at hv
          obtain ⟨i, _, hi⟩ := hv
          exact ⟨i, Subtype.ext hi⟩⟩
    have htoInj : Function.Injective toEquiv := fun f₁ f₂ heq ↦
      Subtype.ext (funext fun i ↦ congrArg (fun e : Fin k ≃ ↥I ↦ (e i).1) heq)
    have hcard_eq : Fintype.card (Fin k ≃ ↥I) = k.factorial := by
      let eI : Fin k ≃ ↥I :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hIcard])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eI.symm),
        Fintype.card_perm, Fintype.card_fin]
    calc S.card = Fintype.card ↥S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin k ≃ ↥I) := Fintype.card_le_of_injective toEquiv htoInj
      _ = k.factorial := hcard_eq
  calc ∑ I ∈ H.indepSetFinset k,
        ((orderedIndepFinset H k).filter fun f ↦ Finset.univ.image f = I).card
      ≤ ∑ _I ∈ H.indepSetFinset k, k.factorial := Finset.sum_le_sum hfiber
    _ = (H.indepSetFinset k).card * k.factorial := by rw [Finset.sum_const, smul_eq_mul]

private lemma prod_sub_le_card_orderedIndepFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (j : ℕ) :
    ∏ i ∈ Finset.range j, (Fintype.card V - (H.maxDegree + 1) * i) ≤
      (orderedIndepFinset H j).card := by
  classical
  induction j with
  | zero =>
    have huniv : orderedIndepFinset H 0 = Finset.univ := by
      ext f
      simp only [mem_orderedIndepFinset, Finset.mem_univ, iff_true]
      exact ⟨fun a _ _ ↦ Fin.elim0 a, fun a _ ↦ Fin.elim0 a⟩
    simp [huniv]
  | succ j ih =>
    let forbid : (Fin j → V) → Finset V := fun u ↦
      Finset.univ.biUnion fun i : Fin j ↦ insert (u i) (H.neighborFinset (u i))
    have hforbid_card : ∀ u : Fin j → V, (forbid u).card ≤ (H.maxDegree + 1) * j := fun u ↦
      calc (forbid u).card
          ≤ ∑ i : Fin j, (insert (u i) (H.neighborFinset (u i))).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin j, ((H.neighborFinset (u i)).card + 1) :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_insert_le _ _
        _ = ∑ i : Fin j, (H.degree (u i) + 1) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [H.card_neighborFinset_eq_degree]
        _ ≤ ∑ _i : Fin j, (H.maxDegree + 1) :=
            Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (H.degree_le_maxDegree (u i)) 1
        _ = (H.maxDegree + 1) * j := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    let step : (Σ u : ↥(orderedIndepFinset H j), ↥(Finset.univ \ forbid u.1)) →
        ↥(orderedIndepFinset H (j + 1)) := fun ⟨⟨u, hu⟩, ⟨x, hx⟩⟩ ↦
      ⟨Fin.snoc u x, by
        obtain ⟨hu_inj, hu_non⟩ := mem_orderedIndepFinset.mp hu
        have hx_not : x ∉ forbid u := (Finset.mem_sdiff.mp hx).2
        have hx_ne : ∀ i : Fin j, u i ≠ x := fun i heq ↦ hx_not <|
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heq ▸ Finset.mem_insert_self _ _⟩
        have hx_nadj : ∀ i : Fin j, ¬ H.Adj (u i) x := fun i hadj ↦ hx_not <|
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_insert_of_mem ((H.mem_neighborFinset (u i) x).mpr hadj)⟩
        rw [mem_orderedIndepFinset]
        refine ⟨fun a b hab ↦ ?_, fun a b hadj ↦ ?_⟩
        · cases a using Fin.lastCases with
          | last => cases b using Fin.lastCases with
            | last => rfl
            | cast b' =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact absurd hab.symm (hx_ne b')
          | cast a' => cases b using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact absurd hab (hx_ne a')
            | cast b' =>
              simp only [Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hu_inj hab)
        · cases a using Fin.lastCases with
          | last => cases b using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last] at hadj
              exact H.loopless.irrefl x hadj
            | cast b' =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hadj
              exact hx_nadj b' hadj.symm
          | cast a' => cases b using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hadj
              exact hx_nadj a' hadj
            | cast b' =>
              simp only [Fin.snoc_castSucc] at hadj
              exact hu_non a' b' hadj⟩
    have hstep_inj : Function.Injective step := by
      rintro ⟨⟨u₁, hu₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨x₂, hx₂⟩⟩ h
      have hfn := congrArg (fun q : ↥(orderedIndepFinset H (j + 1)) ↦ q.1) h
      dsimp only [step] at hfn
      have hu : u₁ = u₂ := by simpa using congrArg Fin.init hfn
      have hx : x₁ = x₂ := by simpa using congrFun hfn (Fin.last j)
      subst hu hx; rfl
    have hcard_le : ∑ u ∈ orderedIndepFinset H j, (Finset.univ \ forbid u).card ≤
        (orderedIndepFinset H (j + 1)).card := by
      have h1 := Fintype.card_le_of_injective step hstep_inj
      rw [Fintype.card_sigma, Fintype.card_coe] at h1
      simp only [Fintype.card_coe] at h1
      rwa [Finset.sum_coe_sort (orderedIndepFinset H j)
        fun u ↦ (Finset.univ \ forbid u).card] at h1
    have hdiff_ge : ∀ u ∈ orderedIndepFinset H j,
        Fintype.card V - (H.maxDegree + 1) * j ≤ (Finset.univ \ forbid u).card := fun u _ ↦ by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      exact Nat.sub_le_sub_left (hforbid_card u) _
    calc ∏ i ∈ Finset.range (j + 1), (Fintype.card V - (H.maxDegree + 1) * i)
        = (∏ i ∈ Finset.range j, (Fintype.card V - (H.maxDegree + 1) * i)) *
            (Fintype.card V - (H.maxDegree + 1) * j) := Finset.prod_range_succ _ _
      _ ≤ (orderedIndepFinset H j).card * (Fintype.card V - (H.maxDegree + 1) * j) :=
          Nat.mul_le_mul_right _ ih
      _ = ∑ _u ∈ orderedIndepFinset H j, (Fintype.card V - (H.maxDegree + 1) * j) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ orderedIndepFinset H j, (Finset.univ \ forbid u).card :=
          Finset.sum_le_sum hdiff_ge
      _ ≤ (orderedIndepFinset H (j + 1)).card := hcard_le

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Finite quantitative defect-selection bound: if a finite graph `H` on `M` vertices satisfies
`(Δ(H) + 1) * K^2 ≤ ε * M` with `0 ≤ ε ≤ 1`, then for every `k ≤ K`, `H` has at least
`(1 - ε) * M^k / k!` independent sets of size `k`. -/
theorem indepSetCount_ge_of_maxDegree_sq_le {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {M K : ℕ} (hM : Fintype.card V = M) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hbound : ((H.maxDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 ≤ ε * (M : ℝ))
    {k : ℕ} (hk : k ≤ K) :
    (1 - ε) * ((M : ℝ) ^ k / (k.factorial : ℝ)) ≤ (H.indepSetCount k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [SimpleGraph.indepSetCount_zero]; linarith
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp [zero_pow hk_pos.ne']
  have hK_pos : 0 < K := lt_of_lt_of_le hk_pos hk
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hK_le_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    nlinarith
  have hε_le_K : ε ≤ (K : ℝ) := hε1.trans (by exact_mod_cast hK_pos)
  have hbase0 : 0 ≤ 1 - ε / (K : ℝ) := sub_nonneg.mpr ((div_le_one hK_r).mpr hε_le_K)
  have hbase1 : 1 - ε / (K : ℝ) ≤ 1 := sub_le_self 1 (div_nonneg hε0 hK_r.le)
  have hcomb_r : (∏ i ∈ Finset.range k, ((M - (H.maxDegree + 1) * i : ℕ) : ℝ)) ≤
      (k.factorial : ℝ) * (H.indepSetCount k : ℝ) := by
    have hcomb : ∏ i ∈ Finset.range k, (M - (H.maxDegree + 1) * i) ≤
        k.factorial * H.indepSetCount k := by
      rw [← hM]
      exact (prod_sub_le_card_orderedIndepFinset H k).trans (card_orderedIndepFinset_le H k)
    exact_mod_cast hcomb
  have hterm : ∀ i ∈ Finset.range k,
      (M : ℝ) * (1 - ε / (K : ℝ)) ≤ ((M - (H.maxDegree + 1) * i : ℕ) : ℝ) := by
    intro i hi
    have hiK : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast ((Finset.mem_range.mp hi).le.trans hk)
    have hdiM : ((H.maxDegree + 1 : ℕ) : ℝ) * (i : ℝ) ≤ (M : ℝ) := by
      calc ((H.maxDegree + 1 : ℕ) : ℝ) * (i : ℝ)
          ≤ ((H.maxDegree + 1 : ℕ) : ℝ) * (K : ℝ) :=
            mul_le_mul_of_nonneg_left hiK (Nat.cast_nonneg _)
        _ ≤ ((H.maxDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hK_le_sq (Nat.cast_nonneg _)
        _ ≤ ε * (M : ℝ) := hbound
        _ ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right hε1 hM_r.le
        _ = (M : ℝ) := one_mul _
    rw [Nat.cast_sub (by exact_mod_cast hdiM), Nat.cast_mul]
    have h1 : ((H.maxDegree + 1 : ℕ) : ℝ) * (i : ℝ) * (K : ℝ) ≤ ε * (M : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hiK (Nat.cast_nonneg _))
        hK_r.le).trans (by nlinarith [hbound])
    have h_div : ((H.maxDegree + 1 : ℕ) : ℝ) * (i : ℝ) ≤ (M : ℝ) * (ε / (K : ℝ)) := by
      calc ((H.maxDegree + 1 : ℕ) : ℝ) * (i : ℝ)
          = (((H.maxDegree + 1 : ℕ) : ℝ) * (i : ℝ) * (K : ℝ)) / (K : ℝ) :=
            (mul_div_cancel_right₀ _ hK_r.ne').symm
        _ ≤ (ε * (M : ℝ)) / (K : ℝ) := div_le_div_of_nonneg_right h1 hK_r.le
        _ = (M : ℝ) * (ε / (K : ℝ)) := by ring
    linarith
  have hprod : (M : ℝ) ^ k * (1 - ε / (K : ℝ)) ^ k ≤
      (k.factorial : ℝ) * (H.indepSetCount k : ℝ) := by
    calc (M : ℝ) ^ k * (1 - ε / (K : ℝ)) ^ k
        = ((M : ℝ) * (1 - ε / (K : ℝ))) ^ k := (mul_pow _ _ _).symm
      _ = ∏ _i ∈ Finset.range k, ((M : ℝ) * (1 - ε / (K : ℝ))) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, ((M - (H.maxDegree + 1) * i : ℕ) : ℝ) :=
          prod_le_prod_nonneg (Finset.range k) _ _ (fun _ _ ↦ mul_nonneg hM_r.le hbase0) hterm
      _ ≤ (k.factorial : ℝ) * (H.indepSetCount k : ℝ) := hcomb_r
  have hbern : 1 - ε ≤ (1 - ε / (K : ℝ)) ^ K := by
    have hneg2 : (-2 : ℝ) ≤ -(ε / (K : ℝ)) := by
      have : ε / (K : ℝ) ≤ 1 := (div_le_one hK_r).mpr hε_le_K
      linarith
    have hb := one_add_mul_le_pow hneg2 K
    have hlhs : 1 + (K : ℝ) * -(ε / (K : ℝ)) = 1 - ε := by field_simp [hK_r.ne']; ring
    have hrhs : 1 + -(ε / (K : ℝ)) = 1 - ε / (K : ℝ) := (sub_eq_add_neg 1 _).symm
    rw [hlhs, hrhs] at hb
    exact hb
  have hpow : (1 - ε / (K : ℝ)) ^ K ≤ (1 - ε / (K : ℝ)) ^ k :=
    pow_le_pow_of_le_one hbase0 hbase1 hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmul : (1 - ε) * (M : ℝ) ^ k ≤ (k.factorial : ℝ) * (H.indepSetCount k : ℝ) :=
    calc (1 - ε) * (M : ℝ) ^ k
        ≤ (1 - ε / (K : ℝ)) ^ K * (M : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hbern (pow_nonneg hM_r.le k)
      _ ≤ (1 - ε / (K : ℝ)) ^ k * (M : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hM_r.le k)
      _ = (M : ℝ) ^ k * (1 - ε / (K : ℝ)) ^ k := mul_comm _ _
      _ ≤ (k.factorial : ℝ) * (H.indepSetCount k : ℝ) := hprod
  rw [← mul_div_assoc, div_le_iff₀ hfact_pos]
  linarith

/-- Asymptotic defect-selection bound: if `(Δ(H n) + 1) * (K n)^2 = o(M n)` and
`|V(H n)| = M n`, then for every `ε > 0` and all sufficiently large `n`, every `k ≤ K n`
satisfies `i_k(H n) ≥ (1 - ε) * (M n)^k / k!`. -/
theorem defect_selection {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (H : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (H n).Adj] (M K : ℕ → ℕ)
    (hcard : ∀ n, Fintype.card (V n) = M n)
    (hMK : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (((H n).maxDegree + 1 : ℕ) : ℝ) * (K n : ℝ) ^ 2 ≤ ε * (M n : ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ K n,
      (1 - ε) * ((M n : ℝ) ^ k / (k.factorial : ℝ)) ≤ ((H n).indepSetCount k : ℝ) := by
  intro ε hε
  let ε' : ℝ := min ε 1
  obtain ⟨N, hN⟩ := hMK ε' (lt_min hε zero_lt_one)
  refine ⟨N, fun n hn k hk ↦ ?_⟩
  have hmain := indepSetCount_ge_of_maxDegree_sq_le (H n) (hcard n)
    (lt_min hε zero_lt_one).le (min_le_right ε 1) (hN n hn) hk
  have hle : (1 - ε) * ((M n : ℝ) ^ k / (k.factorial : ℝ)) ≤
      (1 - ε') * ((M n : ℝ) ^ k / (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ε 1) 1) (by positivity)
  exact hle.trans hmain

/-- `Asymptotics.IsLittleO` form of `defect_selection`. -/
theorem defect_selection_of_isLittleO {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (H : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (H n).Adj] (M K : ℕ → ℕ)
    (hcard : ∀ n, Fintype.card (V n) = M n)
    (hMK : (fun n ↦ (((H n).maxDegree + 1 : ℕ) : ℝ) * (K n : ℝ) ^ 2) =o[Filter.atTop]
      fun n ↦ (M n : ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ K n,
      (1 - ε) * ((M n : ℝ) ^ k / (k.factorial : ℝ)) ≤ ((H n).indepSetCount k : ℝ) := by
  refine defect_selection H M K hcard fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hMK hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h

end DefectSelection

/-! ### 2. Binomial Central Window Bound -/

section BinomialWindow

/-- The central window of indices `b ∈ {0, ..., y}` within `n * sqrt(y / 4)` of `y / 2`. -/
noncomputable def binomialWindow (y n : ℕ) : Finset ℕ :=
  (Finset.range (y + 1)).filter fun b : ℕ ↦
    (y : ℝ) / 2 - (n : ℝ) * Real.sqrt ((y : ℝ) / 4) ≤ (b : ℝ) ∧
      (b : ℝ) ≤ (y : ℝ) / 2 + (n : ℝ) * Real.sqrt ((y : ℝ) / 4)

/-- Definitional unfolding of `binomialWindow`. -/
theorem binomialWindow_def (y n : ℕ) :
    binomialWindow y n = (Finset.range (y + 1)).filter fun b : ℕ ↦
      (y : ℝ) / 2 - (n : ℝ) * Real.sqrt ((y : ℝ) / 4) ≤ (b : ℝ) ∧
        (b : ℝ) ≤ (y : ℝ) / 2 + (n : ℝ) * Real.sqrt ((y : ℝ) / 4) := by rfl

/-- Membership characterization for `binomialWindow`. -/
@[simp, grind =]
theorem mem_binomialWindow (y n b : ℕ) :
    b ∈ binomialWindow y n ↔
      b ≤ y ∧ (y : ℝ) / 2 - (n : ℝ) * Real.sqrt ((y : ℝ) / 4) ≤ (b : ℝ) ∧
        (b : ℝ) ≤ (y : ℝ) / 2 + (n : ℝ) * Real.sqrt ((y : ℝ) / 4) := by
  simp [binomialWindow]

/-- `binomialWindow y n` is a subset of `Finset.range (y + 1)`. -/
lemma binomialWindow_subset_range (y n : ℕ) :
    binomialWindow y n ⊆ Finset.range (y + 1) :=
  Finset.filter_subset _ _

private lemma two_mul_sum_mul_choose (y : ℕ) :
    2 * ∑ b ∈ Finset.range (y + 1), b * y.choose b = y * 2 ^ y := by
  cases y with
  | zero => simp
  | succ y =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, add_zero]
    have hstep : ∑ b ∈ Finset.range (y + 1), (b + 1) * (y + 1).choose (b + 1) =
        (y + 1) * 2 ^ y := by
      calc ∑ b ∈ Finset.range (y + 1), (b + 1) * (y + 1).choose (b + 1)
          = ∑ b ∈ Finset.range (y + 1), (y + 1) * y.choose b :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [mul_comm (b + 1), ← Nat.add_one_mul_choose_eq y b]
        _ = (y + 1) * ∑ b ∈ Finset.range (y + 1), y.choose b := (Finset.mul_sum _ _ _).symm
        _ = (y + 1) * 2 ^ y := by rw [Nat.sum_range_choose]
    rw [hstep, pow_succ]
    ring

private lemma four_mul_sum_sq_mul_choose (y : ℕ) :
    4 * ∑ b ∈ Finset.range (y + 1), b ^ 2 * y.choose b = (y ^ 2 + y) * 2 ^ y := by
  cases y with
  | zero => simp
  | succ y =>
    rw [Finset.sum_range_succ']
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_mul, add_zero]
    have hstep : ∑ b ∈ Finset.range (y + 1), (b + 1) ^ 2 * (y + 1).choose (b + 1) =
        (y + 1) * ((∑ b ∈ Finset.range (y + 1), b * y.choose b) + 2 ^ y) := by
      calc ∑ b ∈ Finset.range (y + 1), (b + 1) ^ 2 * (y + 1).choose (b + 1)
          = ∑ b ∈ Finset.range (y + 1), (b + 1) * ((b + 1) * (y + 1).choose (b + 1)) :=
            Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ b ∈ Finset.range (y + 1), (y + 1) * (b * y.choose b + y.choose b) :=
            Finset.sum_congr rfl fun b _ ↦ by
              rw [mul_comm (b + 1) ((y + 1).choose (b + 1)), ← Nat.add_one_mul_choose_eq y b]
              ring
        _ = (y + 1) * ∑ b ∈ Finset.range (y + 1), (b * y.choose b + y.choose b) :=
            (Finset.mul_sum _ _ _).symm
        _ = (y + 1) * ((∑ b ∈ Finset.range (y + 1), b * y.choose b) + 2 ^ y) := by
            rw [Finset.sum_add_distrib, Nat.sum_range_choose]
    rw [hstep]
    have h1 := two_mul_sum_mul_choose y
    calc 4 * ((y + 1) * ((∑ b ∈ Finset.range (y + 1), b * y.choose b) + 2 ^ y))
        = 2 * (y + 1) * (2 * (∑ b ∈ Finset.range (y + 1), b * y.choose b) + 2 * 2 ^ y) := by
          ring
      _ = 2 * (y + 1) * (y * 2 ^ y + 2 * 2 ^ y) := by rw [h1]
      _ = ((y + 1) ^ 2 + (y + 1)) * 2 ^ (y + 1) := by rw [pow_succ]; ring

private lemma sum_centered_sq_mul_choose (y : ℕ) :
    ∑ b ∈ Finset.range (y + 1), (2 * (b : ℝ) - (y : ℝ)) ^ 2 * (y.choose b : ℝ) =
      (y : ℝ) * (2 : ℝ) ^ y := by
  have h0 : ∑ b ∈ Finset.range (y + 1), (y.choose b : ℝ) = (2 : ℝ) ^ y := by
    exact_mod_cast Nat.sum_range_choose y
  have h1 : 2 * ∑ b ∈ Finset.range (y + 1), (b : ℝ) * (y.choose b : ℝ) =
      (y : ℝ) * (2 : ℝ) ^ y := by
    exact_mod_cast two_mul_sum_mul_choose y
  have h2 : 4 * ∑ b ∈ Finset.range (y + 1), (b : ℝ) ^ 2 * (y.choose b : ℝ) =
      ((y : ℝ) ^ 2 + (y : ℝ)) * (2 : ℝ) ^ y := by
    exact_mod_cast four_mul_sum_sq_mul_choose y
  have hexp : ∑ b ∈ Finset.range (y + 1), (2 * (b : ℝ) - (y : ℝ)) ^ 2 * (y.choose b : ℝ) =
      4 * (∑ b ∈ Finset.range (y + 1), (b : ℝ) ^ 2 * (y.choose b : ℝ)) -
        2 * (y : ℝ) * (2 * ∑ b ∈ Finset.range (y + 1), (b : ℝ) * (y.choose b : ℝ)) +
        (y : ℝ) ^ 2 * (∑ b ∈ Finset.range (y + 1), (y.choose b : ℝ)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexp, h2, h1, h0]
  ring

/-- Binomial central window bound: for every `ε > 0`, there is `n₀ ≥ 1` such that for all
`n ≥ n₀` and all `y : ℕ`, the central window captures at least `(1 - ε)` of the `Bin(y, 1/2)`
mass. -/
theorem binomial_central_window {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ y : ℕ,
      1 - ε ≤ (2 : ℝ)⁻¹ ^ y * ∑ b ∈ binomialWindow y n, (y.choose b : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  have hn₀_pos : 1 ≤ n₀ := by exact_mod_cast (one_div_pos.mpr hε).trans hn₀
  refine ⟨n₀, hn₀_pos, fun n hn y ↦ ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy_pos
  · have hwin : binomialWindow 0 n = {0} := by
      ext b
      simp [mem_binomialWindow]
    rw [hwin]
    simp only [pow_zero, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, mul_one]
    linarith
  have hy_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hn₀_pos.trans hn)
  have hn_gt : 1 / ε < (n : ℝ) := hn₀.trans_le (by exact_mod_cast hn)
  have hinv_le : 1 / (n : ℝ) ^ 2 ≤ ε := by
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : 1 / (n : ℝ) ≤ ε := (div_le_iff₀' (by linarith : (0 : ℝ) < (n : ℝ))).mpr
      (by have := (div_lt_iff₀ hε).mp hn_gt; linarith)
    exact (one_div_le_one_div_of_le (by linarith) hn_sq).trans h1
  let S := Finset.range (y + 1)
  let W := binomialWindow y n
  have htail_pt : ∀ b ∈ S \ W,
      (n : ℝ) ^ 2 * (y : ℝ) * (y.choose b : ℝ) ≤
        (2 * (b : ℝ) - (y : ℝ)) ^ 2 * (y.choose b : ℝ) := by
    intro b hb
    obtain ⟨hbS, hbW⟩ := Finset.mem_sdiff.mp hb
    have hby : b ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbS)
    rw [mem_binomialWindow] at hbW
    push Not at hbW
    have hsqrt : 2 * Real.sqrt ((y : ℝ) / 4) = Real.sqrt (y : ℝ) := by
      calc 2 * Real.sqrt ((y : ℝ) / 4)
          = Real.sqrt (2 ^ 2) * Real.sqrt ((y : ℝ) / 4) := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        _ = Real.sqrt (2 ^ 2 * ((y : ℝ) / 4)) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (y : ℝ) := by congr 1; ring
    have hnsqrt : (n : ℝ) * Real.sqrt (y : ℝ) = 2 * ((n : ℝ) * Real.sqrt ((y : ℝ) / 4)) := by
      rw [← hsqrt]; ring
    have hdev : (n : ℝ) * Real.sqrt (y : ℝ) ≤ |2 * (b : ℝ) - (y : ℝ)| := by
      have hor := hbW hby
      by_cases hlow : (b : ℝ) < (y : ℝ) / 2 - (n : ℝ) * Real.sqrt ((y : ℝ) / 4)
      · exact (by linarith [hnsqrt] :
          (n : ℝ) * Real.sqrt (y : ℝ) ≤ -(2 * (b : ℝ) - (y : ℝ))).trans (neg_le_abs _)
      · push Not at hlow
        have hhi := hor hlow
        exact (by linarith [hnsqrt] : (n : ℝ) * Real.sqrt (y : ℝ) ≤ 2 * (b : ℝ) - (y : ℝ)).trans
          (le_abs_self _)
    have hsq_ge : (n : ℝ) ^ 2 * (y : ℝ) ≤ (2 * (b : ℝ) - (y : ℝ)) ^ 2 :=
      calc (n : ℝ) ^ 2 * (y : ℝ)
          = ((n : ℝ) * Real.sqrt (y : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hy_r.le]
        _ ≤ |2 * (b : ℝ) - (y : ℝ)| ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hdev 2
        _ = (2 * (b : ℝ) - (y : ℝ)) ^ 2 := sq_abs _
    exact mul_le_mul_of_nonneg_right hsq_ge (Nat.cast_nonneg _)
  have htail_sum : (n : ℝ) ^ 2 * (y : ℝ) * ∑ b ∈ S \ W, (y.choose b : ℝ) ≤
      (y : ℝ) * (2 : ℝ) ^ y :=
    calc (n : ℝ) ^ 2 * (y : ℝ) * ∑ b ∈ S \ W, (y.choose b : ℝ)
        = ∑ b ∈ S \ W, (n : ℝ) ^ 2 * (y : ℝ) * (y.choose b : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ S \ W, (2 * (b : ℝ) - (y : ℝ)) ^ 2 * (y.choose b : ℝ) :=
          Finset.sum_le_sum htail_pt
      _ ≤ ∑ b ∈ S, (2 * (b : ℝ) - (y : ℝ)) ^ 2 * (y.choose b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
      _ = (y : ℝ) * (2 : ℝ) ^ y := sum_centered_sq_mul_choose y
  have htail_mass : (2 : ℝ)⁻¹ ^ y * ∑ b ∈ S \ W, (y.choose b : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
    have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
    have h1 : (n : ℝ) ^ 2 * ∑ b ∈ S \ W, (y.choose b : ℝ) ≤ (2 : ℝ) ^ y := by
      have := mul_le_mul_of_nonneg_left htail_sum (inv_pos.mpr hy_r).le
      simpa [hy_r.ne', mul_assoc, mul_left_comm] using this
    calc (2 : ℝ)⁻¹ ^ y * ∑ b ∈ S \ W, (y.choose b : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ y * ((2 : ℝ) ^ y / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀' hnsq_pos).mpr h1) (by positivity)
      _ = ((2 : ℝ)⁻¹ * 2) ^ y / (n : ℝ) ^ 2 := by rw [← mul_div_assoc, ← mul_pow]
      _ = 1 / (n : ℝ) ^ 2 := by norm_num
  have hsplit : ∑ b ∈ W, (y.choose b : ℝ) + ∑ b ∈ S \ W, (y.choose b : ℝ) = (2 : ℝ) ^ y := by
    rw [add_comm, Finset.sum_sdiff (binomialWindow_subset_range y n)]
    exact_mod_cast Nat.sum_range_choose y
  have htot : (2 : ℝ)⁻¹ ^ y * ∑ b ∈ W, (y.choose b : ℝ) +
      (2 : ℝ)⁻¹ ^ y * ∑ b ∈ S \ W, (y.choose b : ℝ) = 1 := by
    rw [← mul_add, hsplit, ← mul_pow]; norm_num
  linarith [htot, htail_mass, hinv_le]

end BinomialWindow

/-! ### 3. Poisson Central Window Bound -/

section PoissonWindow

/-- The central window of indices `k ∈ ℕ` within `n * sqrt lam` of `lam`. -/
noncomputable def poissonWindow (lam : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (Nat.floor (lam + (n : ℝ) * Real.sqrt lam))).filter fun k : ℕ ↦
    lam - (n : ℝ) * Real.sqrt lam ≤ (k : ℝ) ∧ (k : ℝ) ≤ lam + (n : ℝ) * Real.sqrt lam

/-- Definitional unfolding of `poissonWindow`. -/
theorem poissonWindow_def (lam : ℝ) (n : ℕ) :
    poissonWindow lam n =
      (Finset.Icc 0 (Nat.floor (lam + (n : ℝ) * Real.sqrt lam))).filter fun k : ℕ ↦
        lam - (n : ℝ) * Real.sqrt lam ≤ (k : ℝ) ∧ (k : ℝ) ≤ lam + (n : ℝ) * Real.sqrt lam := by
  rfl

/-- Membership characterization for `poissonWindow`. -/
@[simp, grind =]
theorem mem_poissonWindow (lam : ℝ) (n k : ℕ) :
    k ∈ poissonWindow lam n ↔
      lam - (n : ℝ) * Real.sqrt lam ≤ (k : ℝ) ∧ (k : ℝ) ≤ lam + (n : ℝ) * Real.sqrt lam := by
  simp only [poissonWindow, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_floor h.2, h⟩⟩

/-- `poissonWindow lam n` is a subset of `Finset.Icc 0 (Nat.floor (lam + n * sqrt lam))`. -/
lemma poissonWindow_subset_Icc (lam : ℝ) (n : ℕ) :
    poissonWindow lam n ⊆ Finset.Icc 0 (Nat.floor (lam + (n : ℝ) * Real.sqrt lam)) :=
  Finset.filter_subset _ _

private lemma hasSum_poisson_pmf (lam : ℝ) :
    HasSum (fun k : ℕ ↦ lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp lam

private lemma hasSum_poisson_first_moment (lam : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (lam ^ k / (k.factorial : ℝ))) (lam * Real.exp lam) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hshift :
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (lam ^ (k + 1) / ((k + 1).factorial : ℝ))) =
        fun k : ℕ ↦ lam * (lam ^ k / (k.factorial : ℝ)) := by
    funext k
    rw [Nat.factorial_succ, pow_succ']
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hshift]
  exact (hasSum_poisson_pmf lam).mul_left lam

private lemma hasSum_poisson_second_falling (lam : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * (lam ^ k / (k.factorial : ℝ)))
      (lam ^ 2 * Real.exp lam) := by
  rw [← hasSum_nat_add_iff' 2]
  have h0 : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * (lam ^ i / (i.factorial : ℝ)) =
      0 := by simp [Finset.sum_range_succ]
  rw [h0, sub_zero]
  have hshift :
      (fun k : ℕ ↦
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          (lam ^ (k + 2) / ((k + 2).factorial : ℝ))) =
        fun k : ℕ ↦ lam ^ 2 * (lam ^ k / (k.factorial : ℝ)) := by
    funext k
    rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ', pow_succ']
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [hshift]
  exact (hasSum_poisson_pmf lam).mul_left (lam ^ 2)

private lemma hasSum_poisson_variance (lam : ℝ) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)))
      (lam * Real.exp lam) := by
  have hcomb := ((hasSum_poisson_second_falling lam).add
    ((hasSum_poisson_first_moment lam).mul_left (1 - 2 * lam))).add
      ((hasSum_poisson_pmf lam).mul_left (lam ^ 2))
  have hfun :
      (fun k : ℕ ↦
        (k : ℝ) * ((k : ℝ) - 1) * (lam ^ k / (k.factorial : ℝ)) +
          (1 - 2 * lam) * ((k : ℝ) * (lam ^ k / (k.factorial : ℝ))) +
          lam ^ 2 * (lam ^ k / (k.factorial : ℝ))) =
        fun k : ℕ ↦ ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) :=
    funext fun k ↦ by ring
  have hsum : lam ^ 2 * Real.exp lam + (1 - 2 * lam) * (lam * Real.exp lam) +
      lam ^ 2 * Real.exp lam = lam * Real.exp lam := by ring
  rwa [hfun, hsum] at hcomb

/-- Poisson central window bound: for every `ε > 0`, there is `n₀ ≥ 1` such that for all
`n ≥ n₀` and all `lam > 0`, the central window captures at least `(1 - ε)` of the
`Poisson(lam)` probability mass. -/
theorem poisson_central_window {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ lam : ℝ, 0 < lam →
      1 - ε ≤ Real.exp (-lam) * ∑ k ∈ poissonWindow lam n, lam ^ k / (k.factorial : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  have hn₀_pos : 1 ≤ n₀ := by exact_mod_cast (one_div_pos.mpr hε).trans hn₀
  refine ⟨n₀, hn₀_pos, fun n hn lam hlam ↦ ?_⟩
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hn₀_pos.trans hn)
  have hn_gt : 1 / ε < (n : ℝ) := hn₀.trans_le (by exact_mod_cast hn)
  have hinv_le : 1 / (n : ℝ) ^ 2 ≤ ε := by
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : 1 / (n : ℝ) ≤ ε := (div_le_iff₀' (by linarith : (0 : ℝ) < (n : ℝ))).mpr
      (by have := (div_lt_iff₀ hε).mp hn_gt; linarith)
    exact (one_div_le_one_div_of_le (by linarith) hn_sq).trans h1
  let W := poissonWindow lam n
  let M₀ := Nat.floor (lam + (n : ℝ) * Real.sqrt lam) + 1
  have hW_sub : ∀ M ≥ M₀, W ⊆ Finset.range M := fun M hM k hk ↦
    Finset.mem_range.mpr (lt_of_le_of_lt
      (Finset.mem_Icc.mp (poissonWindow_subset_Icc lam n hk)).2 (Nat.lt_of_succ_le hM))
  have hvar := hasSum_poisson_variance lam
  have htail_bound : ∀ M ≥ M₀,
      ∑ k ∈ Finset.range M \ W, lam ^ k / (k.factorial : ℝ) ≤ Real.exp lam / (n : ℝ) ^ 2 := by
    intro M _
    have hpt : ∀ k ∈ Finset.range M \ W,
        (n : ℝ) ^ 2 * lam * (lam ^ k / (k.factorial : ℝ)) ≤
          ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) := by
      intro k hk
      have hkW : k ∉ W := (Finset.mem_sdiff.mp hk).2
      rw [mem_poissonWindow] at hkW
      have hdev : (n : ℝ) * Real.sqrt lam ≤ |(k : ℝ) - lam| := by
        by_cases hlow : (k : ℝ) < lam - (n : ℝ) * Real.sqrt lam
        · exact (by linarith : (n : ℝ) * Real.sqrt lam ≤ -((k : ℝ) - lam)).trans (neg_le_abs _)
        · push Not at hlow
          have hhi : lam + (n : ℝ) * Real.sqrt lam < (k : ℝ) :=
            not_le.mp fun hle ↦ hkW ⟨hlow, hle⟩
          exact (by linarith : (n : ℝ) * Real.sqrt lam ≤ (k : ℝ) - lam).trans (le_abs_self _)
      have hsq : (n : ℝ) ^ 2 * lam ≤ ((k : ℝ) - lam) ^ 2 :=
        calc (n : ℝ) ^ 2 * lam
            = ((n : ℝ) * Real.sqrt lam) ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam.le]
          _ ≤ |(k : ℝ) - lam| ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hdev 2
          _ = ((k : ℝ) - lam) ^ 2 := sq_abs _
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have hsum_tail :
        (n : ℝ) ^ 2 * lam * ∑ k ∈ Finset.range M \ W, lam ^ k / (k.factorial : ℝ) ≤
          lam * Real.exp lam :=
      calc (n : ℝ) ^ 2 * lam * ∑ k ∈ Finset.range M \ W, lam ^ k / (k.factorial : ℝ)
          = ∑ k ∈ Finset.range M \ W, (n : ℝ) ^ 2 * lam * (lam ^ k / (k.factorial : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.range M \ W, ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑' k : ℕ, ((k : ℝ) - lam) ^ 2 * (lam ^ k / (k.factorial : ℝ)) :=
            hvar.summable.sum_le_tsum _ fun _ _ ↦ by positivity
        _ = lam * Real.exp lam := hvar.tsum_eq
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 * lam := mul_pos (pow_pos (by linarith) 2) hlam
    calc ∑ k ∈ Finset.range M \ W, lam ^ k / (k.factorial : ℝ)
        ≤ (lam * Real.exp lam) / ((n : ℝ) ^ 2 * lam) := (le_div_iff₀' hden_pos).mpr hsum_tail
      _ = Real.exp lam / (n : ℝ) ^ 2 := by field_simp [hlam.ne']
  have hpart_le : ∀ M ≥ M₀,
      (∑ k ∈ Finset.range M, lam ^ k / (k.factorial : ℝ)) - Real.exp lam / (n : ℝ) ^ 2 ≤
        ∑ k ∈ W, lam ^ k / (k.factorial : ℝ) := fun M hM ↦ by
    have hsplit :
        ∑ k ∈ W, lam ^ k / (k.factorial : ℝ) +
          ∑ k ∈ Finset.range M \ W, lam ^ k / (k.factorial : ℝ) =
            ∑ k ∈ Finset.range M, lam ^ k / (k.factorial : ℝ) := by
      rw [add_comm, Finset.sum_sdiff (hW_sub M hM)]
    linarith [htail_bound M hM]
  have htend :
      Filter.Tendsto
        (fun M ↦ (∑ k ∈ Finset.range M, lam ^ k / (k.factorial : ℝ)) - Real.exp lam / (n : ℝ) ^ 2)
        Filter.atTop (nhds (Real.exp lam - Real.exp lam / (n : ℝ) ^ 2)) :=
    (hasSum_poisson_pmf lam).tendsto_sum_nat.sub tendsto_const_nhds
  have hlim_le : Real.exp lam - Real.exp lam / (n : ℝ) ^ 2 ≤
      ∑ k ∈ W, lam ^ k / (k.factorial : ℝ) :=
    le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨M₀, hpart_le⟩)
  have hmul : 1 - 1 / (n : ℝ) ^ 2 ≤
      Real.exp (-lam) * ∑ k ∈ W, lam ^ k / (k.factorial : ℝ) :=
    calc 1 - 1 / (n : ℝ) ^ 2
        = Real.exp (-lam) * (Real.exp lam - Real.exp lam / (n : ℝ) ^ 2) := by
          rw [mul_sub, mul_div_assoc', ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_div]
      _ ≤ Real.exp (-lam) * ∑ k ∈ W, lam ^ k / (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hlim_le (Real.exp_pos (-lam)).le
  linarith [hmul, hinv_le]

end PoissonWindow

/-! ### 4. Lower Bound on the Independence Partition Function via Harris / FKG -/

section PartitionFunction

open MeasureTheory

private noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩
  simp only [bernoulliBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma bernoulliBoolMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) :
    (bernoulliBoolMeasure p).real {true} = p := by
  simp [bernoulliBoolMeasure, Measure.real, ENNReal.toReal_ofReal hp0]

private lemma bernoulliBoolMeasure_real_false {p : ℝ} (hp1 : p ≤ 1) :
    (bernoulliBoolMeasure p).real {false} = 1 - p := by
  simp [bernoulliBoolMeasure, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private def edgeAvoidEvent {V : Type*} {k : ℕ} (e : V ≃ Fin k) (uv : Sym2 V) :
    Set (Fin k → Bool) :=
  {x | ∀ u ∈ uv, ∀ v ∈ uv, u ≠ v → ¬ (x (e u) = true ∧ x (e v) = true)}

private lemma isLowerSet_edgeAvoidEvent {V : Type*} {k : ℕ} (e : V ≃ Fin k) (uv : Sym2 V) :
    IsLowerSet (edgeAvoidEvent e uv) := by
  intro x y hyx hx u hu v hv huv ⟨hyu, hyv⟩
  exact hx u hu v hv huv
    ⟨Bool.eq_true_of_true_le (hyu ▸ hyx (e u)), Bool.eq_true_of_true_le (hyv ▸ hyx (e v))⟩

private lemma prod_measureReal_le_iInter {k : ℕ} (μ : Fin k → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] {ι : Type*} (E : Finset ι)
    (ev : ι → Set (Fin k → Bool)) (hev : ∀ a ∈ E, IsLowerSet (ev a)) :
    ∏ a ∈ E, (Measure.pi μ).real (ev a) ≤ (Measure.pi μ).real (⋂ a ∈ E, ev a) := by
  classical
  induction E using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ,
      probReal_univ, le_refl]
  | insert a E ha ih =>
    have hE_lower : IsLowerSet (⋂ b ∈ E, ev b) := fun x y hyx hx ↦ by
      simp only [Set.mem_iInter] at hx ⊢
      exact fun b hb ↦ hev b (Finset.mem_insert_of_mem hb) hyx (hx b hb)
    have hprod : ∏ b ∈ insert a E, (Measure.pi μ).real (ev b) =
        (Measure.pi μ).real (ev a) * ∏ b ∈ E, (Measure.pi μ).real (ev b) :=
      Finset.prod_insert ha
    have ih' := ih fun b hb ↦ hev b (Finset.mem_insert_of_mem hb)
    have hinter : (⋂ b ∈ insert a E, ev b) = ev a ∩ (⋂ b ∈ E, ev b) := by
      ext x
      simp only [Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun b hb ↦ h b (Or.inr hb)⟩,
        fun ⟨ha', hE⟩ b hb ↦ hb.elim (· ▸ ha') (hE b)⟩
    rw [hprod, hinter]
    calc (Measure.pi μ).real (ev a) * ∏ b ∈ E, (Measure.pi μ).real (ev b)
        ≤ (Measure.pi μ).real (ev a) * (Measure.pi μ).real (⋂ b ∈ E, ev b) :=
          mul_le_mul_of_nonneg_left ih' measureReal_nonneg
      _ ≤ (Measure.pi μ).real (ev a ∩ (⋂ b ∈ E, ev b)) :=
          harris_pi_decreasing μ (hev a (Finset.mem_insert_self a E)) hE_lower

/-- Lower bound on the independence partition function: for any finite graph `H`, any
`λ ∈ (0, 1/2]`, and `p = λ / (1 + λ)`,
`exp(p * |V(H)| - 2 * p^2 * |E(H)|) ≤ (1 - p^2)^|E(H)| / (1 - p)^|V(H)| ≤ ∑_{A ∈ I(H)} λ^|A|`. -/
theorem estimate_partition_function {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    Real.exp (lam / (1 + lam) * (Fintype.card V : ℝ) -
        2 * (lam / (1 + lam)) ^ 2 * (H.edgeFinset.card : ℝ)) ≤
      (1 - (lam / (1 + lam)) ^ 2) ^ H.edgeFinset.card /
        (1 - lam / (1 + lam)) ^ Fintype.card V ∧
    (1 - (lam / (1 + lam)) ^ 2) ^ H.edgeFinset.card /
        (1 - lam / (1 + lam)) ^ Fintype.card V ≤
      ∑ A ∈ H.indepFinsets, lam ^ A.card := by
  classical
  let p : ℝ := lam / (1 + lam)
  have h1lam : 0 < 1 + lam := by linarith
  have hp0 : 0 < p := div_pos hlam0 h1lam
  have hp_lt_half : p < 1 / 2 := by
    rw [show p = lam / (1 + lam) from rfl, div_lt_div_iff₀ h1lam zero_lt_two]
    linarith
  have hp1 : p < 1 := by linarith
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hp2_lt : p ^ 2 < 1 / 2 := by nlinarith
  have h1mp2 : 0 < 1 - p ^ 2 := by linarith
  have hlam_eq : p / (1 - p) = lam := by dsimp [p]; field_simp [h1lam.ne']; ring
  refine ⟨?_, ?_⟩
  · have hexp_p : Real.exp p ≤ (1 - p)⁻¹ := by
      have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      rw [Real.exp_neg] at h1
      calc Real.exp p = ((Real.exp p)⁻¹)⁻¹ := (inv_inv (Real.exp p)).symm
        _ ≤ (1 - p)⁻¹ := inv_anti₀ h1mp h1
    have hpow_v : Real.exp (p * (Fintype.card V : ℝ)) ≤ 1 / (1 - p) ^ Fintype.card V :=
      calc Real.exp (p * (Fintype.card V : ℝ))
          = Real.exp ((Fintype.card V : ℕ) * p) := by rw [mul_comm]
        _ = (Real.exp p) ^ Fintype.card V := Real.exp_nat_mul p _
        _ ≤ ((1 - p)⁻¹) ^ Fintype.card V := pow_le_pow_left₀ (Real.exp_pos p).le hexp_p _
        _ = 1 / (1 - p) ^ Fintype.card V := by rw [inv_pow, one_div]
    have hexp_e : Real.exp (-2 * p ^ 2) ≤ 1 - p ^ 2 := by
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp2)
      rw [Real.log_inv] at hlog_inv
      have hratio : (1 - p ^ 2)⁻¹ - 1 ≤ 2 * p ^ 2 := by
        rw [inv_eq_one_div, div_sub_one h1mp2.ne']
        exact (div_le_iff₀ h1mp2).mpr (by nlinarith)
      calc Real.exp (-2 * p ^ 2)
          ≤ Real.exp (Real.log (1 - p ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 - p ^ 2 := Real.exp_log h1mp2
    have hpow_e : Real.exp (-2 * p ^ 2 * (H.edgeFinset.card : ℝ)) ≤
        (1 - p ^ 2) ^ H.edgeFinset.card :=
      calc Real.exp (-2 * p ^ 2 * (H.edgeFinset.card : ℝ))
          = Real.exp ((H.edgeFinset.card : ℕ) * (-2 * p ^ 2)) := by rw [mul_comm]
        _ = (Real.exp (-2 * p ^ 2)) ^ H.edgeFinset.card := Real.exp_nat_mul _ _
        _ ≤ (1 - p ^ 2) ^ H.edgeFinset.card := pow_le_pow_left₀ (Real.exp_pos _).le hexp_e _
    calc Real.exp (p * (Fintype.card V : ℝ) - 2 * p ^ 2 * (H.edgeFinset.card : ℝ))
        = Real.exp (p * (Fintype.card V : ℝ) + (-2 * p ^ 2 * (H.edgeFinset.card : ℝ))) := by
          congr 1; ring
      _ = Real.exp (p * (Fintype.card V : ℝ)) *
            Real.exp (-2 * p ^ 2 * (H.edgeFinset.card : ℝ)) := Real.exp_add _ _
      _ ≤ (1 / (1 - p) ^ Fintype.card V) * (1 - p ^ 2) ^ H.edgeFinset.card :=
          mul_le_mul hpow_v hpow_e (Real.exp_pos _).le (by positivity)
      _ = (1 - p ^ 2) ^ H.edgeFinset.card / (1 - p) ^ Fintype.card V := by ring
  · let k := Fintype.card V
    let e : V ≃ Fin k := Fintype.equivFin V
    let ν := bernoulliBoolMeasure p
    have hν : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliBoolMeasure hp0.le hp1.le
    let μ : Fin k → Measure Bool := fun _ ↦ ν
    let P : Measure (Fin k → Bool) := Measure.pi μ
    have hP_edge : ∀ uv ∈ H.edgeFinset, P.real (edgeAvoidEvent e uv) = 1 - p ^ 2 := by
      intro uv he
      induction uv using Sym2.ind with | h a b =>
      have hab : a ≠ b := H.ne_of_adj (H.mem_edgeFinset.mp he)
      have hei : e a ≠ e b := e.injective.ne hab
      let B : Set (Fin k → Bool) := {x | x (e a) = true ∧ x (e b) = true}
      have hcompl : edgeAvoidEvent e s(a, b) = Bᶜ := by
        ext x
        simp only [edgeAvoidEvent, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_compl_iff, B]
        refine ⟨fun h ⟨ha, hb⟩ ↦ h a (Or.inl rfl) b (Or.inr rfl) hab ⟨ha, hb⟩,
          fun h u hu v hv huv ⟨hx1, hx2⟩ ↦ ?_⟩
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact h ⟨hx1, hx2⟩
        · exact h ⟨hx2, hx1⟩
        · exact huv rfl
      let t : Fin k → Set Bool := fun i ↦ if i = e a ∨ i = e b then {true} else Set.univ
      have hB_pi : B = Set.univ.pi t := by
        ext x
        simp only [B, Set.mem_ofPred_eq, Set.mem_univ_pi, t]
        refine ⟨fun ⟨ha, hb⟩ i ↦ ?_, fun h ↦
          ⟨by simpa using h (e a), by simpa using h (e b)⟩⟩
        split_ifs with hi
        · rcases hi with rfl | rfl <;> simpa
        · exact Set.mem_univ _
      have hB_meas : MeasurableSet B := by
        rw [hB_pi]
        exact MeasurableSet.univ_pi fun _ ↦ .of_discrete
      have hB_prob : P.real B = p ^ 2 := by
        rw [Measure.real, hB_pi, Measure.pi_pi, ENNReal.toReal_prod]
        have hsplit : (∏ i : Fin k, ν.real (t i)) =
            (∏ i ∈ ({e a, e b} : Finset (Fin k)), ν.real (t i)) *
              (∏ i ∈ Finset.univ \ ({e a, e b} : Finset (Fin k)), ν.real (t i)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ ({e a, e b} : Finset _))]
          congr 1
          · refine Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
          · refine Finset.prod_congr (by ext i; simp [Finset.mem_sdiff]) fun _ _ ↦ rfl
        have hpair : ∏ i ∈ ({e a, e b} : Finset (Fin k)), ν.real (t i) = p ^ 2 := by
          rw [Finset.prod_pair hei]
          simp only [t, true_or, or_true, ↓reduceIte]
          change ν.real {true} * ν.real {true} = p ^ 2
          rw [bernoulliBoolMeasure_real_true hp0.le, sq]
        have hrest : ∏ i ∈ Finset.univ \ ({e a, e b} : Finset (Fin k)), ν.real (t i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hne : ¬ (i = e a ∨ i = e b) := by
              simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using hi
            simp only [t, hne, ↓reduceIte]
            exact probReal_univ
        change (∏ i : Fin k, ν.real (t i)) = p ^ 2
        rw [hsplit, hpair, hrest, mul_one]
      rw [hcompl, measureReal_compl hB_meas, probReal_univ, hB_prob]
    have hFKG : (1 - p ^ 2) ^ H.edgeFinset.card ≤
        P.real (⋂ uv ∈ H.edgeFinset, edgeAvoidEvent e uv) := by
      have hprod := prod_measureReal_le_iInter μ H.edgeFinset (edgeAvoidEvent e)
        fun uv _ ↦ isLowerSet_edgeAvoidEvent e uv
      have heq : ∏ uv ∈ H.edgeFinset, P.real (edgeAvoidEvent e uv) =
          (1 - p ^ 2) ^ H.edgeFinset.card := by
        calc ∏ uv ∈ H.edgeFinset, P.real (edgeAvoidEvent e uv)
            = ∏ _uv ∈ H.edgeFinset, (1 - p ^ 2) := Finset.prod_congr rfl hP_edge
          _ = (1 - p ^ 2) ^ H.edgeFinset.card := Finset.prod_const _
      exact heq ▸ hprod
    let E_indep : Set (Fin k → Bool) := ⋂ uv ∈ H.edgeFinset, edgeAvoidEvent e uv
    have hE_iff : ∀ x : Fin k → Bool,
        x ∈ E_indep ↔ (Finset.univ.filter fun v ↦ x (e v) = true) ∈ H.indepFinsets := by
      intro x
      rw [SimpleGraph.mem_indepFinsets]
      simp only [E_indep, Set.mem_iInter, edgeAvoidEvent, Set.mem_ofPred_eq, Finset.coe_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hx u hu v hv huv hadj ↦
        hx s(u, v) (H.mem_edgeFinset.mpr hadj) u (by simp) v (by simp) huv ⟨hu, hv⟩,
        fun hind uv he u hu v hv huv hadj_pair ↦ ?_⟩
      induction uv using Sym2.ind with | h a b =>
      have hadj : H.Adj a b := H.mem_edgeFinset.mp he
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hind hadj_pair.1 hadj_pair.2 huv hadj
      · exact hind hadj_pair.1 hadj_pair.2 huv hadj.symm
      · exact huv rfl
    let toBool : Finset V → (Fin k → Bool) := fun A i ↦ decide (e.symm i ∈ A)
    have htoBool_inj : Function.Injective toBool := fun A₁ A₂ h ↦ by
      ext v; simpa [toBool] using congrFun h (e v)
    have hE_eq_image : E_indep = (H.indepFinsets.image toBool : Finset (Fin k → Bool)) := by
      ext x
      rw [Finset.mem_coe, Finset.mem_image, hE_iff]
      refine ⟨fun hx ↦ ⟨Finset.univ.filter fun v ↦ x (e v) = true, hx,
        by ext i; simp [toBool]⟩, fun ⟨A, hA, hx⟩ ↦ ?_⟩
      subst hx
      have heq : (Finset.univ.filter fun v ↦ toBool A (e v) = true) = A := by
        ext v; simp [toBool]
      rwa [heq]
    have hP_single : ∀ A : Finset V, P.real {toBool A} = (1 - p) ^ k * lam ^ A.card := by
      intro A
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      let A' : Finset (Fin k) := A.map e.toEmbedding
      have hA'_card : A'.card = A.card := Finset.card_map _
      have hAc_card : (Finset.univ \ A').card = k - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hA'_card]
      have hprod_split :
          (∏ i : Fin k, ν.real {toBool A i}) =
            (∏ i ∈ A', ν.real {toBool A i}) * (∏ i ∈ Finset.univ \ A', ν.real {toBool A i}) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A')]
        congr 1
        · refine Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
        · refine Finset.prod_congr (by ext i; simp [Finset.mem_sdiff]) fun _ _ ↦ rfl
      have h1 : ∏ i ∈ A', ν.real {toBool A i} = p ^ A.card :=
        calc ∏ i ∈ A', ν.real {toBool A i}
            = ∏ _i ∈ A', p := Finset.prod_congr rfl fun i hi ↦ by
              have hiA : e.symm i ∈ A := by
                rcases Finset.mem_map.mp hi with ⟨v, hv, rfl⟩
                simpa using hv
              simp only [toBool, hiA, decide_true]
              dsimp only [ν]
              exact bernoulliBoolMeasure_real_true hp0.le
          _ = p ^ A'.card := Finset.prod_const _
          _ = p ^ A.card := by rw [hA'_card]
      have h2 : ∏ i ∈ Finset.univ \ A', ν.real {toBool A i} = (1 - p) ^ (k - A.card) :=
        calc ∏ i ∈ Finset.univ \ A', ν.real {toBool A i}
            = ∏ _i ∈ Finset.univ \ A', (1 - p) := Finset.prod_congr rfl fun i hi ↦ by
              have hiA : e.symm i ∉ A := fun hmem ↦ (Finset.mem_sdiff.mp hi).2
                (Finset.mem_map.mpr ⟨e.symm i, hmem, e.apply_symm_apply i⟩)
              simp only [toBool, hiA, decide_false]
              dsimp only [ν]
              exact bernoulliBoolMeasure_real_false hp1.le
          _ = (1 - p) ^ (Finset.univ \ A').card := Finset.prod_const _
          _ = (1 - p) ^ (k - A.card) := by rw [hAc_card]
      have hp_eq : p = lam * (1 - p) := (div_eq_iff h1mp.ne').mp hlam_eq
      have hpA : p ^ A.card = lam ^ A.card * (1 - p) ^ A.card := by
        rw [← mul_pow]; congr 1
      change (∏ i : Fin k, ν.real {toBool A i}) = _
      rw [hprod_split, h1, h2, hpA, mul_assoc, ← pow_add,
        Nat.add_sub_of_le A.card_le_univ, mul_comm]
    have hP_E : P.real E_indep = (1 - p) ^ k * ∑ A ∈ H.indepFinsets, lam ^ A.card := by
      have hsum : P E_indep = ∑ x ∈ H.indepFinsets.image toBool, P {x} := by
        rw [hE_eq_image, ← sum_measure_singleton]
      rw [Measure.real, hsum, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
        Finset.sum_image (fun a _ b _ hab ↦ htoBool_inj hab)]
      calc ∑ A ∈ H.indepFinsets, P.real {toBool A}
          = ∑ A ∈ H.indepFinsets, (1 - p) ^ k * lam ^ A.card :=
            Finset.sum_congr rfl fun A _ ↦ hP_single A
        _ = (1 - p) ^ k * ∑ A ∈ H.indepFinsets, lam ^ A.card := (Finset.mul_sum _ _ _).symm
    rw [hP_E] at hFKG
    exact (div_le_iff₀' (pow_pos h1mp k)).mpr hFKG

end PartitionFunction

end Papers.arxiv_2310_02747
