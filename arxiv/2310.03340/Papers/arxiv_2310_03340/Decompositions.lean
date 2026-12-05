module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Gupta, Sugata Mandal, "Constant rank
   subspaces of alternating bilinear forms from Galois Theory", arXiv:2310.03340,
   https://arxiv.org/abs/2310.03340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Papers.arxiv_2310_03340.SkewForms

import Mathlib.RingTheory.Trace.Basic

/-!
# Direct-Sum Decompositions of Alternating Forms

This module establishes the internal direct-sum decompositions of $\mathrm{Alt}_K(L)$ into
subspaces $A^\sigma$ for a finite Galois field extension $L / K$ (Section 1 of Ashish Gupta and
Sugata Mandal, *Constant rank subspaces of alternating bilinear forms from Galois Theory*,
`arXiv:2310.03340v1`, summarizing `[GQ09]`).

## Main declarations

* `Papers.«arxiv-2310.03340».iSupIndep_skewSubspace`
* `Papers.«arxiv-2310.03340».directSum_isInternal_altSubmodule_of_cover`
* `Papers.«arxiv-2310.03340».odd_directSum_isInternal_of_reps`
* `Papers.«arxiv-2310.03340».exists_odd_directSum_isInternal`
* `Papers.«arxiv-2310.03340».even_directSum_isInternal_of_reps`
* `Papers.«arxiv-2310.03340».exists_even_directSum_isInternal`
* `Papers.«arxiv-2310.03340».cyclic_even_directSum_isInternal`

## Source correspondence

* Section 1 (`\label{odd decomposition}`, `\eqref{odd direct decom}`, `\eqref{ev decompose}`,
  `\eqref{ dcmpstn for cyclic}`): `odd_directSum_isInternal_of_reps`,
  `exists_odd_directSum_isInternal`, `even_directSum_isInternal_of_reps`,
  `exists_even_directSum_isInternal`, `cyclic_even_directSum_isInternal`.

-/

public section

namespace Papers.arxiv_2310_03340

section GaloisDecompositions

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **Linear independence of distinct inverse-pair subspaces**: for any family
$\theta : \iota \to \mathrm{Gal}(L / K)$ with $\theta_i \neq \theta_j$ and
$\theta_i \neq \theta_j^{-1}$ for $i \neq j$, the subspaces $A^{\theta_i}$ are independent in
$\mathrm{Alt}_K(L)$. -/
theorem iSupIndep_skewSubspace {ι : Type*} (θ : ι → (L ≃ₐ[K] L))
    (hpair : ∀ ⦃i j : ι⦄, i ≠ j → θ i ≠ θ j ∧ θ i ≠ (θ j)⁻¹) :
    iSupIndep (fun i ↦ skewSubspace K L (θ i)) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum i hi
  have hex : ∀ j : ι, ∃ b : L, j ∈ s → skewForm K L (θ j) b = f j := fun j ↦
    if hj : j ∈ s then
      let ⟨b, hb⟩ := hf j hj
      ⟨b, fun _ ↦ hb⟩
    else ⟨0, fun h ↦ absurd h hj⟩
  choose b hb using hex
  have htrace : ∀ x : L,
      ∑ j ∈ s, ((θ j)⁻¹ (b j) * (θ j)⁻¹ x - b j * θ j x) = 0 := by
    intro x
    refine (_root_.traceForm_nondegenerate K L).1 _ fun y ↦ ?_
    have h0 : ((∑ j ∈ s, f j : LinearMap.BilinMap.altSubmodule K L K) :
        LinearMap.BilinForm K L) x y = 0 := by
      rw [hsum]
      rfl
    have hsum_eval : ∑ j ∈ s, ((f j : LinearMap.BilinMap.altSubmodule K L K) :
        LinearMap.BilinForm K L) x y = 0 := by
      simpa [Submodule.coe_sum, LinearMap.coe_sum, Finset.sum_apply] using h0
    rw [Algebra.traceForm_apply, Finset.sum_mul, map_sum, ← hsum_eval]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← hb j hj, skewForm_apply_eq_traceForm, Algebra.traceForm_apply]
  let s₁ := s.filter (fun j ↦ (θ j) ^ 2 ≠ 1)
  let s₂ := s.filter (fun j ↦ (θ j) ^ 2 = 1)
  let ι' := s₁ ⊕ s₁ ⊕ s₂
  let γ : ι' → (L →ₐ[K] L) := fun
    | Sum.inl j => ((θ j.1)⁻¹ : L ≃ₐ[K] L)
    | Sum.inr (Sum.inl j) => (θ j.1 : L ≃ₐ[K] L)
    | Sum.inr (Sum.inr j) => (θ j.1 : L ≃ₐ[K] L)
  have hsq_inv : ∀ j : ι, (θ j) ^ 2 = 1 → (θ j)⁻¹ = θ j := fun j hj ↦ by
    have : θ j * θ j = 1 := by simpa [sq] using hj
    exact (eq_inv_of_mul_eq_one_left this).symm
  have hγ_inj : Function.Injective γ := by
    rintro (j₁ | j₁ | j₁) (j₂ | j₂ | j₂) h <;> simp only [γ] at h
    · refine congrArg Sum.inl (Subtype.ext ?_)
      by_contra hne
      exact (hpair hne).1 (inv_inj.mp (AlgEquiv.coe_toAlgHom_injective h))
    · exfalso
      have heq := AlgEquiv.coe_toAlgHom_injective h
      by_cases h12 : j₁.1 = j₂.1
      · rw [← h12] at heq
        have hsq1 : (θ j₁.1) ^ 2 = 1 := by
          calc (θ j₁.1) ^ 2 = θ j₁.1 * θ j₁.1 := sq _
            _ = θ j₁.1 * (θ j₁.1)⁻¹ := by conv_rhs => rw [heq]
            _ = 1 := mul_inv_cancel _
        exact (Finset.mem_filter.mp j₁.2).2 hsq1
      · exact (hpair h12).2 (by rw [← congrArg Inv.inv heq, inv_inv])
    · exfalso
      have heq := AlgEquiv.coe_toAlgHom_injective h
      have hj2 := (Finset.mem_filter.mp j₂.2).2
      rw [← hsq_inv j₂.1 hj2] at heq
      by_cases h12 : j₁.1 = j₂.1
      · have hj1 := (Finset.mem_filter.mp j₁.2).2
        rw [h12] at hj1
        exact hj1 hj2
      · exact (hpair h12).1 (inv_inj.mp heq)
    · exfalso
      have heq := AlgEquiv.coe_toAlgHom_injective h
      by_cases h12 : j₁.1 = j₂.1
      · rw [h12] at heq
        have hsq2 : (θ j₂.1) ^ 2 = 1 := by
          calc (θ j₂.1) ^ 2 = θ j₂.1 * θ j₂.1 := sq _
            _ = θ j₂.1 * (θ j₂.1)⁻¹ := by conv_rhs => rw [← heq]
            _ = 1 := mul_inv_cancel _
        exact (Finset.mem_filter.mp j₂.2).2 hsq2
      · exact (hpair h12).2 heq
    · refine congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext ?_)
      by_contra hne
      exact (hpair hne).1 (AlgEquiv.coe_toAlgHom_injective h)
    · exfalso
      have heq := AlgEquiv.coe_toAlgHom_injective h
      by_cases h12 : j₁.1 = j₂.1
      · have hj1 := (Finset.mem_filter.mp j₁.2).2
        rw [h12] at hj1
        exact hj1 (Finset.mem_filter.mp j₂.2).2
      · exact (hpair h12).1 heq
    · exfalso
      have heq := AlgEquiv.coe_toAlgHom_injective h
      have hj1 := (Finset.mem_filter.mp j₁.2).2
      rw [← hsq_inv j₁.1 hj1] at heq
      by_cases h12 : j₁.1 = j₂.1
      · have hj2 := (Finset.mem_filter.mp j₂.2).2
        rw [← h12] at hj2
        exact hj2 hj1
      · exact (hpair h12).1 (inv_inj.mp heq)
    · exfalso
      have heq := AlgEquiv.coe_toAlgHom_injective h
      by_cases h12 : j₁.1 = j₂.1
      · have hj2 := (Finset.mem_filter.mp j₂.2).2
        rw [← h12] at hj2
        exact hj2 (Finset.mem_filter.mp j₁.2).2
      · exact (hpair h12).1 heq
    · refine congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext ?_)
      by_contra hne
      exact (hpair hne).1 (AlgEquiv.coe_toAlgHom_injective h)
  let c : ι' → L := fun
    | Sum.inl j => (θ j.1)⁻¹ (b j.1)
    | Sum.inr (Sum.inl j) => -b j.1
    | Sum.inr (Sum.inr j) => θ j.1 (b j.1) - b j.1
  have hli := (linearIndependent_algHom_toLinearMap K L L).comp γ hγ_inj
  have hcomb : (∑ p : ι', c p • (γ p).toLinearMap) = 0 := by
    ext x
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply]
    have hsplit : ∑ p : ι', c p * γ p x =
        (∑ j : s₁, ((θ j.1)⁻¹ (b j.1) * (θ j.1)⁻¹ x - b j.1 * θ j.1 x)) +
        ∑ j : s₂, (θ j.1 (b j.1) - b j.1) * θ j.1 x := by
      simp only [ι', Fintype.sum_sum_type, c, γ, AlgEquiv.coe_toAlgHom]
      rw [← add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_mul, ← sub_eq_add_neg]
    have hs_eq : (∑ j ∈ s, ((θ j)⁻¹ (b j) * (θ j)⁻¹ x - b j * θ j x)) =
        (∑ j : s₁, ((θ j.1)⁻¹ (b j.1) * (θ j.1)⁻¹ x - b j.1 * θ j.1 x)) +
        ∑ j : s₂, (θ j.1 (b j.1) - b j.1) * θ j.1 x := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ (θ j) ^ 2 ≠ 1)]
      congr 1
      · exact (Finset.sum_coe_sort s₁ (fun j ↦ (θ j)⁻¹ (b j) * (θ j)⁻¹ x - b j * θ j x)).symm
      · have hs2' : s.filter (fun j ↦ ¬ (θ j) ^ 2 ≠ 1) = s₂ := by
          ext j; simp [s₂]
        rw [hs2',
          ← Finset.sum_coe_sort s₂ (fun j ↦ (θ j)⁻¹ (b j) * (θ j)⁻¹ x - b j * θ j x)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsq_inv j.1 (Finset.mem_filter.mp j.2).2, sub_mul]
    simp only [AlgHom.toLinearMap_apply]
    rw [hsplit, ← hs_eq]
    exact htrace x
  have hzero := Fintype.linearIndependent_iff.mp hli c hcomb
  by_cases hisq : (θ i) ^ 2 = 1
  · have hi2 : i ∈ s₂ := Finset.mem_filter.mpr ⟨hi, hisq⟩
    have hc0 := hzero (Sum.inr (Sum.inr ⟨i, hi2⟩))
    simp only [c, sub_eq_zero] at hc0
    rw [← hb i hi, skewForm_eq_zero_iff_of_sq_eq_one hisq]
    exact hc0
  · have hi1 : i ∈ s₁ := Finset.mem_filter.mpr ⟨hi, hisq⟩
    have hc0 := hzero (Sum.inr (Sum.inl ⟨i, hi1⟩))
    simp only [c, neg_eq_zero] at hc0
    rw [← hb i hi, hc0, ← skewFormMap_apply, map_zero]

/-- **Master internal direct-sum decomposition**: if a finite family
$\theta : \iota \to \mathrm{Gal}(L / K)$ consists of non-identity automorphisms covering
$\mathrm{Gal}(L / K) \setminus \{1\}$ up to inversion with no repetitions or inverse collisions,
then $\mathrm{Alt}_K(L) = \bigoplus_{i \in \iota} A^{\theta_i}$. -/
theorem directSum_isInternal_altSubmodule_of_cover {ι : Type*} [Finite ι] [DecidableEq ι]
    (θ : ι → (L ≃ₐ[K] L)) (hne : ∀ i, θ i ≠ 1)
    (hpair : ∀ ⦃i j : ι⦄, i ≠ j → θ i ≠ θ j ∧ θ i ≠ (θ j)⁻¹)
    (hcov : ∀ g : L ≃ₐ[K] L, g ≠ 1 → ∃ i, g = θ i ∨ g = (θ i)⁻¹) :
    DirectSum.IsInternal (fun i ↦ skewSubspace K L (θ i)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hind := iSupIndep_skewSubspace (K := K) (L := L) θ hpair
  let ι₁ := {i : ι // (θ i) ^ 2 = 1}
  let ι₂ := {i : ι // (θ i) ^ 2 ≠ 1}
  let G₁ := {g : L ≃ₐ[K] L // g ≠ 1}
  let Φ : ι₁ ⊕ ι₂ ⊕ ι₂ → G₁ := fun
    | Sum.inl i => ⟨θ i.1, hne i.1⟩
    | Sum.inr (Sum.inl j) => ⟨θ j.1, hne j.1⟩
    | Sum.inr (Sum.inr j) => ⟨(θ j.1)⁻¹, by simp [hne j.1]⟩
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro (i₁ | j₁ | j₁) (i₂ | j₂ | j₂) h
      all_goals
        simp only [Φ] at h
        replace h := congrArg Subtype.val h
      · exact congrArg Sum.inl (Subtype.ext (by
          by_contra hneq; exact (hpair hneq).1 h))
      · exfalso; by_cases hneq : i₁.1 = j₂.1
        · have hi1 := i₁.2; rw [hneq] at hi1; exact j₂.2 hi1
        · exact (hpair hneq).1 h
      · exfalso; by_cases hneq : i₁.1 = j₂.1
        · have hi1 := i₁.2; rw [hneq] at hi1; exact j₂.2 hi1
        · exact (hpair hneq).2 h
      · exfalso; by_cases hneq : j₁.1 = i₂.1
        · have hj1 := j₁.2; rw [hneq] at hj1; exact hj1 i₂.2
        · exact (hpair hneq).1 h
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (by
          by_contra hneq; exact (hpair hneq).1 h))
      · exfalso; by_cases hneq : j₁.1 = j₂.1
        · rw [hneq] at h
          exact j₂.2 (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr h)
        · exact (hpair hneq).2 h
      · exfalso; by_cases hneq : j₁.1 = i₂.1
        · have hj1 := j₁.2; rw [hneq] at hj1; exact hj1 i₂.2
        · have hinv := congrArg Inv.inv h
          simp only [inv_inv] at hinv
          have hsq : (θ i₂.1)⁻¹ = θ i₂.1 :=
            (eq_inv_of_mul_eq_one_left (by simpa [sq] using i₂.2)).symm
          exact (hpair hneq).2 hinv
      · exfalso; by_cases hneq : j₁.1 = j₂.1
        · rw [← hneq] at h
          exact j₁.2 (by rw [sq]; exact mul_eq_one_iff_inv_eq.mpr h)
        · have h' := congrArg Inv.inv h
          simp only [inv_inv] at h'
          exact (hpair hneq).2 h'
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (by
          by_contra hneq; exact (hpair hneq).1 (inv_inj.mp h)))
    · rintro ⟨g, hg⟩
      obtain ⟨i, hi | hi⟩ := hcov g hg
      · by_cases hsq : (θ i) ^ 2 = 1
        · exact ⟨Sum.inl ⟨i, hsq⟩, Subtype.ext hi.symm⟩
        · exact ⟨Sum.inr (Sum.inl ⟨i, hsq⟩), Subtype.ext hi.symm⟩
      · by_cases hsq : (θ i) ^ 2 = 1
        · have hinv : (θ i)⁻¹ = θ i :=
            (eq_inv_of_mul_eq_one_left (by simpa [sq] using hsq)).symm
          exact ⟨Sum.inl ⟨i, hsq⟩, Subtype.ext (by simp only [Φ]; rw [← hinv, hi])⟩
        · exact ⟨Sum.inr (Sum.inr ⟨i, hsq⟩), Subtype.ext hi.symm⟩
  have hcardG1 : Fintype.card G₁ = Module.finrank K L - 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (L ≃ₐ[K] L))) (p := fun g ↦ g ≠ 1)
    have h1 : (Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ ¬ g ≠ 1)).card = 1 := by
      have : Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ ¬ g ≠ 1) = {1} := by ext g; simp
      rw [this, Finset.card_singleton]
    have hG1 : Fintype.card G₁ = (Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ g ≠ 1)).card :=
      Fintype.card_subtype _
    have hcard_aut : Fintype.card (L ≃ₐ[K] L) = Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    rw [← hG1, h1, Finset.card_univ, hcard_aut] at h
    omega
  have hcard_sum : Fintype.card ι₁ + 2 * Fintype.card ι₂ = Module.finrank K L - 1 := by
    have h := Fintype.card_of_bijective hΦ_bij
    rw [Fintype.card_sum, Fintype.card_sum, hcardG1] at h
    omega
  have hfin_two : ∀ i : ι, 2 * Module.finrank K (skewSubspace K L (θ i)) =
      if (θ i) ^ 2 = 1 then Module.finrank K L else 2 * Module.finrank K L := by
    intro i
    split_ifs with hsq
    · have hord : orderOf (θ i) = 2 := orderOf_eq_prime hsq (hne i)
      rw [finrank_skewSubspace_of_orderOf_eq_two (θ i) hord]
      have hdvd : 2 ∣ Module.finrank K L := by
        rw [← hord, ← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card]
        exact orderOf_dvd_card
      exact Nat.mul_div_cancel' hdvd
    · rw [finrank_skewSubspace_of_sq_ne_one (θ i) hsq]
  have hsum_two : 2 * ∑ i : ι, Module.finrank K (skewSubspace K L (θ i)) =
      (Module.finrank K L - 1) * Module.finrank K L := by
    rw [Finset.mul_sum]
    have hsplit : ∑ i : ι, 2 * Module.finrank K (skewSubspace K L (θ i)) =
        ∑ i : ι, (if (θ i) ^ 2 = 1 then Module.finrank K L else 2 * Module.finrank K L) :=
      Finset.sum_congr rfl fun i _ ↦ hfin_two i
    rw [hsplit]
    have hite : ∑ i : ι, (if (θ i) ^ 2 = 1 then Module.finrank K L else 2 * Module.finrank K L) =
        Fintype.card ι₁ * Module.finrank K L + Fintype.card ι₂ * (2 * Module.finrank K L) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      simp [ι₁, ι₂, Fintype.card_subtype]
    rw [hite]
    calc Fintype.card ι₁ * Module.finrank K L + Fintype.card ι₂ * (2 * Module.finrank K L)
        = (Fintype.card ι₁ + 2 * Fintype.card ι₂) * Module.finrank K L := by ring
      _ = (Module.finrank K L - 1) * Module.finrank K L := by rw [hcard_sum]
  have hsum_fin : ∑ i : ι, Module.finrank K (skewSubspace K L (θ i)) =
      Module.finrank K (LinearMap.BilinMap.altSubmodule K L K) := by
    rw [finrank_altSubmodule_eq_choose, Nat.choose_two_right]
    have hmul_eq : (Module.finrank K L - 1) * Module.finrank K L =
        Module.finrank K L * (Module.finrank K L - 1) := mul_comm _ _
    have h2 : 2 * ∑ i : ι, Module.finrank K (skewSubspace K L (θ i)) =
        2 * (Module.finrank K L * (Module.finrank K L - 1) / 2) := by
      rw [hsum_two, hmul_eq]
      symm
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    exact Nat.mul_left_cancel two_pos h2
  have hfin_sup : Module.finrank K ↥(⨆ i, skewSubspace K L (θ i)) =
      Module.finrank K (LinearMap.BilinMap.altSubmodule K L K) := by
    have : ∀ i : ι, Module.Free K ↥(skewSubspace K L (θ i)) := fun i ↦
      Module.Free.of_divisionRing K ↥(skewSubspace K L (θ i))
    have : ∀ i : ι, Module.Finite K ↥(skewSubspace K L (θ i)) := fun _ ↦ inferInstance
    rw [← DirectSum.range_coeLinearMap,
      LinearMap.finrank_range_of_inj (f := DirectSum.coeLinearMap _) hind.dfinsupp_lsum_injective,
      Module.finrank_directSum]
    exact hsum_fin
  have htop : (⨆ i, skewSubspace K L (θ i)) = ⊤ := Submodule.eq_top_of_finrank_eq hfin_sup
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

/-- **Theorem 1 (`[GQ09]`) for a given system of representatives**: when `[L : K]` is odd and
`σs : Fin m → Gal(L/K)` represents the inverse pairs in `Gal(L/K) \ {1}`, `Alt_K(L)` is the
internal direct sum of `skewSubspace K L (σs i)`, each of dimension `[L : K]` and constant rank
`[L : K] - [L : K] / orderOf (σs i)`. -/
theorem odd_directSum_isInternal_of_reps (hodd : Odd (Module.finrank K L)) {m : ℕ}
    (σs : Fin m → (L ≃ₐ[K] L)) (hne : ∀ i, σs i ≠ 1)
    (hpair : ∀ ⦃i j : Fin m⦄, i ≠ j → σs i ≠ σs j ∧ σs i ≠ (σs j)⁻¹)
    (hcov : ∀ g : L ≃ₐ[K] L, g ≠ 1 → ∃ i, g = σs i ∨ g = (σs i)⁻¹) :
    DirectSum.IsInternal (fun i ↦ skewSubspace K L (σs i)) ∧
      (∀ i, Module.finrank K (skewSubspace K L (σs i)) = Module.finrank K L ∧
        IsConstRankSubspace (Module.finrank K L - Module.finrank K L / orderOf (σs i))
          (skewSubspace K L (σs i))) := by
  refine ⟨directSum_isInternal_altSubmodule_of_cover σs hne hpair hcov, fun i ↦ ?_⟩
  have hord_dvd : orderOf (σs i) ∣ Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hord_odd : Odd (orderOf (σs i)) := hodd.of_dvd_nat hord_dvd
  have hsq : (σs i) ^ 2 ≠ 1 := by
    intro h
    have hdvd : orderOf (σs i) ∣ 2 := orderOf_dvd_of_pow_eq_one h
    have hgt : 1 < orderOf (σs i) := by
      have h0 : 0 < orderOf (σs i) := orderOf_pos _
      have h1 : orderOf (σs i) ≠ 1 := fun h1 ↦ hne i (orderOf_eq_one_iff.mp h1)
      omega
    have h2 : orderOf (σs i) = 2 := by
      have hle := Nat.le_of_dvd two_pos hdvd
      omega
    rw [h2] at hord_odd
    exact Nat.not_odd_iff_even.mpr even_two hord_odd
  exact ⟨finrank_skewSubspace_of_sq_ne_one (σs i) hsq,
    isConstRankSubspace_skewSubspace_of_odd_orderOf (σs i) hord_odd⟩

/-- **Theorem 1 (`[GQ09]`)**: whenever `[L : K]` is odd, there exists a family of `(n - 1) / 2`
non-identity automorphisms giving an internal direct-sum decomposition of `Alt_K(L)` into
constant-rank subspaces $A^{\sigma_i}$ of dimension `[L : K]` and rank
`[L : K] - [L : K] / orderOf (σ_i)`. -/
theorem exists_odd_directSum_isInternal (hodd : Odd (Module.finrank K L)) :
    ∃ σs : Fin ((Module.finrank K L - 1) / 2) → (L ≃ₐ[K] L),
      (∀ i, σs i ≠ 1) ∧
      (∀ ⦃i j⦄, i ≠ j → σs i ≠ σs j ∧ σs i ≠ (σs j)⁻¹) ∧
      DirectSum.IsInternal (fun i ↦ skewSubspace K L (σs i)) ∧
      (∀ i, Module.finrank K (skewSubspace K L (σs i)) = Module.finrank K L ∧
        IsConstRankSubspace (Module.finrank K L - Module.finrank K L / orderOf (σs i))
          (skewSubspace K L (σs i))) := by
  classical
  let : LinearOrder (L ≃ₐ[K] L) := linearOrderOfSTO WellOrderingRel
  let S : Finset (L ≃ₐ[K] L) := Finset.univ.filter (fun g ↦ g < g⁻¹)
  have hsq_ne : ∀ g : L ≃ₐ[K] L, g ≠ 1 → g ^ 2 ≠ 1 := fun g hg hsq ↦ by
    have hdvd : orderOf g ∣ Module.finrank K L := by
      rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    have hg_odd : Odd (orderOf g) := hodd.of_dvd_nat hdvd
    have hg2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hgt : 1 < orderOf g := by
      have := orderOf_pos g
      have h1 : orderOf g ≠ 1 := fun h ↦ hg (orderOf_eq_one_iff.mp h)
      omega
    have h2 : orderOf g = 2 := by
      have := Nat.le_of_dvd two_pos hg2
      omega
    rw [h2] at hg_odd
    exact Nat.not_odd_iff_even.mpr even_two hg_odd
  have hmem_ne : ∀ g ∈ S, g ≠ 1 := fun g hg h1 ↦ by
    rw [Finset.mem_filter] at hg
    simp [h1] at hg
  have hmem_pair : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ → g₁ ≠ g₂⁻¹ := by
    intro g₁ hg₁ g₂ hg₂ _ hinv
    rw [Finset.mem_filter] at hg₁ hg₂
    have h1 : g₁ < g₂ := by simpa [hinv] using hg₁.2
    have h2 : g₂ < g₁ := by simpa [hinv] using hg₂.2
    exact lt_asymm h1 h2
  have hcov_S : ∀ g : L ≃ₐ[K] L, g ≠ 1 → ∃ h ∈ S, g = h ∨ g = h⁻¹ := by
    intro g hg
    have hne_inv : g ≠ g⁻¹ := fun h ↦ hsq_ne g hg (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr h)
    rcases lt_or_gt_of_ne hne_inv with hlt | hgt
    · exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hlt⟩, Or.inl rfl⟩
    · exact ⟨g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ g⁻¹, by simpa using hgt⟩, Or.inr (by simp)⟩
  let invS : Finset (L ≃ₐ[K] L) := S.image Inv.inv
  have hdisj : Disjoint S invS := by
    rw [Finset.disjoint_left]
    intro g hgS hgI
    rw [Finset.mem_image] at hgI
    rcases hgI with ⟨h, hhS, rfl⟩
    rw [Finset.mem_filter] at hgS hhS
    exact lt_asymm (by simpa using hgS.2) hhS.2
  have hunion : S ∪ invS = Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ g ≠ 1) := by
    ext g
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hg | hg)
      · exact hmem_ne g hg
      · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
        simp [hmem_ne h hh]
    · intro hg
      obtain ⟨h, hh, rfl | rfl⟩ := hcov_S g hg
      · exact Or.inl hh
      · exact Or.inr (Finset.mem_image.mpr ⟨h, hh, rfl⟩)
  have hcard_S : S.card = (Module.finrank K L - 1) / 2 := by
    have hcard_inv : invS.card = S.card := Finset.card_image_of_injective S inv_injective
    have hcard_u : (S ∪ invS).card = 2 * S.card := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_inv, two_mul]
    have hcard_filt : (Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ g ≠ 1)).card =
        Module.finrank K L - 1 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (L ≃ₐ[K] L)))
        (p := fun g ↦ g ≠ 1)
      have h1 : (Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ ¬ g ≠ 1)).card = 1 := by
        have : Finset.univ.filter (fun g : L ≃ₐ[K] L ↦ ¬ g ≠ 1) = {1} := by
          ext g; simp
        rw [this, Finset.card_singleton]
      rw [h1, Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at h
      omega
    rw [hunion, hcard_filt] at hcard_u
    omega
  let e : S ≃ Fin ((Module.finrank K L - 1) / 2) := Finset.equivFinOfCardEq hcard_S
  let σs : Fin ((Module.finrank K L - 1) / 2) → (L ≃ₐ[K] L) := fun i ↦ (e.symm i).1
  have hne : ∀ i, σs i ≠ 1 := fun i ↦ hmem_ne (e.symm i).1 (e.symm i).2
  have hpair : ∀ ⦃i j⦄, i ≠ j → σs i ≠ σs j ∧ σs i ≠ (σs j)⁻¹ := by
    intro i j hij
    have hne_s : (e.symm i).1 ≠ (e.symm j).1 := fun h ↦
      hij (e.symm.injective (Subtype.ext h))
    exact ⟨hne_s, hmem_pair _ (e.symm i).2 _ (e.symm j).2 hne_s⟩
  have hcov : ∀ g : L ≃ₐ[K] L, g ≠ 1 → ∃ i, g = σs i ∨ g = (σs i)⁻¹ := by
    intro g hg
    obtain ⟨h, hh, hgh⟩ := hcov_S g hg
    exact ⟨e ⟨h, hh⟩, by simpa [σs] using hgh⟩
  obtain ⟨hdec, hprops⟩ := odd_directSum_isInternal_of_reps hodd σs hne hpair hcov
  exact ⟨σs, hne, hpair, hdec, hprops⟩

/-- **Theorem 2 (`[GQ09]`) for a given system of involutions and inverse pairs**: in any finite
Galois extension `L / K` of even degree, given the involutions `τs` and inverse-pair
representatives `σs`, `Alt_K(L)` decomposes as the internal direct sum of the $n$-subspaces
$B^i = A^{\tau_i}$ (of dimension $n/2$) and the $n$-dimensional subspaces $A^{\sigma_j}$ (which are
$(n - n / \mathrm{ord}(\sigma_j))$-subspaces whenever $\mathrm{ord}(\sigma_j)$ is odd). -/
theorem even_directSum_isInternal_of_reps {k m : ℕ}
    (τs : Fin k → (L ≃ₐ[K] L)) (σs : Fin m → (L ≃ₐ[K] L))
    (hτ_ord : ∀ i, orderOf (τs i) = 2)
    (hσ_sq : ∀ j, (σs j) ^ 2 ≠ 1)
    (hpair : ∀ ⦃a b : Fin k ⊕ Fin m⦄, a ≠ b →
      Sum.elim τs σs a ≠ Sum.elim τs σs b ∧ Sum.elim τs σs a ≠ (Sum.elim τs σs b)⁻¹)
    (hcov : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      ∃ a : Fin k ⊕ Fin m, g = Sum.elim τs σs a ∨ g = (Sum.elim τs σs a)⁻¹) :
    DirectSum.IsInternal (Sum.elim (fun i ↦ skewSubspace K L (τs i))
        (fun j ↦ skewSubspace K L (σs j))) ∧
      (∀ i, Module.finrank K (skewSubspace K L (τs i)) = Module.finrank K L / 2 ∧
        IsConstRankSubspace (Module.finrank K L) (skewSubspace K L (τs i))) ∧
      (∀ j, Module.finrank K (skewSubspace K L (σs j)) = Module.finrank K L ∧
        (Odd (orderOf (σs j)) →
          IsConstRankSubspace (Module.finrank K L - Module.finrank K L / orderOf (σs j))
            (skewSubspace K L (σs j)))) := by
  have hne : ∀ a : Fin k ⊕ Fin m, Sum.elim τs σs a ≠ 1 := by
    rintro (i | j)
    · intro h1
      simp only [Sum.elim_inl] at h1
      have h := hτ_ord i
      rw [h1, orderOf_one] at h
      omega
    · intro h1
      simp only [Sum.elim_inr] at h1
      exact hσ_sq j (by rw [h1, one_pow])
  have hsub_eq : (fun a : Fin k ⊕ Fin m ↦ skewSubspace K L (Sum.elim τs σs a)) =
      Sum.elim (fun i ↦ skewSubspace K L (τs i)) (fun j ↦ skewSubspace K L (σs j)) := by
    ext a f
    cases a <;> rfl
  refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← hsub_eq]
    exact directSum_isInternal_altSubmodule_of_cover (Sum.elim τs σs) hne hpair hcov
  · exact ⟨finrank_skewSubspace_of_orderOf_eq_two (τs i) (hτ_ord i),
      isConstRankSubspace_skewSubspace_of_orderOf_eq_two (τs i) (hτ_ord i)⟩
  · exact ⟨finrank_skewSubspace_of_sq_ne_one (σs j) (hσ_sq j), fun hodd ↦
      isConstRankSubspace_skewSubspace_of_odd_orderOf (σs j) hodd⟩

/-- **Theorem 2 (`[GQ09]`)**: whenever `[L : K]` is even, `Gal(L/K) \ {1}` splits into `k ≥ 1`
involutions `τs` and inverse pairs `σs` yielding an internal direct-sum decomposition of
`Alt_K(L)`. -/
theorem exists_even_directSum_isInternal (heven : Even (Module.finrank K L)) :
    ∃ (k m : ℕ) (τs : Fin k → (L ≃ₐ[K] L)) (σs : Fin m → (L ≃ₐ[K] L)),
      0 < k ∧
      1 + k + 2 * m = Module.finrank K L ∧
      (∀ i, orderOf (τs i) = 2) ∧
      (∀ j, (σs j) ^ 2 ≠ 1) ∧
      DirectSum.IsInternal (Sum.elim (fun i ↦ skewSubspace K L (τs i))
        (fun j ↦ skewSubspace K L (σs j))) ∧
      (∀ i, Module.finrank K (skewSubspace K L (τs i)) = Module.finrank K L / 2 ∧
        IsConstRankSubspace (Module.finrank K L) (skewSubspace K L (τs i))) ∧
      (∀ j, Module.finrank K (skewSubspace K L (σs j)) = Module.finrank K L ∧
        (Odd (orderOf (σs j)) →
          IsConstRankSubspace (Module.finrank K L - Module.finrank K L / orderOf (σs j))
            (skewSubspace K L (σs j)))) := by
  classical
  let : LinearOrder (L ≃ₐ[K] L) := linearOrderOfSTO WellOrderingRel
  let T : Finset (L ≃ₐ[K] L) := Finset.univ.filter (fun g ↦ g ≠ 1 ∧ g ^ 2 = 1)
  let S : Finset (L ≃ₐ[K] L) := Finset.univ.filter (fun g ↦ g ^ 2 ≠ 1 ∧ g < g⁻¹)
  let k := T.card
  let m := S.card
  let eT : T ≃ Fin k := Finset.equivFin T
  let eS : S ≃ Fin m := Finset.equivFin S
  let τs : Fin k → (L ≃ₐ[K] L) := fun i ↦ (eT.symm i).1
  let σs : Fin m → (L ≃ₐ[K] L) := fun j ↦ (eS.symm j).1
  have hτ_ord : ∀ i, orderOf (τs i) = 2 := fun i ↦ by
    have hi := Finset.mem_filter.mp (eT.symm i).2
    exact orderOf_eq_prime hi.2.2 hi.2.1
  have hσ_sq : ∀ j, (σs j) ^ 2 ≠ 1 := fun j ↦ (Finset.mem_filter.mp (eS.symm j).2).2.1
  have hpair : ∀ ⦃a b : Fin k ⊕ Fin m⦄, a ≠ b →
      Sum.elim τs σs a ≠ Sum.elim τs σs b ∧ Sum.elim τs σs a ≠ (Sum.elim τs σs b)⁻¹ := by
    rintro (i₁ | j₁) (i₂ | j₂) hab
    · simp only [Sum.elim_inl]
      have hne : τs i₁ ≠ τs i₂ := fun h ↦
        hab (congrArg Sum.inl (eT.symm.injective (Subtype.ext h)))
      have hsq2 : (τs i₂)⁻¹ = τs i₂ :=
        (eq_inv_of_mul_eq_one_left
          (by simpa [sq] using (Finset.mem_filter.mp (eT.symm i₂).2).2.2)).symm
      exact ⟨hne, by rw [hsq2]; exact hne⟩
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsq1 : (τs i₁) ^ 2 = 1 := (Finset.mem_filter.mp (eT.symm i₁).2).2.2
      have hsq2 : (σs j₂) ^ 2 ≠ 1 := hσ_sq j₂
      refine ⟨fun h ↦ hsq2 (h ▸ hsq1), fun h ↦ hsq2 ?_⟩
      have h' := congrArg (· ^ 2) h
      simpa [hsq1] using h'.symm
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsq1 : (σs j₁) ^ 2 ≠ 1 := hσ_sq j₁
      have hsq2 : (τs i₂) ^ 2 = 1 := (Finset.mem_filter.mp (eT.symm i₂).2).2.2
      refine ⟨fun h ↦ hsq1 (h.symm ▸ hsq2), fun h ↦ hsq1 ?_⟩
      have hinv2 : (τs i₂)⁻¹ = τs i₂ :=
        (eq_inv_of_mul_eq_one_left (by simpa [sq] using hsq2)).symm
      rw [hinv2] at h
      exact h.symm ▸ hsq2
    · simp only [Sum.elim_inr]
      have hne : σs j₁ ≠ σs j₂ := fun h ↦
        hab (congrArg Sum.inr (eS.symm.injective (Subtype.ext h)))
      refine ⟨hne, fun hinv ↦ ?_⟩
      have hj1 : σs j₁ < (σs j₁)⁻¹ := (Finset.mem_filter.mp (eS.symm j₁).2).2.2
      have hj2 : σs j₂ < (σs j₂)⁻¹ := (Finset.mem_filter.mp (eS.symm j₂).2).2.2
      rw [hinv] at hj1
      simp only [inv_inv] at hj1
      exact lt_asymm hj1 hj2
  have hcov : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      ∃ a : Fin k ⊕ Fin m, g = Sum.elim τs σs a ∨ g = (Sum.elim τs σs a)⁻¹ := by
    intro g hg
    by_cases hsq : g ^ 2 = 1
    · exact ⟨Sum.inl (eT ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg, hsq⟩⟩),
        Or.inl (by simp [τs])⟩
    · have hne_inv : g ≠ g⁻¹ := fun h ↦ hsq (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr h)
      rcases lt_or_gt_of_ne hne_inv with hlt | hgt
      · exact ⟨Sum.inr (eS ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hsq, hlt⟩⟩),
          Or.inl (by simp [σs])⟩
      · have hsq_inv : (g⁻¹) ^ 2 ≠ 1 := by simpa using hsq
        exact ⟨Sum.inr (eS ⟨g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ g⁻¹, hsq_inv,
          by simpa using hgt⟩⟩), Or.inr (by simp [σs])⟩
  have hcard : 1 + k + 2 * m = Module.finrank K L := by
    let invS := S.image Inv.inv
    have hdisjTS : Disjoint T S := by
      rw [Finset.disjoint_left]
      intro g hgT hgS
      exact (Finset.mem_filter.mp hgS).2.1 (Finset.mem_filter.mp hgT).2.2
    have hdisjTI : Disjoint T invS := by
      rw [Finset.disjoint_left]
      intro g hgT hgI
      rcases Finset.mem_image.mp hgI with ⟨h, hhS, rfl⟩
      exact (Finset.mem_filter.mp hhS).2.1 (by simpa using (Finset.mem_filter.mp hgT).2.2)
    have hdisjSI : Disjoint S invS := by
      rw [Finset.disjoint_left]
      intro g hgS hgI
      rcases Finset.mem_image.mp hgI with ⟨h, hhS, rfl⟩
      exact lt_asymm (by simpa using (Finset.mem_filter.mp hgS).2.2)
        (Finset.mem_filter.mp hhS).2.2
    have hunion : {1} ∪ (T ∪ S ∪ invS) = (Finset.univ : Finset (L ≃ₐ[K] L)) := by
      ext g
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
      by_cases hg1 : g = 1
      · exact Or.inl hg1
      · right
        by_cases hsq : g ^ 2 = 1
        · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg1, hsq⟩))
        · have hne_inv : g ≠ g⁻¹ := fun h ↦ hsq (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr h)
          rcases lt_or_gt_of_ne hne_inv with hlt | hgt
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hsq, hlt⟩))
          · refine Or.inr (Finset.mem_image.mpr ⟨g⁻¹, Finset.mem_filter.mpr
              ⟨Finset.mem_univ g⁻¹, by simpa using hsq, by simpa using hgt⟩, by simp⟩)
    have h1_not_T : (1 : L ≃ₐ[K] L) ∉ T := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have h1_not_S : (1 : L ≃ₐ[K] L) ∉ S := fun h ↦ by
      have := (Finset.mem_filter.mp h).2.2
      simp at this
    have h1_not_I : (1 : L ≃ₐ[K] L) ∉ invS := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨x, hx, hx1⟩
      have hx1' : x = 1 := by simpa using inv_eq_one.mp hx1
      rw [hx1'] at hx
      exact h1_not_S hx
    have hdisj1 : Disjoint ({1} : Finset (L ≃ₐ[K] L)) (T ∪ S ∪ invS) := by
      rw [Finset.disjoint_singleton_left]
      simp [h1_not_T, h1_not_S, h1_not_I]
    have hcard_inv : invS.card = S.card := Finset.card_image_of_injective S inv_injective
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_singleton,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjTI, hdisjSI⟩),
      Finset.card_union_of_disjoint hdisjTS, hcard_inv, Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at htot
    change 1 + (k + m + m) = Module.finrank K L at htot
    omega
  have hk_pos : 0 < k := by
    rcases heven with ⟨t, ht⟩
    omega
  obtain ⟨hdec, hτ_props, hσ_props⟩ :=
    even_directSum_isInternal_of_reps τs σs hτ_ord hσ_sq hpair hcov
  exact ⟨k, m, τs, σs, hk_pos, hcard, hτ_ord, hσ_sq, hdec, hτ_props, hσ_props⟩

/-- **Cyclic even-degree decomposition**: if `L / K` is cyclic of
even degree $n = [L : K]$ with $\mathrm{Gal}(L / K) = \langle \sigma \rangle$, then
$\mathrm{Alt}_K(L) = B^1 \oplus \bigoplus_{1 \le i < n/2} A^{\sigma^i}$, where
$B^1 = A^{\sigma^{n/2}}$ is an $n$-subspace of dimension $n/2$ and each $A^{\sigma^i}$
($1 \le i < n/2$) has dimension $n$. -/
theorem cyclic_even_directSum_isInternal (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (heven : Even (Module.finrank K L)) :
    DirectSum.IsInternal (Sum.elim
        (fun _ : Unit ↦ skewSubspace K L (σ ^ (Module.finrank K L / 2)))
        (fun i : Finset.Ico 1 (Module.finrank K L / 2) ↦ skewSubspace K L (σ ^ (i : ℕ)))) ∧
      (Module.finrank K (skewSubspace K L (σ ^ (Module.finrank K L / 2))) =
          Module.finrank K L / 2 ∧
        IsConstRankSubspace (Module.finrank K L)
          (skewSubspace K L (σ ^ (Module.finrank K L / 2)))) ∧
      (∀ i : Finset.Ico 1 (Module.finrank K L / 2),
        (σ ^ (i : ℕ)) ^ 2 ≠ 1 ∧
        Module.finrank K (skewSubspace K L (σ ^ (i : ℕ))) = Module.finrank K L ∧
        (Odd (orderOf (σ ^ (i : ℕ))) →
          IsConstRankSubspace (Module.finrank K L - Module.finrank K L / orderOf (σ ^ (i : ℕ)))
            (skewSubspace K L (σ ^ (i : ℕ))))) := by
  let n := Module.finrank K L
  have hn_pos : 0 < n := Module.finrank_pos
  have h2_dvd : 2 ∣ n := heven.two_dvd
  have hn_eq : 2 * (n / 2) = n := Nat.mul_div_cancel' h2_dvd
  have hm_pos : 0 < n / 2 := by omega
  have hord_σ : orderOf σ = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  let τ : L ≃ₐ[K] L := σ ^ (n / 2)
  have hτ_ord : orderOf τ = 2 := by
    have hdvd : n / 2 ∣ orderOf σ := by rw [hord_σ]; exact Nat.div_dvd_of_dvd h2_dvd
    rw [orderOf_pow_of_dvd hm_pos.ne' hdvd, hord_σ]
    exact Nat.div_div_self h2_dvd hn_pos.ne'
  have hpow_ne_one : ∀ {k : ℕ}, 0 < k → k < n → σ ^ k ≠ 1 := fun {k} hk0 hkn h1 ↦ by
    have hdvd : n ∣ k := by rw [← hord_σ]; exact orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hkn)
  have hpow_inj : ∀ {a b : ℕ}, a < n → b < n → σ ^ a = σ ^ b → a = b := by
    intro a b ha hb h
    wlog hab : a ≤ b generalizing a b
    · exact (this hb ha h.symm (le_of_not_ge hab)).symm
    have hdiff : σ ^ (b - a) = 1 := by
      have : σ ^ a * σ ^ (b - a) = σ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one, h]
      exact mul_left_cancel this
    have hdvd : n ∣ b - a := by rw [← hord_σ]; exact orderOf_dvd_of_pow_eq_one hdiff
    have hle : b - a < n := by omega
    have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hle
    omega
  have hσ_sq : ∀ i : Finset.Ico 1 (n / 2), (σ ^ (i : ℕ)) ^ 2 ≠ 1 := by
    intro i
    have hi := Finset.mem_Ico.mp i.2
    rw [← pow_mul]
    exact hpow_ne_one (by omega) (by omega)
  have hpair : ∀ ⦃a b : Unit ⊕ Finset.Ico 1 (n / 2)⦄, a ≠ b →
      Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) a ≠
        Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) b ∧
      Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) a ≠
        (Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) b)⁻¹ := by
    rintro (_ | i₁) (_ | i₂) hab
    · exact absurd rfl hab
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hi2 := Finset.mem_Ico.mp i₂.2
      have hne : τ ≠ σ ^ (i₂ : ℕ) := fun h ↦ by
        have := hpow_inj (by omega) (by omega) h
        omega
      refine ⟨hne, fun hinv ↦ ?_⟩
      have hprod : σ ^ (n / 2 + i₂) = 1 := by
        rw [pow_add]
        change τ * σ ^ (i₂ : ℕ) = 1
        rw [hinv, inv_mul_cancel]
      exact hpow_ne_one (by omega) (by omega) hprod
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hi1 := Finset.mem_Ico.mp i₁.2
      have hne : σ ^ (i₁ : ℕ) ≠ τ := fun h ↦ by
        have := hpow_inj (by omega) (by omega) h
        omega
      refine ⟨hne, fun hinv ↦ ?_⟩
      have hinvτ : τ⁻¹ = τ := (eq_inv_of_mul_eq_one_left (by
        rw [← pow_two, ← hτ_ord, pow_orderOf_eq_one])).symm
      rw [hinvτ] at hinv
      exact hne hinv
    · simp only [Sum.elim_inr]
      have hi1 := Finset.mem_Ico.mp i₁.2
      have hi2 := Finset.mem_Ico.mp i₂.2
      have hne_nat : (i₁ : ℕ) ≠ (i₂ : ℕ) := fun h ↦ hab (congrArg Sum.inr (Subtype.ext h))
      have hne : σ ^ (i₁ : ℕ) ≠ σ ^ (i₂ : ℕ) := fun h ↦
        hne_nat (hpow_inj (by omega) (by omega) h)
      refine ⟨hne, fun hinv ↦ ?_⟩
      have hprod : σ ^ ((i₁ : ℕ) + (i₂ : ℕ)) = 1 := by
        rw [pow_add, hinv, inv_mul_cancel]
      exact hpow_ne_one (by omega) (by omega) hprod
  have hcov : ∀ g : L ≃ₐ[K] L, g ≠ 1 → ∃ a : Unit ⊕ Finset.Ico 1 (n / 2),
      g = Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) a ∨
      g = (Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) a)⁻¹ := by
    intro g hg
    obtain ⟨j, hj⟩ := (isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.mpr (hσ g)
    have hj' : σ ^ j = g := hj
    rw [← hj'] at hg ⊢
    have hmod : σ ^ j = σ ^ (j % n) := by
      rw [← hord_σ]
      exact (pow_mod_orderOf σ j).symm
    rw [hmod] at hg ⊢
    set k := j % n
    have hk_lt : k < n := Nat.mod_lt j hn_pos
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hg (by rw [hk0, pow_zero])
    rcases lt_trichotomy k (n / 2) with hlt | heq | hgt
    · exact ⟨Sum.inr ⟨k, Finset.mem_Ico.mpr ⟨hk_pos, hlt⟩⟩, Or.inl rfl⟩
    · exact ⟨Sum.inl (), Or.inl (by simp [τ, heq])⟩
    · have hmem : n - k ∈ Finset.Ico 1 (n / 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine ⟨Sum.inr ⟨n - k, hmem⟩, Or.inr ?_⟩
      simp only [Sum.elim_inr]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.add_sub_of_le hk_lt.le, ← hord_σ, pow_orderOf_eq_one]
  have hne : ∀ a : Unit ⊕ Finset.Ico 1 (n / 2),
      Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) a ≠ 1 := by
    rintro (_ | i)
    · simp only [Sum.elim_inl]
      intro h1
      rw [h1, orderOf_one] at hτ_ord
      omega
    · simp only [Sum.elim_inr]
      have hi := Finset.mem_Ico.mp i.2
      exact hpow_ne_one (by omega) (by omega)
  have hsub_eq : (fun a : Unit ⊕ Finset.Ico 1 (n / 2) ↦
      skewSubspace K L
        (Sum.elim (fun _ : Unit ↦ τ) (fun i : Finset.Ico 1 (n / 2) ↦ σ ^ (i : ℕ)) a)) =
      Sum.elim (fun _ : Unit ↦ skewSubspace K L τ)
        (fun i : Finset.Ico 1 (n / 2) ↦ skewSubspace K L (σ ^ (i : ℕ))) := by
    ext a f
    cases a <;> rfl
  refine ⟨?_, ⟨finrank_skewSubspace_of_orderOf_eq_two τ hτ_ord,
      isConstRankSubspace_skewSubspace_of_orderOf_eq_two τ hτ_ord⟩, fun i ↦ ?_⟩
  · rw [← hsub_eq]
    exact directSum_isInternal_altSubmodule_of_cover _ hne hpair hcov
  · exact ⟨hσ_sq i, finrank_skewSubspace_of_sq_ne_one (σ ^ (i : ℕ)) (hσ_sq i), fun hodd ↦
      isConstRankSubspace_skewSubspace_of_odd_orderOf (σ ^ (i : ℕ)) hodd⟩

end GaloisDecompositions

end Papers.arxiv_2310_03340
