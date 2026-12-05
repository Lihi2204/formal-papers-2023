module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2309_14229.Irreducible
public import Papers.arxiv_2309_14229.Proximity

import PaperLib.Combinatorics.SetFamily.IteratedBallCover
import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2309_14229.BiasedForms
import Papers.arxiv_2309_14229.CloseDistributions
import Papers.arxiv_2309_14229.ProximityHierarchy

/-!
# Almost Positive Correlations of Mod-$p$ Linear Forms on Dense Cube Subsets

Formalization of Section 3.2 and the main almost-positive-correlation theorem from Section 1.3 of
Thomas Karam's preprint `arXiv:2309.14229v1`.

Given `s ≥ 1` nonempty subsets `A₁, ..., Aₛ ⊆ {0, 1}ⁿ` of density at least `δ > 0`, iterating the
metric-entropy common-element lemma on the `r`-ball covers of `α`-biased mod-`p` linear forms,
followed by pigeonhole extraction on `(3r + B)`-irreducible supports and probability-simplex
`ℓ¹`-covering, yields a polynomial-density index set `R ⊆ Fin s`, a common center set `Φ` of size
at most `B`, and a common irreducible support `I` of size at most `C` with diameter at most `η`.
Combining the uniform-all-but-one correlation bound outside the `3r`-balls around `Φ` with the
distributional proximity bound inside those `3r`-balls proves that on at least `(1 - ε) |R|ᵐ`
`m`-tuples in `Rᵐ`, every mod-`p` linear form has correlation at least `-ν`.

## Main declarations

- `exists_set_R_for_correlation`, `exists_set_R_for_correlation_pos_dim`,
  `exists_set_R_for_correlation_span`, `exists_set_R_for_correlation_pos_dim_span`.
- `almost_positive_correlations`.
- `almost_positive_correlations_fin_three_zmod_three_witness`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 1.3 and Section 3.2):
  - `\label{Set R for the proof of correlation}`:
    `exists_set_R_for_correlation`, `exists_set_R_for_correlation_pos_dim`,
    `exists_set_R_for_correlation_span`, `exists_set_R_for_correlation_pos_dim_span`.
  - `\label{Almost positive correlations}`:
    `almost_positive_correlations`,
    `almost_positive_correlations_fin_three_zmod_three_witness`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2309_14229

open BooleanCube

/-! ### 1. Combinatorial Counting and Tuple-Lifting Helpers -/

section CombinatorialHelpers

private lemma cast_card_filter_mono {α : Type*} (S : Finset α) {P Q : α → Prop}
    {dP : DecidablePred P} {dQ : DecidablePred Q} (h : ∀ x ∈ S, P x → Q x) :
    (#(@Finset.filter α P dP S) : ℝ) ≤ (#(@Finset.filter α Q dQ S) : ℝ) :=
  Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ by
    rw [@Finset.mem_filter α P dP S x] at hx
    exact (@Finset.mem_filter α Q dQ S x).mpr ⟨hx.1, h x hx.1 hx.2⟩)

private lemma cast_card_filter_eq_of_forall {α : Type*} (S : Finset α) {P : α → Prop}
    {dP : DecidablePred P} (h : ∀ x ∈ S, P x) :
    (#(@Finset.filter α P dP S) : ℝ) = (#S : ℝ) :=
  congrArg (fun T : Finset α ↦ (#T : ℝ)) (Finset.ext fun x ↦ by
    rw [@Finset.mem_filter α P dP S x]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, h x hx⟩⟩)

private lemma card_finset_card_le_le_mul_pow (κ : Type*) [Fintype κ] (C : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (hκ : Fintype.card κ ≤ M) :
    #((Finset.univ : Finset (Finset κ)).filter fun J ↦ #J ≤ C) ≤ (C + 1) * M ^ C := by
  classical
  have hsub : ((Finset.univ : Finset (Finset κ)).filter fun J ↦ #J ≤ C) ⊆
      (Finset.range (C + 1)).biUnion fun t ↦ (Finset.univ : Finset κ).powersetCard t :=
    fun J hJ ↦ Finset.mem_biUnion.mpr ⟨#J,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hJ).2),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, rfl⟩⟩
  have hterm : ∀ t ∈ Finset.range (C + 1), (Fintype.card κ).choose t ≤ M ^ C := fun t ht ↦ by
    have htC : t ≤ C := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card κ) t
    have h2 := Nat.descFactorial_le_pow (Fintype.card κ) t
    have h3 := Nat.factorial_pos t
    have hchoose : (Fintype.card κ).choose t ≤ (Fintype.card κ) ^ t := by nlinarith
    exact hchoose.trans ((Nat.pow_le_pow_left hκ t).trans (Nat.pow_le_pow_right hM htC))
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
  rw [Finset.card_powersetCard, Finset.card_univ]
  exact hterm t ht

private lemma exists_fiber_card_ge {α β : Type*} [DecidableEq β]
    (L : Finset α) (S : Finset β) (hS : S.Nonempty) (g : α → β) (hg : ∀ i ∈ L, g i ∈ S) :
    ∃ b ∈ S, #L ≤ #S * #(L.filter fun i ↦ g i = b) := by
  by_contra! hlt
  have hstrict := Finset.sum_lt_sum_of_nonempty hS hlt
  rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise hg,
    Finset.sum_const, smul_eq_mul] at hstrict
  exact lt_irrefl _ hstrict

private lemma card_piFinset_pair_eq {α : Type*} [DecidableEq α] {m : ℕ} {t₁ t₂ : Fin m}
    (ht : t₁ ≠ t₂) (R : Finset α) {u v : α} (hu : u ∈ R) (hv : v ∈ R) :
    #((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦ idx t₁ = u ∧ idx t₂ = v) =
      #R ^ (m - 2) := by
  let S_rest : Finset (Fin m) := (Finset.univ.erase t₁).erase t₂
  have ht₂_mem : t₂ ∈ (Finset.univ : Finset (Fin m)).erase t₁ :=
    Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ t₂⟩
  have hcard_rest : #S_rest = m - 2 := by
    rw [Finset.card_erase_of_mem ht₂_mem, Finset.card_erase_of_mem (Finset.mem_univ t₁),
      Finset.card_univ, Fintype.card_fin]; omega
  have hbij : #((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦ idx t₁ = u ∧ idx t₂ = v) =
      #(Fintype.piFinset fun _ : ↥S_rest ↦ R) := by
    refine Finset.card_bij (fun idx _ s ↦ idx s.1)
      (fun idx hidx ↦ Fintype.mem_piFinset.mpr fun s ↦
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hidx).1) s.1) ?_ ?_
    · intro idx₁ h₁ idx₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      funext t
      rcases eq_or_ne t t₁ with rfl | ht₁
      · exact h₁.2.1.trans h₂.2.1.symm
      · rcases eq_or_ne t t₂ with rfl | ht₂
        · exact h₁.2.2.trans h₂.2.2.symm
        · exact congrFun heq ⟨t,
            Finset.mem_erase.mpr ⟨ht₂, Finset.mem_erase.mpr ⟨ht₁, Finset.mem_univ t⟩⟩⟩
    · intro g hg
      rw [Fintype.mem_piFinset] at hg
      let idx : Fin m → α := fun t ↦
        if t = t₁ then u else if t = t₂ then v else if h : t ∈ S_rest then g ⟨t, h⟩ else u
      refine ⟨idx, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦ ?_,
        by simp [idx], by simp [idx, ht.symm]⟩, ?_⟩
      · dsimp only [idx]
        split_ifs with h₁ h₂ h₃ <;> [exact hu; exact hv; exact hg ⟨t, h₃⟩; exact hu]
      · funext ⟨t, ht_mem⟩
        have ht₂ : t ≠ t₂ := (Finset.mem_erase.mp ht_mem).1
        have ht₁ : t ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).1
        simp [idx, ht₁, ht₂, ht_mem]
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    hcard_rest]

private lemma card_piFinset_bad_tuples_le {α : Type*} [DecidableEq α] {m : ℕ}
    (R : Finset α) (BadPairs : Finset (α × α)) (hBad : BadPairs ⊆ R ×ˢ R) :
    #((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
      ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ (idx t₁, idx t₂) ∈ BadPairs) ≤
      m ^ 2 * #BadPairs * #R ^ (m - 2) := by
  let P_m : Finset (Fin m × Fin m) := Finset.univ.filter fun pq ↦ pq.1 ≠ pq.2
  have hP_card : #P_m ≤ m ^ 2 := (Finset.card_filter_le _ _).trans_eq
    (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq])
  have hsub : ((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
        ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ (idx t₁, idx t₂) ∈ BadPairs) ⊆
      P_m.biUnion fun pq ↦ BadPairs.biUnion fun uv ↦
        (Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
          idx pq.1 = uv.1 ∧ idx pq.2 = uv.2 := by
    intro idx hidx
    obtain ⟨hpi, t₁, t₂, hne, huv⟩ := Finset.mem_filter.mp hidx
    exact Finset.mem_biUnion.mpr ⟨(t₁, t₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_biUnion.mpr ⟨(idx t₁, idx t₂), huv, Finset.mem_filter.mpr ⟨hpi, rfl, rfl⟩⟩⟩
  have hinner : ∀ pq ∈ P_m,
      #(BadPairs.biUnion fun uv ↦ (Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
        idx pq.1 = uv.1 ∧ idx pq.2 = uv.2) ≤ #BadPairs * #R ^ (m - 2) := fun pq hpq ↦ by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_congr rfl fun uv huv ↦ ?_).le.trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
    have huvR := Finset.mem_product.mp (hBad huv)
    exact card_piFinset_pair_eq (Finset.mem_filter.mp hpq).2 R huvR.1 huvR.2
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  refine ((Finset.sum_le_sum hinner).trans_eq (by rw [Finset.sum_const, smul_eq_mul])).trans ?_
  exact (Nat.mul_le_mul_right _ hP_card).trans_eq (Nat.mul_assoc _ _ _).symm

end CombinatorialHelpers

/-! ### 2. Extracting the Common Structure Set $R$ (Section 3.2) -/

section SetRForCorrelation

private lemma residual_sep_imp_mem_biUnion_supportBall {ι : Type*} [Fintype ι] {p r : ℕ}
    {Φ Φ₁ Φ₂ Res₁ Res₂ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)}
    {φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p}
    (hx : ∃ x ∈ Φ₁, supportDist x φ ≤ r) (hy : ∃ y ∈ Φ₂, supportDist y φ ≤ r)
    (hrem₁ : ∀ z, z ∈ Φ₁ → z ∉ Res₁ → ∃ ψ ∈ Φ, ∀ w, supportDist z w ≤ r → supportDist ψ w ≤ 3 * r)
    (hrem₂ : ∀ z, z ∈ Φ₂ → z ∉ Res₂ → ∃ ψ ∈ Φ, ∀ w, supportDist z w ≤ r → supportDist ψ w ≤ 3 * r)
    (hsep : ¬ ∃ x ∈ Res₁, ∃ y ∈ Res₂, supportDist x y ≤ 2 * r) :
    φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r) := by
  obtain ⟨x, hxΦ, hxr⟩ := hx
  obtain ⟨y, hyΦ, hyr⟩ := hy
  by_cases hxR : x ∈ Res₁
  · by_cases hyR : y ∈ Res₂
    · refine False.elim (hsep ⟨x, hxR, y, hyR, ?_⟩)
      exact (supportDist_triangle x φ y).trans
        ((supportDist_comm φ y ▸ Nat.add_le_add hxr hyr).trans_eq (by omega))
    · obtain ⟨ψ, hψ, hball⟩ := hrem₂ y hyΦ hyR
      exact Set.mem_iUnion₂.mpr ⟨ψ, hψ, mem_supportBall_iff.mpr (hball φ hyr)⟩
  · obtain ⟨ψ, hψ, hball⟩ := hrem₁ x hxΦ hxR
    exact Set.mem_iUnion₂.mpr ⟨ψ, hψ, mem_supportBall_iff.mpr (hball φ hxr)⟩

private lemma card_irreducibleSupport_coordPlusForms_le {n p B k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p)) (hΦ : #Φ ≤ B)
    {S : Finset (Fin n → Bool)} (hS : S.Nonempty) (hSδ : δ ≤ subsetDensity S) :
    (#(irreducibleSupport S hS (coordPlusFormsFamily p Φ) k η) : ℝ) ≤
      (k : ℝ) * (((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (δ⁻¹ * (p : ℝ) ^ B)) ^ k) := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hprod_ge1 : (1 : ℝ) ≤ δ⁻¹ * (p : ℝ) ^ #Φ :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hδ).mpr hδ1) (one_le_pow₀ hp1)
  have hlog_le : Real.log (δ⁻¹ * (p : ℝ) ^ #Φ) ≤ Real.log (δ⁻¹ * (p : ℝ) ^ B) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 hΦ) (inv_nonneg.mpr hδ.le))
  have hpow_le : (η⁻¹ * Real.log (δ⁻¹ * (p : ℝ) ^ #Φ)) ^ k ≤
      (η⁻¹ * Real.log (δ⁻¹ * (p : ℝ) ^ B)) ^ k :=
    pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hη.le) (Real.log_nonneg hprod_ge1))
      (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hη.le)) k
  have hsub := card_irreducibleSubfamilies_coordPlusFormsFamily_le Φ hS hk hδ hη hSδ
  have hsupp : (#(irreducibleSupport S hS (coordPlusFormsFamily p Φ) k η) : ℝ) ≤
      (k : ℝ) * (#(irreducibleSubfamilies S hS (coordPlusFormsFamily p Φ) k η) : ℝ) := by
    exact_mod_cast card_irreducibleSupport_le S hS (coordPlusFormsFamily p Φ) k η
  exact hsupp.trans (mul_le_mul_of_nonneg_left
    (hsub.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))) (Nat.cast_nonneg k))

private lemma card_codomain_coordPlusForms_le (n p : ℕ) [Fact p.Prime]
    (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
    (I : Finset (Fin n ⊕ ↥Φ)) {C : ℕ} (hIC : #I ≤ C) :
    (by
      classical
      exact Fintype.card (∀ z : I, coordPlusExtCod (Fin n) (fun _ : ↥Φ ↦ ZMod p) z.1)) ≤ p ^ C := by
  classical
  have hp_prime : p.Prime := Fact.out
  rw [Fintype.card_pi]
  have hterm : ∀ z : I, Fintype.card (coordPlusExtCod (Fin n) (fun _ : ↥Φ ↦ ZMod p) z.1) ≤ p := by
    rintro ⟨j | ψ, _⟩
    · rw [card_coordPlusExtCod_inl]; exact hp_prime.two_le
    · rw [card_coordPlusExtCod_inr, ZMod.card]
  exact ((Finset.prod_le_prod fun z _ ↦ hterm z).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe])).trans
      (Nat.pow_le_pow_right hp_prime.pos hIC)

/-- **Structure set $R$ for almost positive correlations** (general `n : ℕ` form): for every prime
`p` and `δ > 0`, `α > 0`, there exist `B ≥ 1` and `r ≥ 1` depending only on `p`, `δ`, and `α` such
that for all `m ≥ 2`, `η > 0`, and `ε > 0`, there exist `A ≥ 1`, `A' ≥ 1`, and `C ≥ 1` depending
only on `p`, `m`, `δ`, `η`, `α`, and `ε` with the following property. For every `n : ℕ`, `s ≥ 1`,
nonempty subsets `A_fam : Fin s → Finset (Fin n → Bool)` of density at least `δ`, there exist a
nonempty index set `R : Finset (Fin s)` of size at least `s / (A' * (n + 1) ^ A)`, a set `Φ` of at
most `B` mod-`p` linear forms, and a subset `I` of `Fin n ⊕ ↥Φ` of size at most `C` satisfying:
(i) for at least `(1 - ε) * (#R) ^ m` tuples in `R ^ m`, any mod-`p` linear form that is `α`-far
from uniform on at least two tuple coordinates lies in `⋃ ψ ∈ Φ, supportBall ψ (3 * r)`,
(ii) the `(3 * r + B)`-irreducible support of `coordPlusFormsFamily p Φ` on `A_fam i` equals `I`
for every `i ∈ R`, and
(iii) `I` has distributional diameter at most `η` across `R`. -/
theorem exists_set_R_for_correlation (p : ℕ) [Fact p.Prime] {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {η ε : ℝ}, 0 < η → 0 < ε →
        ∃ A : ℕ, 1 ≤ A ∧ ∃ A' : ℕ, 1 ≤ A' ∧ ∃ C : ℕ, 1 ≤ C ∧
          ∀ (n s : ℕ), 1 ≤ s → ∀ (A_fam : Fin s → Finset (Fin n → Bool))
            (hA : ∀ i, (A_fam i).Nonempty),
            (∀ i, δ ≤ subsetDensity (A_fam i)) →
            ∃ (R : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
              (I : Finset (Fin n ⊕ ↥Φ)),
              R.Nonempty ∧
              (s : ℝ) / ((A' : ℝ) * (n + 1 : ℝ) ^ A) ≤ (#R : ℝ) ∧
              #Φ ≤ B ∧
              #I ≤ C ∧
              (1 - ε) * (#R : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
                    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        α ≤ subsetTVUniform (A_fam (idx t₁)) (hA (idx t₁))
                          (fun x ↦ φ (cubeVec p x)) ∧
                        α ≤ subsetTVUniform (A_fam (idx t₂)) (hA (idx t₂))
                          (fun x ↦ φ (cubeVec p x))) →
                      φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)) : ℝ)) ∧
              (∀ i ∈ R,
                irreducibleSupport (A_fam i) (hA i) (coordPlusFormsFamily p Φ)
                  (3 * r + B) η = I) ∧
              (by
                classical
                exact subsetFamilyDiam R A_fam (fun i _ ↦ hA i)
                  (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) := by
  obtain ⟨B, hB, r, hr, hcov⟩ := exists_supportBallFinset_cover_biasedLinearForms.{0} p hδ hα
  refine ⟨B, hB, r, hr, fun {m} hm {η ε} hη hε ↦ ?_⟩
  by_cases hδ1 : δ ≤ 1
  · let k : ℕ := 3 * r + B
    have hk : 1 ≤ k := by omega
    obtain ⟨C₀, hC₀⟩ := exists_nat_gt
      ((k : ℝ) * (((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (δ⁻¹ * (p : ℝ) ^ B)) ^ k))
    let C : ℕ := max C₀ 1
    have hC : 1 ≤ C := le_max_right _ _
    have hC_ge : (k : ℝ) * (((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (δ⁻¹ * (p : ℝ) ^ B)) ^ k) ≤
        (C : ℝ) := hC₀.le.trans (by exact_mod_cast le_max_left C₀ 1)
    let M₀ : ℕ := (C + 1) * B ^ C
    have hM₀_ge1 : 1 ≤ M₀ := Nat.mul_pos (Nat.succ_pos C) (Nat.one_le_pow C B hB)
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
    obtain ⟨c_diam, hc_diam_pos, hc_diam⟩ :=
      exists_subfamily_subsetFamilyDiam_le.{0, 0, 0} (p ^ C) hη
    let c₁ : ℝ := min c_diam 1
    have hc₁_pos : 0 < c₁ := lt_min hc_diam_pos one_pos
    let ε₀ : ℝ := min 1 ε
    have hε₀_pos : 0 < ε₀ := lt_min one_pos hε
    let A_exp : ℕ := C * (2 * B + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    let γ : ℝ := (ε₀ / ((m : ℝ) ^ 2 * (B : ℝ))) ^ B * (c₁ / (M₀ : ℝ)) ^ (2 * B + 1)
    have hγ_pos : 0 < γ := by positivity
    obtain ⟨A'₀, hA'₀⟩ := exists_nat_gt γ⁻¹
    let A' : ℕ := max A'₀ 1
    have hA'_inv : ((A' : ℝ))⁻¹ ≤ γ := by
      rw [inv_le_comm₀ (by exact_mod_cast (le_max_right A'₀ 1 : 1 ≤ A')) hγ_pos]
      exact hA'₀.le.trans (by exact_mod_cast le_max_left A'₀ 1)
    refine ⟨A_exp, Nat.mul_pos hC (by omega), A', le_max_right _ _, C, hC,
      fun n s hs A_fam hA hdens ↦ ?_⟩
    classical
    let Φ_i : Fin s → Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :=
      fun i ↦ (hcov (A_fam i) (hdens i)).choose
    have hΦ_i_cov : ∀ (i : Fin s) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
        α ≤ subsetTVUniform (A_fam i) (hA i) (fun x ↦ φ (cubeVec p x)) →
        ∃ x ∈ Φ_i i, supportDist x φ ≤ r := fun i φ hφ ↦ by
      obtain ⟨x, hx, hdist⟩ := Finset.mem_biUnion.mp
        ((hcov (A_fam i) (hdens i)).choose_spec.2 ((mem_biasedLinearForms_iff p).mpr hφ))
      exact ⟨x, hx, mem_supportBallFinset_iff.mp hdist⟩
    let qn : ℝ := c₁ / ((M₀ : ℝ) * (n + 1 : ℝ) ^ C)
    have hqn_pos : 0 < qn := by positivity
    have hqn_le1 : qn ≤ 1 := (div_le_one (by positivity)).mpr
      ((min_le_right c_diam 1).trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM₀_ge1)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))))
    let ε' : ℝ := ε₀ * qn ^ 2 / (m : ℝ) ^ 2
    have hε'_pos : 0 < ε' := by positivity
    have hε'_le_B : ε' ≤ (B : ℝ) := by
      have h1m : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
      have hqn2 : qn ^ 2 ≤ 1 := pow_le_one₀ hqn_pos.le hqn_le1
      have hε'1 : ε' ≤ 1 := (div_le_one (by positivity)).mpr
        ((mul_le_of_le_one_right hε₀_pos.le hqn2).trans ((min_le_left 1 ε).trans h1m))
      exact hε'1.trans (by exact_mod_cast hB)
    obtain ⟨L', _, Φ, Res, hL'_card, hΦ_card, hRes_cov, hBad_L', _⟩ :=
      Finset.exists_ball_cover_iterated supportDist supportDist_self supportDist_triangle
        (Finset.univ : Finset (Fin s)) Φ_i hB (r := r) hε'_pos hε'_le_B
        (fun i _ ↦ (hcov (A_fam i) (hdens i)).choose_spec.1)
    let 𝒮 : Finset (Finset (Fin n ⊕ ↥Φ)) :=
      (Finset.univ : Finset (Finset (Fin n ⊕ ↥Φ))).filter fun J ↦ #J ≤ C
    let I_of : Fin s → Finset (Fin n ⊕ ↥Φ) :=
      fun i ↦ irreducibleSupport (A_fam i) (hA i) (coordPlusFormsFamily p Φ) k η
    have hI_mem : ∀ i ∈ L', I_of i ∈ 𝒮 := fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by exact_mod_cast (card_irreducibleSupport_coordPlusForms_le hk hδ hδ1 hη Φ hΦ_card
        (hA i) (hdens i)).trans hC_ge⟩
    obtain ⟨I, hI_𝒮, hL₁_fiber⟩ := exists_fiber_card_ge L' 𝒮
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le C⟩⟩ I_of hI_mem
    have hI_card : #I ≤ C := (Finset.mem_filter.mp hI_𝒮).2
    let L₁ : Finset (Fin s) := L'.filter fun i ↦ I_of i = I
    have h𝒮_card : #𝒮 ≤ M₀ * (n + 1) ^ C := by
      have hcard_sum : Fintype.card (Fin n ⊕ ↥Φ) ≤ B * (n + 1) := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have hnB : n ≤ B * n := Nat.le_mul_of_pos_left n hB; nlinarith
      have h1 := card_finset_card_le_le_mul_pow (Fin n ⊕ ↥Φ) C
        (Nat.mul_pos hB (Nat.succ_pos n)) hcard_sum
      rwa [Nat.mul_pow, ← Nat.mul_assoc] at h1
    have hL₁_ge : (#L' : ℝ) / ((M₀ : ℝ) * (n + 1 : ℝ) ^ C) ≤ (#L₁ : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (hL₁_fiber.trans (Nat.mul_le_mul_right _ h𝒮_card)).trans_eq (by ring)
    obtain ⟨R, hR_sub, hR_diam_card, hR_diam⟩ :=
      hc_diam (card_codomain_coordPlusForms_le n p Φ I hI_card)
        L₁ A_fam (fun i _ ↦ hA i) (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x)
    have hR_L' : R ⊆ L' := hR_sub.trans (Finset.filter_subset _ _)
    have hR_qn : qn * (#L' : ℝ) ≤ (#R : ℝ) :=
      (by dsimp only [qn]; ring : qn * (#L' : ℝ) =
        c₁ * ((#L' : ℝ) / ((M₀ : ℝ) * (n + 1 : ℝ) ^ C))).le.trans
        ((mul_le_mul (min_le_left _ _) hL₁_ge (by positivity) hc_diam_pos.le).trans hR_diam_card)
    have hR_size : (s : ℝ) / ((A' : ℝ) * (n + 1 : ℝ) ^ A_exp) ≤ (#R : ℝ) := by
      have hL'_s : (ε' / (B : ℝ)) ^ B * (s : ℝ) ≤ (#L' : ℝ) := by
        simpa [Finset.card_univ, Fintype.card_fin] using hL'_card
      have halg : qn * (ε' / (B : ℝ)) ^ B = γ / (n + 1 : ℝ) ^ A_exp := by
        have hε'B : ε' / (B : ℝ) = (ε₀ / ((m : ℝ) ^ 2 * (B : ℝ))) * qn ^ 2 := by
          dsimp only [ε']; ring
        have hqn_eq : qn = (c₁ / (M₀ : ℝ)) / (n + 1 : ℝ) ^ C := by dsimp only [qn]; ring
        rw [hε'B, mul_pow, ← pow_mul qn 2 B]
        have hcomm : qn * ((ε₀ / ((m : ℝ) ^ 2 * (B : ℝ))) ^ B * qn ^ (2 * B)) =
            (ε₀ / ((m : ℝ) ^ 2 * (B : ℝ))) ^ B * (qn ^ (2 * B) * qn) := by ring
        rw [hcomm, ← pow_succ qn (2 * B), hqn_eq,
          div_pow (c₁ / (M₀ : ℝ)) ((n + 1 : ℝ) ^ C) (2 * B + 1), ← pow_mul, ← mul_div_assoc]
      calc
        (s : ℝ) / ((A' : ℝ) * (n + 1 : ℝ) ^ A_exp)
            ≤ γ / (n + 1 : ℝ) ^ A_exp * (s : ℝ) := by
              rw [show (s : ℝ) / ((A' : ℝ) * (n + 1 : ℝ) ^ A_exp) =
                ((A' : ℝ))⁻¹ / (n + 1 : ℝ) ^ A_exp * (s : ℝ) by ring]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hA'_inv (by positivity)) (Nat.cast_nonneg s)
        _ = qn * ((ε' / (B : ℝ)) ^ B * (s : ℝ)) := by rw [← halg]; ring
        _ ≤ (#R : ℝ) := (mul_le_mul_of_nonneg_left hL'_s hqn_pos.le).trans hR_qn
    have hR_ne : R.Nonempty := by
      rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      exact lt_of_lt_of_le (by positivity) hR_size
    let BadPairs : Finset (Fin s × Fin s) :=
      (R ×ˢ R).filter fun uv ↦ ∃ x ∈ Res uv.1, ∃ y ∈ Res uv.2, supportDist x y ≤ 2 * r
    have hBad_le : (#BadPairs : ℝ) ≤ (ε' / qn ^ 2) * (#R : ℝ) ^ 2 := by
      have hsub_bad : BadPairs ⊆
          (L' ×ˢ L').filter fun uv ↦ ∃ x ∈ Res uv.1, ∃ y ∈ Res uv.2, supportDist x y ≤ 2 * r :=
        Finset.filter_subset_filter _ (Finset.product_subset_product hR_L' hR_L')
      have h1 : (#BadPairs : ℝ) ≤ ε' * (#L' : ℝ) ^ 2 :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_bad)).trans hBad_L'
      have h2 : (#L' : ℝ) ^ 2 ≤ ((#R : ℝ) / qn) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_div_iff₀ hqn_pos).mpr (by linarith [hR_qn])) 2
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 hε'_pos.le)).trans_eq (by ring)
    let GoodTuples : Finset (Fin m → Fin s) :=
      (Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
        ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
          (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
            α ≤ subsetTVUniform (A_fam (idx t₁)) (hA (idx t₁)) (fun x ↦ φ (cubeVec p x)) ∧
            α ≤ subsetTVUniform (A_fam (idx t₂)) (hA (idx t₂)) (fun x ↦ φ (cubeVec p x))) →
          φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)
    have hsdiff_sub : (Fintype.piFinset fun _ : Fin m ↦ R) \ GoodTuples ⊆
        (Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
          ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ (idx t₁, idx t₂) ∈ BadPairs := by
      intro idx hidx
      rw [Finset.mem_sdiff, Finset.mem_filter] at hidx
      have hnot := hidx.2; push Not at hnot
      obtain ⟨φ, ⟨t₁, t₂, hne, hα₁, hα₂⟩, hnot_ball⟩ := hnot hidx.1
      have huR : idx t₁ ∈ R := (Fintype.mem_piFinset.mp hidx.1) t₁
      have hvR : idx t₂ ∈ R := (Fintype.mem_piFinset.mp hidx.1) t₂
      refine Finset.mem_filter.mpr ⟨hidx.1, t₁, t₂, hne,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huR, hvR⟩, ?_⟩⟩
      by_contra hsep
      exact hnot_ball (residual_sep_imp_mem_biUnion_supportBall
        (hΦ_i_cov (idx t₁) φ hα₁) (hΦ_i_cov (idx t₂) φ hα₂)
        (fun z hz₁ hz₂ ↦ (hRes_cov (idx t₁) (hR_L' huR)).2 z (Finset.mem_sdiff.mpr ⟨hz₁, hz₂⟩))
        (fun z hz₁ hz₂ ↦ (hRes_cov (idx t₂) (hR_L' hvR)).2 z (Finset.mem_sdiff.mpr ⟨hz₁, hz₂⟩))
        hsep)
    have hbad_tup_le : (#((Fintype.piFinset fun _ : Fin m ↦ R) \ GoodTuples) : ℝ) ≤
        ε * (#R : ℝ) ^ m := by
      have hcast : (#((Fintype.piFinset fun _ : Fin m ↦ R) \ GoodTuples) : ℝ) ≤
          (m : ℝ) ^ 2 * (#BadPairs : ℝ) * (#R : ℝ) ^ (m - 2) := by
        exact_mod_cast (Finset.card_le_card hsdiff_sub).trans
          (card_piFinset_bad_tuples_le R BadPairs (Finset.filter_subset _ _))
      have hpow_m : (#R : ℝ) ^ 2 * (#R : ℝ) ^ (m - 2) = (#R : ℝ) ^ m := by
        rw [← pow_add, show 2 + (m - 2) = m by omega]
      have hcoef : (m : ℝ) ^ 2 * (ε' / qn ^ 2) = ε₀ := by
        dsimp only [ε']; field_simp [hm_pos.ne', hqn_pos.ne']
      calc
        (#((Fintype.piFinset fun _ : Fin m ↦ R) \ GoodTuples) : ℝ)
            ≤ (m : ℝ) ^ 2 * ((ε' / qn ^ 2) * (#R : ℝ) ^ 2) * (#R : ℝ) ^ (m - 2) :=
              hcast.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hBad_le (sq_nonneg (m : ℝ))) (by positivity))
        _ = ((m : ℝ) ^ 2 * (ε' / qn ^ 2)) * ((#R : ℝ) ^ 2 * (#R : ℝ) ^ (m - 2)) := by ring
        _ = ε₀ * (#R : ℝ) ^ m := by rw [hcoef, hpow_m]
        _ ≤ ε * (#R : ℝ) ^ m := mul_le_mul_of_nonneg_right (min_le_right 1 ε) (by positivity)
    have hgood_ge : (1 - ε) * (#R : ℝ) ^ m ≤ (#GoodTuples : ℝ) := by
      have hpart : #((Fintype.piFinset fun _ : Fin m ↦ R) \ GoodTuples) + #GoodTuples = #R ^ m :=
        (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans
          (by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      have hpart_r : (#((Fintype.piFinset fun _ : Fin m ↦ R) \ GoodTuples) : ℝ) +
          (#GoodTuples : ℝ) = (#R : ℝ) ^ m := by exact_mod_cast hpart
      linarith [hbad_tup_le]
    refine ⟨R, Φ, I, hR_ne, hR_size, hΦ_card, hI_card,
      hgood_ge.trans (cast_card_filter_mono _ fun _ _ h ↦ h),
      fun i hi ↦ (Finset.mem_filter.mp (hR_sub hi)).2, ?_⟩
    convert hR_diam using 2
  · refine ⟨1, le_rfl, 1, le_rfl, 1, le_rfl, fun n s hs A_fam _ hdens ↦ ?_⟩
    exact absurd ((hdens ⟨0, hs⟩).trans (subsetDensity_le_one (A_fam ⟨0, hs⟩))) hδ1

/-- **Structure set $R$ for almost positive correlations under positive dimension** (`1 ≤ n` form
with `s / (A' * n ^ A)`): matches the exact `s / (A' * n ^ A)` lower bound under the positive-
dimension hypothesis `1 ≤ n`. -/
theorem exists_set_R_for_correlation_pos_dim (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {η ε : ℝ}, 0 < η → 0 < ε →
        ∃ A : ℕ, 1 ≤ A ∧ ∃ A' : ℕ, 1 ≤ A' ∧ ∃ C : ℕ, 1 ≤ C ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ (s : ℕ), 1 ≤ s → ∀ (A_fam : Fin s → Finset (Fin n → Bool))
            (hA : ∀ i, (A_fam i).Nonempty),
            (∀ i, δ ≤ subsetDensity (A_fam i)) →
            ∃ (R : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
              (I : Finset (Fin n ⊕ ↥Φ)),
              R.Nonempty ∧
              (s : ℝ) / ((A' : ℝ) * (n : ℝ) ^ A) ≤ (#R : ℝ) ∧
              #Φ ≤ B ∧
              #I ≤ C ∧
              (1 - ε) * (#R : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
                    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        α ≤ subsetTVUniform (A_fam (idx t₁)) (hA (idx t₁))
                          (fun x ↦ φ (cubeVec p x)) ∧
                        α ≤ subsetTVUniform (A_fam (idx t₂)) (hA (idx t₂))
                          (fun x ↦ φ (cubeVec p x))) →
                      φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)) : ℝ)) ∧
              (∀ i ∈ R,
                irreducibleSupport (A_fam i) (hA i) (coordPlusFormsFamily p Φ)
                  (3 * r + B) η = I) ∧
              (by
                classical
                exact subsetFamilyDiam R A_fam (fun i _ ↦ hA i)
                  (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) := by
  obtain ⟨B, hB, r, hr, hprop⟩ := exists_set_R_for_correlation p hδ hα
  refine ⟨B, hB, r, hr, fun {m} hm {η ε} hη hε ↦ ?_⟩
  obtain ⟨A, hA_ge1, A', hA'_ge1, C, hC, hgen⟩ := hprop hm hη hε
  refine ⟨A, hA_ge1, A' * 2 ^ A, Nat.mul_pos hA'_ge1 (Nat.one_le_two_pow), C, hC,
    fun n hn s hs A_fam hA hdens ↦ ?_⟩
  obtain ⟨R, Φ, I, hR_ne, hR_size, hΦ, hI, hgood, hirr, hdiam⟩ := hgen n s hs A_fam hA hdens
  refine ⟨R, Φ, I, hR_ne, ?_, hΦ, hI, hgood, hirr, hdiam⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hA'_pos : (0 : ℝ) < (A' : ℝ) := by exact_mod_cast hA'_ge1
  have hn1_le : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : (A' : ℝ) * (n + 1 : ℝ) ^ A ≤ ((A' * 2 ^ A : ℕ) : ℝ) * (n : ℝ) ^ A :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1_le A) hA'_pos.le).trans_eq
      (by push_cast; ring)
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by positivity) hden).trans hR_size

/-- **Linear-span formulation of `exists_set_R_for_correlation`**: deduces the linear-combination
wording `∃ ψ ∈ Submodule.span (ZMod p) (Φ : Set _), φ ∈ supportBall ψ (3 * r)` directly from
`exists_set_R_for_correlation`. -/
theorem exists_set_R_for_correlation_span (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {η ε : ℝ}, 0 < η → 0 < ε →
        ∃ A : ℕ, 1 ≤ A ∧ ∃ A' : ℕ, 1 ≤ A' ∧ ∃ C : ℕ, 1 ≤ C ∧
          ∀ (n s : ℕ), 1 ≤ s → ∀ (A_fam : Fin s → Finset (Fin n → Bool))
            (hA : ∀ i, (A_fam i).Nonempty),
            (∀ i, δ ≤ subsetDensity (A_fam i)) →
            ∃ (R : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
              (I : Finset (Fin n ⊕ ↥Φ)),
              R.Nonempty ∧
              (s : ℝ) / ((A' : ℝ) * (n + 1 : ℝ) ^ A) ≤ (#R : ℝ) ∧
              #Φ ≤ B ∧
              #I ≤ C ∧
              (1 - ε) * (#R : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
                    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        α ≤ subsetTVUniform (A_fam (idx t₁)) (hA (idx t₁))
                          (fun x ↦ φ (cubeVec p x)) ∧
                        α ≤ subsetTVUniform (A_fam (idx t₂)) (hA (idx t₂))
                          (fun x ↦ φ (cubeVec p x))) →
                      ∃ ψ ∈ Submodule.span (ZMod p)
                        (Φ : Set ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p)),
                        φ ∈ supportBall ψ (3 * r)) : ℝ)) ∧
              (∀ i ∈ R,
                irreducibleSupport (A_fam i) (hA i) (coordPlusFormsFamily p Φ)
                  (3 * r + B) η = I) ∧
              (by
                classical
                exact subsetFamilyDiam R A_fam (fun i _ ↦ hA i)
                  (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) := by
  obtain ⟨B, hB, r, hr, hprop⟩ := exists_set_R_for_correlation p hδ hα
  refine ⟨B, hB, r, hr, fun {m} hm {η ε} hη hε ↦ ?_⟩
  obtain ⟨A, hA_ge1, A', hA'_ge1, C, hC, hgen⟩ := hprop hm hη hε
  refine ⟨A, hA_ge1, A', hA'_ge1, C, hC, fun n s hs A_fam hA hdens ↦ ?_⟩
  obtain ⟨R, Φ, I, hR_ne, hR_size, hΦ, hI, hgood, hirr, hdiam⟩ := hgen n s hs A_fam hA hdens
  refine ⟨R, Φ, I, hR_ne, hR_size, hΦ, hI,
    hgood.trans (cast_card_filter_mono _ fun _ _ hidx φ hφ ↦ ?_), hirr, hdiam⟩
  obtain ⟨ψ, hψΦ, hball⟩ := Set.mem_iUnion₂.mp (hidx φ hφ)
  exact ⟨ψ, Submodule.subset_span (Finset.mem_coe.mpr hψΦ), hball⟩

/-- **Positive-dimension linear-span formulation of `exists_set_R_for_correlation`**: combines
`1 ≤ n` (`s / (A' * n ^ A)`) with the linear-span center condition
`ψ ∈ Submodule.span (ZMod p) (Φ : Set _)`. -/
theorem exists_set_R_for_correlation_pos_dim_span (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {η ε : ℝ}, 0 < η → 0 < ε →
        ∃ A : ℕ, 1 ≤ A ∧ ∃ A' : ℕ, 1 ≤ A' ∧ ∃ C : ℕ, 1 ≤ C ∧
          ∀ (n : ℕ), 1 ≤ n → ∀ (s : ℕ), 1 ≤ s → ∀ (A_fam : Fin s → Finset (Fin n → Bool))
            (hA : ∀ i, (A_fam i).Nonempty),
            (∀ i, δ ≤ subsetDensity (A_fam i)) →
            ∃ (R : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
              (I : Finset (Fin n ⊕ ↥Φ)),
              R.Nonempty ∧
              (s : ℝ) / ((A' : ℝ) * (n : ℝ) ^ A) ≤ (#R : ℝ) ∧
              #Φ ≤ B ∧
              #I ≤ C ∧
              (1 - ε) * (#R : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
                    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        α ≤ subsetTVUniform (A_fam (idx t₁)) (hA (idx t₁))
                          (fun x ↦ φ (cubeVec p x)) ∧
                        α ≤ subsetTVUniform (A_fam (idx t₂)) (hA (idx t₂))
                          (fun x ↦ φ (cubeVec p x))) →
                      ∃ ψ ∈ Submodule.span (ZMod p)
                        (Φ : Set ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p)),
                        φ ∈ supportBall ψ (3 * r)) : ℝ)) ∧
              (∀ i ∈ R,
                irreducibleSupport (A_fam i) (hA i) (coordPlusFormsFamily p Φ)
                  (3 * r + B) η = I) ∧
              (by
                classical
                exact subsetFamilyDiam R A_fam (fun i _ ↦ hA i)
                  (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) := by
  obtain ⟨B, hB, r, hr, hprop⟩ := exists_set_R_for_correlation_pos_dim p hδ hα
  refine ⟨B, hB, r, hr, fun {m} hm {η ε} hη hε ↦ ?_⟩
  obtain ⟨A, hA_ge1, A', hA'_ge1, C, hC, hgen⟩ := hprop hm hη hε
  refine ⟨A, hA_ge1, A', hA'_ge1, C, hC, fun n hn s hs A_fam hA hdens ↦ ?_⟩
  obtain ⟨R, Φ, I, hR_ne, hR_size, hΦ, hI, hgood, hirr, hdiam⟩ := hgen n hn s hs A_fam hA hdens
  refine ⟨R, Φ, I, hR_ne, hR_size, hΦ, hI,
    hgood.trans (cast_card_filter_mono _ fun _ _ hidx φ hφ ↦ ?_), hirr, hdiam⟩
  obtain ⟨ψ, hψΦ, hball⟩ := Set.mem_iUnion₂.mp (hidx φ hφ)
  exact ⟨ψ, Submodule.subset_span (Finset.mem_coe.mpr hψΦ), hball⟩

end SetRForCorrelation

/-! ### 3. Main Theorem: Almost Positive Correlations -/

section AlmostPositiveCorrelations

private lemma linearForm_mem_supportBall_factor_coordPlusForms {n p r B : ℕ} (hB : 1 ≤ B)
    (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
    {ψ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} (hψ : ψ ∈ Φ) (hball : φ ∈ supportBall ψ (3 * r)) :
    ∃ (T : Finset (Fin n ⊕ ↥Φ))
      (G : (∀ e : T, coordPlusExtCod (Fin n) (fun _ : ↥Φ ↦ ZMod p) e.1) → ZMod p),
      #T ≤ 3 * r + B ∧
      (fun x : Fin n → Bool ↦ φ (cubeVec p x)) =
        G ∘ (fun x (e : T) ↦ coordPlusFormsFamily p Φ e.1 x) := by
  classical
  let S_diff : Finset (Fin n) := linearFormSupport (φ - ψ)
  have hS_card : #S_diff ≤ 3 * r := by
    rw [← supportDist_def, supportDist_comm]; exact mem_supportBall_iff.mp hball
  let emb : Fin n ↪ Fin n ⊕ ↥Φ := ⟨Sum.inl, Sum.inl_injective⟩
  let T : Finset (Fin n ⊕ ↥Φ) := insert (Sum.inr ⟨ψ, hψ⟩) (S_diff.map emb)
  have hT_card : #T ≤ 3 * r + B :=
    (Finset.card_insert_le _ _).trans ((by rw [Finset.card_map] : #(S_diff.map emb) + 1 =
      #S_diff + 1).le.trans ((Nat.add_le_add_right hS_card 1).trans (Nat.add_le_add_left hB _)))
  have hψT : Sum.inr ⟨ψ, hψ⟩ ∈ T := Finset.mem_insert_self _ _
  have hzT : ∀ z ∈ S_diff, Sum.inl z ∈ T :=
    fun z hz ↦ Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hz)
  let G : (∀ e : T, coordPlusExtCod (Fin n) (fun _ : ↥Φ ↦ ZMod p) e.1) → ZMod p :=
    fun u ↦ (show ZMod p from u ⟨Sum.inr ⟨ψ, hψ⟩, hψT⟩) +
      ∑ z ∈ S_diff.attach,
        boolToZMod p (show ULift Bool from u ⟨Sum.inl z.1, hzT z.1 z.2⟩).down *
          (φ - ψ) (Pi.single z.1 1)
  refine ⟨T, G, hT_card, funext fun x ↦ ?_⟩
  dsimp only [Function.comp_apply, G]
  rw [coordPlusFormsFamily_inr]
  have hsum : (∑ z ∈ S_diff.attach,
        boolToZMod p (coordPlusFormsFamily p Φ (Sum.inl z.1) x).down *
          (φ - ψ) (Pi.single z.1 1)) =
      (φ - ψ) (cubeVec p x) := by
    simp_rw [coordPlusFormsFamily_inl, ← cubeVec_apply]
    rw [Finset.sum_attach S_diff (fun z ↦ cubeVec p x z * (φ - ψ) (Pi.single z 1)),
      linearForm_apply_eq_sum_support (φ - ψ) (cubeVec p x)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    congr 3
    exact Subsingleton.elim _ _
  rw [hsum, LinearMap.sub_apply, add_sub_cancel]

private lemma subsetCor_ge_neg_of_notMem_supportBall {n s m p r : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) {α : ℝ} {A : Fin s → Finset (Fin n → Bool)} (hA : ∀ i, (A i).Nonempty)
    {Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p)} {idx : Fin m → Fin s}
    (hidx_good : ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
        α ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁)) (fun x ↦ φ (cubeVec p x)) ∧
        α ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂)) (fun x ↦ φ (cubeVec p x))) →
      φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r))
    {φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hnot : φ ∉ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)) :
    -((m - 1 : ℝ) * α) ≤
      subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t)) (fun x ↦ φ (cubeVec p x)) := by
  let F_φ : (Fin n → Bool) → ZMod p := fun x ↦ φ (cubeVec p x)
  have hno_two : ¬ ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
      α ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁)) F_φ ∧
      α ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂)) F_φ := fun hex ↦ hnot (hidx_good φ hex)
  have hex_one : ∃ t₀ : Fin m, ∀ t ≠ t₀,
      pmfTV (subsetPushPMF (A (idx t)) (hA (idx t)) F_φ) (PMF.uniformFintype (ZMod p)) ≤ α := by
    by_cases hex : ∃ t₀ : Fin m, α ≤ subsetTVUniform (A (idx t₀)) (hA (idx t₀)) F_φ
    · obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨t₀, fun t hne ↦ ?_⟩
      rw [← subsetTVUniform_def]; by_contra! hlt; exact hno_two ⟨t, t₀, hne, hlt.le, ht₀⟩
    · push Not at hex
      exact ⟨⟨0, by omega⟩, fun t _ ↦ by rw [← subsetTVUniform_def]; exact (hex t).le⟩
  rw [subsetCor_def]
  exact neg_mul_le_pmfCor_of_pmfTV_uniform_le_except_one hm hex_one

private lemma subsetCor_ge_neg_of_mem_supportBall {n s m p r B : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (hr : 1 ≤ r) (hB : 1 ≤ B) {η : ℝ} (hη : 0 < η)
    {R : Finset (Fin s)} {A : Fin s → Finset (Fin n → Bool)} (hA : ∀ i, (A i).Nonempty)
    {Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p)} {I : Finset (Fin n ⊕ ↥Φ)}
    (hirr : ∀ i ∈ R,
      irreducibleSupport (A i) (hA i) (coordPlusFormsFamily p Φ) (3 * r + B) η = I)
    (hdiam :
      by
        classical
        exact subsetFamilyDiam R A (fun i _ ↦ hA i)
          (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η)
    {idx : Fin m → Fin s} (hidxR : ∀ t : Fin m, idx t ∈ R)
    {φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hmem : φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)) :
    -((m - 1 : ℝ) * (10 * (p : ℝ) ^ (3 * r + B) * Real.sqrt ((3 * r + B : ℕ) : ℝ) *
        η ^ ((1 : ℝ) / 4))) ≤
      subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t)) (fun x ↦ φ (cubeVec p x)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  obtain ⟨ψ, hψ, hball⟩ := Set.mem_iUnion₂.mp hmem
  obtain ⟨T, G, hTk, hcomp⟩ := linearForm_mem_supportBall_factor_coordPlusForms hB Φ hψ hball
  have hk : 1 ≤ 3 * r + B := by omega
  have hbound_nn : (0 : ℝ) ≤ 10 * (p : ℝ) ^ (3 * r + B) * Real.sqrt ((3 * r + B : ℕ) : ℝ) *
      η ^ ((1 : ℝ) / 4) := by positivity
  have hcard_cod : ∀ z : Fin n ⊕ ↥Φ,
      Fintype.card (coordPlusExtCod (Fin n) (fun _ : ↥Φ ↦ ZMod p) z) ≤ p := by
    rintro (j | χ)
    · rw [card_coordPlusExtCod_inl]; exact hp_prime.two_le
    · rw [card_coordPlusExtCod_inr, ZMod.card]
  have hdiam_I : subsetFamilyDiam R A (fun i _ ↦ hA i)
      (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η := by convert hdiam using 2
  have hdiam_φ : subsetDiam (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
      (fun x ↦ φ (cubeVec p x)) ≤
      10 * (p : ℝ) ^ (3 * r + B) * Real.sqrt ((3 * r + B : ℕ) : ℝ) * η ^ ((1 : ℝ) / 4) := by
    rw [subsetDiam_le_iff hbound_nn]
    intro t₁ t₂
    have hI₁ := hirr (idx t₁) (hidxR t₁)
    have hI₂ := hirr (idx t₂) (hidxR t₂)
    have hcongr : ∀ {J₁ J₂ : Finset (Fin n ⊕ ↥Φ)}, J₁ = J₂ →
        subsetTV (A (idx t₁)) (hA (idx t₁)) (A (idx t₂)) (hA (idx t₂))
          (fun x (z : J₁) ↦ coordPlusFormsFamily p Φ z.1 x) =
        subsetTV (A (idx t₁)) (hA (idx t₁)) (A (idx t₂)) (hA (idx t₂))
          (fun x (z : J₂) ↦ coordPlusFormsFamily p Φ z.1 x) := by intro J₁ J₂ hJ; subst hJ; rfl
    have hTV_I : subsetTV (A (idx t₁)) (hA (idx t₁)) (A (idx t₂)) (hA (idx t₂))
        (fun x (z : irreducibleSupport (A (idx t₁)) (hA (idx t₁))
          (coordPlusFormsFamily p Φ) (3 * r + B) η) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η := by
      rw [hcongr hI₁]; exact (subsetTV_le_subsetFamilyDiam (hidxR t₁) (hidxR t₂)).trans hdiam_I
    rw [hcomp]
    exact (subsetTV_comp_le _ _ _ _ _ G).trans (subsetTV_le_of_eq_irreducibleSupport hk
      hp_prime.pos hη (coordPlusFormsFamily p Φ) hcard_cod (A (idx t₁)) (hA (idx t₁))
      (A (idx t₂)) (hA (idx t₂)) (hI₁.trans hI₂.symm) hTV_I hTk)
  rw [subsetCor_def]; rw [subsetDiam_def] at hdiam_φ
  exact neg_mul_le_pmfCor_of_pmfDiam_le hm hbound_nn hdiam_φ

private lemma subsetPushPMF_congr_set {ι D : Type*} {S₁ S₂ : Finset (ι → Bool)}
    (h : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (F : (ι → Bool) → D) :
    subsetPushPMF S₁ h₁ F = subsetPushPMF S₂ h₂ F := by subst h; rfl

private lemma subsetCor_fin_zero_nonneg {m p : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (B_fam : Fin m → Finset (Fin 0 → Bool)) (hB : ∀ t, (B_fam t).Nonempty)
    (F : (Fin 0 → Bool) → ZMod p) : 0 ≤ subsetCor B_fam hB F := by
  have huniv : ∀ t : Fin m, B_fam t = Finset.univ := fun t ↦ by
    obtain ⟨x₀, hx₀⟩ := hB t
    ext x; simp only [Finset.mem_univ, iff_true]
    exact (funext fun i ↦ Fin.elim0 i : x = x₀) ▸ hx₀
  have hpmf : (fun t ↦ subsetPushPMF (B_fam t) (hB t) F) =
      (fun _ : Fin m ↦ subsetPushPMF (Finset.univ : Finset (Fin 0 → Bool))
        Finset.univ_nonempty F) :=
    funext fun t ↦ subsetPushPMF_congr_set (huniv t) (hB t) Finset.univ_nonempty F
  rw [subsetCor_def, hpmf, ← subsetCor_def]
  exact subsetCor_const_ge_zero hm Finset.univ Finset.univ_nonempty F

/-- **Almost positive correlations for mod-$p$ linear forms on dense cube subsets**: for every
prime `p`, integer `m ≥ 2`, and parameters `δ > 0`, `ν > 0`, `ε > 0`, there exists `C_cor > 0`
depending only on `p`, `m`, `δ`, `ν`, and `ε` such that for every `n : ℕ`, `s ≥ 1`, and nonempty
subsets `A : Fin s → Finset (Fin n → Bool)` each of density at least `δ`, there is a subset
`R : Finset (Fin s)` of size at least `s / (n + 1) ^ C_cor` such that for at least
`(1 - ε) * (#R) ^ m` tuples `idx ∈ R ^ m`, every mod-`p` linear form
`φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p` satisfies
`-ν ≤ subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t)) (fun x ↦ φ (cubeVec p x))`. -/
theorem almost_positive_correlations (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m)
    {δ ν ε : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (hε : 0 < ε) :
    ∃ C_cor : ℝ, 0 < C_cor ∧
      ∀ (n s : ℕ), 1 ≤ s → ∀ (A : Fin s → Finset (Fin n → Bool))
        (hA : ∀ i, (A i).Nonempty),
        (∀ i, δ ≤ subsetDensity (A i)) →
        ∃ R : Finset (Fin s),
          (s : ℝ) / (n + 1 : ℝ) ^ C_cor ≤ (#R : ℝ) ∧
          (1 - ε) * (#R : ℝ) ^ m ≤
            (by
              classical
              exact (#((Fintype.piFinset fun _ : Fin m ↦ R).filter fun idx ↦
                ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                  -ν ≤ subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
                    (fun x ↦ φ (cubeVec p x))) : ℝ)) := by
  have hp_prime : p.Prime := Fact.out
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let α : ℝ := ν / (m - 1 : ℝ)
  have hα : 0 < α := div_pos hν hm1_pos
  obtain ⟨B, hB, r, hr, hprop⟩ := exists_set_R_for_correlation p hδ hα
  let k : ℕ := 3 * r + B
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  let M_prox : ℝ := 10 * (p : ℝ) ^ k * Real.sqrt (k : ℝ)
  have hM_prox_pos : 0 < M_prox := by positivity
  let q_eta : ℝ := α / M_prox
  have hq_eta_pos : 0 < q_eta := div_pos hα hM_prox_pos
  let η : ℝ := q_eta ^ 4
  have hη : 0 < η := pow_pos hq_eta_pos 4
  have hη_bound :
      (m - 1 : ℝ) * (10 * (p : ℝ) ^ (3 * r + B) * Real.sqrt ((3 * r + B : ℕ) : ℝ) *
        η ^ ((1 : ℝ) / 4)) = ν := by
    have hq : η ^ ((1 : ℝ) / 4) = q_eta := by
      dsimp only [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq_eta_pos.le]; norm_num
    rw [hq]
    change (m - 1 : ℝ) * (M_prox * ((ν / (m - 1 : ℝ)) / M_prox)) = ν
    rw [mul_div_cancel₀ _ hM_prox_pos.ne', mul_div_cancel₀ _ hm1_pos.ne']
  obtain ⟨A_exp, hA_exp, A', _, _, _, hR_gen⟩ := hprop hm hη hε
  let C_nat : ℕ := A' + A_exp
  have hC_nat_pos : (0 : ℝ) < (C_nat : ℝ) := by exact_mod_cast (by omega : 0 < C_nat)
  refine ⟨(C_nat : ℝ), hC_nat_pos, fun n s hs A hA hdens ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Nat.cast_zero, zero_add, Real.one_rpow, div_one, Finset.card_univ, Fintype.card_fin]
    · refine (mul_le_of_le_one_left (by positivity) (by linarith : 1 - ε ≤ 1)).trans_eq ?_
      have hcard_pi :
          (#(Fintype.piFinset fun _ : Fin m ↦ (Finset.univ : Finset (Fin s))) : ℝ) =
            (#(Finset.univ : Finset (Fin s)) : ℝ) ^ m := by
        rw [Fintype.card_piFinset, Finset.prod_const, Nat.cast_pow]
        simp
      refine hcard_pi.symm.trans ?_
      symm
      refine cast_card_filter_eq_of_forall _ ?_
      intro idx _ φ
      exact (neg_nonpos.mpr hν.le).trans (subsetCor_fin_zero_nonneg (by omega)
        (fun t ↦ A (idx t)) (fun t ↦ hA (idx t)) (fun x ↦ φ (cubeVec p x)))
  · obtain ⟨R, Φ, I, _, hR_size, _, _, hgood, hirr, hdiam⟩ := hR_gen n s hs A hA hdens
    refine ⟨R, ?_, hgood.trans ?_⟩
    · have hn2 : (2 : ℝ) ≤ (n + 1 : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        linarith
      have hA'_pow : (A' : ℝ) ≤ (n + 1 : ℝ) ^ A' :=
        (by exact_mod_cast (@Nat.lt_two_pow_self A').le : (A' : ℝ) ≤ (2 : ℝ) ^ A').trans
          (pow_le_pow_left₀ (by norm_num) hn2 A')
      have hden : (A' : ℝ) * (n + 1 : ℝ) ^ A_exp ≤ (n + 1 : ℝ) ^ (C_nat : ℝ) := by
        rw [Real.rpow_natCast]
        exact (mul_le_mul_of_nonneg_right hA'_pow (by positivity)).trans_eq
          (pow_add (n + 1 : ℝ) A' A_exp).symm
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by positivity) hden).trans hR_size
    · refine cast_card_filter_mono _ ?_
      intro idx hpi hidx φ
      by_cases hmem : φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)
      · have hcor := subsetCor_ge_neg_of_mem_supportBall hm hr hB hη hA hirr hdiam
          (fun t ↦ (Fintype.mem_piFinset.mp hpi) t) hmem
        rwa [hη_bound] at hcor
      · have hcor := subsetCor_ge_neg_of_notMem_supportBall hm hA hidx hmem
        rwa [show (m - 1 : ℝ) * α = ν from mul_div_cancel₀ ν hm1_pos.ne'] at hcor

end AlmostPositiveCorrelations

/-! ### 4. Intended-Domain Non-Vacuity Witness on `Fin 3 → Bool` over `ZMod 3` -/

section Witness

/-- Concrete intended-domain non-vacuity witness on `p = 3`, `m = 2`, `n = 3`, `s = 2`:
the two distinct half-cubes `A₀ = {x | x 0 = false}` and `A₁ = {x | x 1 = false}` in
`Fin 3 → Bool` each have density `1 / 2`, exhibit genuine negative correlation `-1 / 12` on the
difference form `coordForm 3 0 - coordForm 3 1`, and jointly inhabit every hypothesis of
`almost_positive_correlations`, yielding `C_cor > 0`, a nonempty subset `R ⊆ Fin 2` of size at
least `2 / 4 ^ C_cor`, and a pair `idx ∈ R ^ 2` on which all `27` mod-`3` linear forms have
correlation at least `-1 / 10`. -/
theorem almost_positive_correlations_fin_three_zmod_three_witness :
    let A₀ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
    let A₁ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 1 = false
    let A : Fin 2 → Finset (Fin 3 → Bool) := ![A₀, A₁]
    let φ₀₁ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0 - coordForm 3 1
    ∃ (hA : ∀ i : Fin 2, (A i).Nonempty),
      Nontrivial (Fin 3) ∧
      Nontrivial (Fin 2) ∧
      A 0 ≠ A 1 ∧
      (∀ i : Fin 2, subsetDensity (A i) = 1 / 2) ∧
      subsetCor A hA (fun x ↦ φ₀₁ (cubeVec 3 x)) = -1 / 12 ∧
      ∃ C_cor : ℝ, 0 < C_cor ∧
        ∃ R : Finset (Fin 2),
          R.Nonempty ∧
          (2 : ℝ) / (4 : ℝ) ^ C_cor ≤ (#R : ℝ) ∧
          (1 / 2 : ℝ) * (#R : ℝ) ^ 2 ≤
            (by
              classical
              exact (#((Fintype.piFinset fun _ : Fin 2 ↦ R).filter fun idx ↦
                ∀ φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3,
                  -(1 / 10 : ℝ) ≤ subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
                    (fun x ↦ φ (cubeVec 3 x))) : ℝ)) ∧
          ∃ idx ∈ Fintype.piFinset (fun _ : Fin 2 ↦ R),
            ∀ φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3,
              -(1 / 10 : ℝ) ≤ subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
                (fun x ↦ φ (cubeVec 3 x)) := by
  dsimp only
  let A₀ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 0 = false
  let A₁ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x 1 = false
  let A : Fin 2 → Finset (Fin 3 → Bool) := ![A₀, A₁]
  let φ₀₁ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0 - coordForm 3 1
  have hA₀ : A₀.Nonempty := ⟨fun _ ↦ false, by decide⟩
  have hA₁ : A₁.Nonempty := ⟨fun _ ↦ false, by decide⟩
  have hA : ∀ i : Fin 2, (A i).Nonempty := fun i ↦ by fin_cases i <;> assumption
  have hcard₀ : #A₀ = 4 := by decide
  have hcard₁ : #A₁ = 4 := by decide
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h0_not12 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h1_not2 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  have hc00 : #(A₀.filter fun x ↦ φ₀₁ (cubeVec 3 x) = 0) = 2 := by decide
  have hc10 : #(A₁.filter fun x ↦ φ₀₁ (cubeVec 3 x) = 0) = 2 := by decide
  have hc01 : #(A₀.filter fun x ↦ φ₀₁ (cubeVec 3 x) = 1) = 0 := by decide
  have hc12 : #(A₁.filter fun x ↦ φ₀₁ (cubeVec 3 x) = 2) = 0 := by decide
  have hne : A 0 ≠ A 1 := by
    intro heq
    have hmem : (fun i : Fin 3 ↦ decide (i = 1)) ∈ A 0 := by decide
    rw [heq] at hmem
    exact absurd hmem (by decide)
  have hdens : ∀ i : Fin 2, subsetDensity (A i) = 1 / 2 := fun i ↦ by
    fin_cases i
    · change subsetDensity A₀ = 1 / 2
      rw [subsetDensity_def, hcard₀, Fintype.card_fin]; norm_num
    · change subsetDensity A₁ = 1 / 2
      rw [subsetDensity_def, hcard₁, Fintype.card_fin]; norm_num
  have hcor_neg : subsetCor A hA (fun x ↦ φ₀₁ (cubeVec 3 x)) = -1 / 12 := by
    rw [subsetCor_eq, ZMod.card, huniv3, Finset.sum_insert h0_not12, Finset.sum_insert h1_not2,
      Finset.sum_singleton]
    simp_rw [Fin.prod_univ_two]
    change (subsetProb A₀ hA₀ (fun x ↦ φ₀₁ (cubeVec 3 x) = 0) *
          subsetProb A₁ hA₁ (fun x ↦ φ₀₁ (cubeVec 3 x) = 0) +
        (subsetProb A₀ hA₀ (fun x ↦ φ₀₁ (cubeVec 3 x) = 1) *
            subsetProb A₁ hA₁ (fun x ↦ φ₀₁ (cubeVec 3 x) = 1) +
          subsetProb A₀ hA₀ (fun x ↦ φ₀₁ (cubeVec 3 x) = 2) *
            subsetProb A₁ hA₁ (fun x ↦ φ₀₁ (cubeVec 3 x) = 2))) -
        1 / ((3 : ℕ) : ℝ) ^ (2 - 1) = -1 / 12
    simp_rw [subsetProb_eq_card_filter_div, hcard₀, hcard₁]
    rw [hc00, hc10, hc01, hc12]; norm_num
  have _hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨C_cor, hC_pos, hthm⟩ := almost_positive_correlations 3 (m := 2) le_rfl
    (δ := 1 / 2) (ν := 1 / 10) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R, hR_size, hR_good⟩ := hthm 3 2 (by norm_num) A hA (fun i ↦ (hdens i).ge)
  have hR_size' : (2 : ℝ) / (4 : ℝ) ^ C_cor ≤ (#R : ℝ) := by
    simpa only [Nat.cast_ofNat, show (3 + 1 : ℝ) = 4 by norm_num] using hR_size
  have hR_ne : R.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (by positivity) hR_size'
  have hR_good' : (1 / 2 : ℝ) * (#R : ℝ) ^ 2 ≤
      (by
        classical
        exact (#((Fintype.piFinset fun _ : Fin 2 ↦ R).filter fun idx ↦
          ∀ φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3,
            -(1 / 10 : ℝ) ≤ subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
              (fun x ↦ φ (cubeVec 3 x))) : ℝ)) := by linarith [hR_good]
  classical
  have hfilt_ne : (((Fintype.piFinset fun _ : Fin 2 ↦ R).filter fun idx ↦
      ∀ φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3,
        -(1 / 10 : ℝ) ≤ subsetCor (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
          (fun x ↦ φ (cubeVec 3 x)))).Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have hR_pos : (0 : ℝ) < (#R : ℝ) := Nat.cast_pos.mpr hR_ne.card_pos
    exact lt_of_lt_of_le (by positivity) (hR_good'.trans (cast_card_filter_mono _ fun _ _ h ↦ h))
  obtain ⟨idx, hidx⟩ := hfilt_ne
  rw [Finset.mem_filter] at hidx
  exact ⟨hA, inferInstance, inferInstance, hne, hdens, hcor_neg,
    C_cor, hC_pos, R, hR_ne, hR_size', hR_good', idx, hidx.1, hidx.2⟩

end Witness

end Papers.arxiv_2309_14229
end
