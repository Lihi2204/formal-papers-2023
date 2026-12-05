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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Papers.arxiv_2309_14229.BiasedForms
import Papers.arxiv_2309_14229.OverlapCore
import Papers.arxiv_2309_14229.ProximityHierarchy

/-!
# Uniform Overlap Lower Bounds for Mod-$p$ Linear Forms on Dense Cube Subsets

Formalization of Proposition `\label{Set Q for the proof of overlap}` from Section 3.3 and
Theorem `\label{Overlap bounded below}` from Section 1.3 of Thomas Karam's preprint
`arXiv:2309.14229v1`.

Given `s ≥ 1` nonempty subsets `A₁, ..., Aₛ ⊆ {0, 1}ⁿ` of density at least `δ > 0`, iterating both
the metric-entropy ball-cover extraction on `r`-ball covers of `α`-biased mod-`p` linear forms and
the set-version common-core extraction on `(3r + B)`-irreducible supports, followed by simplex
`ℓ¹`-covering on the common core `I`, yields a linear-sized subset `Q ⊆ Fin s` (`#Q ≥ c_ω * s`
with `c_ω > 0` independent of `n` and `s`) on which at least `(1 - ε) |Q|ᵐ` `m`-tuples in `Qᵐ`
simultaneously satisfy uniform `(2⁻¹)^((m + 1)(p - 1)) - ν` overlap lower bounds on every mod-`p`
linear form `φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p`.

## Main declarations

- `exists_set_Q_for_overlap`, `exists_set_Q_for_overlap_nat_div`, `exists_set_Q_for_overlap_span`:
  Proposition `\label{Set Q for the proof of overlap}` with `0 < A_real` (`A_real * s ≤ #Q`),
  equivalent reciprocal natural bound `1 ≤ A_inv` (`s / A_inv ≤ #Q`), and both `ψ ∈ Φ` and
  `ψ ∈ Submodule.span (ZMod p) (Φ : Set _)` versions of property (i).
- `not_exists_pos_nat_mul_set_Q_for_overlap`:
  Counterexample refuting a literal positive integer `1 ≤ A_nat` in `A_nat * s ≤ #Q` for
  Proposition `\label{Set Q for the proof of overlap}`.
- `overlap_bounded_below`:
  Theorem `\label{Overlap bounded below}`.
- `overlap_bounded_below_fin_three_zmod_three_witness`:
  Concrete intended-domain non-vacuity witness on `Fin 3 → Bool` over `ZMod 3`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 1.3 and Section 3.3):
  - Proposition `\label{Set Q for the proof of overlap}` (lines 567–588):
    `exists_set_Q_for_overlap`, `exists_set_Q_for_overlap_nat_div`, `exists_set_Q_for_overlap_span`.
  - Theorem `\label{Overlap bounded below}` (lines 251–255, proof lines 594–601):
    `overlap_bounded_below`, `overlap_bounded_below_fin_three_zmod_three_witness`.

## Formalization Notes

- In `arXiv:2309.14229v1` Proposition `\label{Set Q for the proof of overlap}` (line 567), the prose
  writes "positive integers $A, C > 0$" together with "$|Q| \ge A s$", whereas the proof (lines
  586–588) and Theorem `\label{Overlap bounded below}` (line 253, `$|Q| \ge c_\omega s$` for real
  `$c_\omega > 0$`) produce a small positive real constant `$A \in (0, 1]$` (equivalently
  `$|Q| \ge s / A_{\mathrm{inv}}$` for an integer `$A_{\mathrm{inv}} \ge 1$`). Taking an integer
  `$A \ge 1$` in `$|Q| \ge A s$` is impossible for `$s \ge 1$` with disjoint point-mass subsets
  (`not_exists_pos_nat_mul_set_Q_for_overlap`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2309_14229

open BooleanCube

/-! ### 1. Combinatorial Counting and Bad-Pair to Good-Tuple Lifting -/

section TupleCounting

private lemma cast_card_filter_mono {α : Type*} (S : Finset α) {P Q : α → Prop}
    {dP : DecidablePred P} {dQ : DecidablePred Q} (h : ∀ x ∈ S, P x → Q x) :
    (#(@Finset.filter α P dP S) : ℝ) ≤ (#(@Finset.filter α Q dQ S) : ℝ) :=
  Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ by
    rw [@Finset.mem_filter α P dP S x] at hx
    exact (@Finset.mem_filter α Q dQ S x).mpr ⟨hx.1, h x hx.1 hx.2⟩)

private lemma card_filter_add_card_filter_not {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] :
    #(S.filter P) + #(S.filter fun x ↦ ¬ P x) = #S := by
  classical
  have hdj : Disjoint (S.filter P) (S.filter fun x ↦ ¬ P x) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_piFinset_bad_coord_pair_le {κ : Type*} {m : ℕ}
    (t₁ t₂ : Fin m) (Q : Finset κ) (Bad : κ → κ → Prop) [DecidableRel Bad] :
    #((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦ Bad (idx t₁) (idx t₂)) ≤
      #((Q ×ˢ Q).filter fun q ↦ Bad q.1 q.2) *
        (#Q) ^ Fintype.card ((Finset.univ.erase t₁).erase t₂) := by
  classical
  let Rest : Finset (Fin m) := (Finset.univ.erase t₁).erase t₂
  let BadQ : Finset (κ × κ) := (Q ×ˢ Q).filter fun q ↦ Bad q.1 q.2
  let RestPi : Finset (Rest → κ) := Fintype.piFinset fun _ : Rest ↦ Q
  let f : (Fin m → κ) → (κ × κ) × (Rest → κ) :=
    fun idx ↦ ((idx t₁, idx t₂), fun s : Rest ↦ idx s.1)
  have hmaps : ∀ idx ∈
      (Fintype.piFinset fun _ : Fin m ↦ Q).filter (fun idx ↦ Bad (idx t₁) (idx t₂)),
      f idx ∈ BadQ ×ˢ RestPi := by
    intro idx hidx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hidx
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hidx.1 t₁, hidx.1 t₂⟩, hidx.2⟩,
        Fintype.mem_piFinset.mpr fun s : Rest ↦ hidx.1 s.1⟩
  have hinj : Set.InjOn f
      (((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦ Bad (idx t₁) (idx t₂)) : Set _) := by
    intro idx₁ _ idx₂ _ heq
    have h1 : idx₁ t₁ = idx₂ t₁ := congrArg (fun p ↦ p.1.1) heq
    have h2 : idx₁ t₂ = idx₂ t₂ := congrArg (fun p ↦ p.1.2) heq
    have hrest : (fun s : Rest ↦ idx₁ s.1) = fun s : Rest ↦ idx₂ s.1 := congrArg Prod.snd heq
    funext t
    by_cases ht₁ : t = t₁
    · exact ht₁ ▸ h1
    · by_cases ht₂ : t = t₂
      · exact ht₂ ▸ h2
      · have htR : t ∈ Rest :=
          Finset.mem_erase.mpr ⟨ht₂, Finset.mem_erase.mpr ⟨ht₁, Finset.mem_univ t⟩⟩
        exact congrFun hrest ⟨t, htR⟩
  refine (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]

private lemma card_goodTuples_ge_of_badPairs_le {κ : Type*}
    {m : ℕ} (hm : 2 ≤ m) {L' Q : Finset κ} (hQL : Q ⊆ L')
    (Bad : κ → κ → Prop) [DecidableRel Bad] {c τ ε : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    (hcardQ : c * (#L' : ℝ) ≤ (#Q : ℝ))
    (hbad : (#((L' ×ˢ L').filter fun q ↦ Bad q.1 q.2) : ℝ) ≤ τ * (#L' : ℝ) ^ 2)
    (hε : (m : ℝ) ^ 2 * (τ * c⁻¹ ^ 2) ≤ ε) :
    (1 - ε) * (#Q : ℝ) ^ m ≤
      (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
        ¬ ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ Bad (idx t₁) (idx t₂)) : ℝ) := by
  classical
  let Qm : Finset (Fin m → κ) := Fintype.piFinset fun _ : Fin m ↦ Q
  let BadQ : Finset (κ × κ) := (Q ×ˢ Q).filter fun q ↦ Bad q.1 q.2
  have hL'_le : (#L' : ℝ) ≤ c⁻¹ * (#Q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcardQ (inv_pos.mpr hc).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
  have hBadQ_le : (#BadQ : ℝ) ≤ (τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ 2 := by
    have hsub : BadQ ⊆ (L' ×ˢ L').filter fun q ↦ Bad q.1 q.2 :=
      Finset.filter_subset_filter _ (Finset.product_subset_product hQL hQL)
    have hsq : (#L' : ℝ) ^ 2 ≤ (c⁻¹ * (#Q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL'_le 2
    calc
      (#BadQ : ℝ) ≤ (#((L' ×ˢ L').filter fun q ↦ Bad q.1 q.2) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ τ * (#L' : ℝ) ^ 2 := hbad
      _ ≤ τ * (c⁻¹ * (#Q : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hτ
      _ = (τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ 2 := by ring
  let Pairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2
  let BadTup : Finset (Fin m → κ) :=
    Qm.filter fun idx ↦ ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ Bad (idx t₁) (idx t₂)
  have hBadTup_sub :
      BadTup ⊆ Pairs.biUnion fun p ↦ Qm.filter fun idx ↦ Bad (idx p.1) (idx p.2) := by
    intro idx hidx
    rw [Finset.mem_filter] at hidx
    obtain ⟨hqm, t₁, t₂, hne, hb⟩ := hidx
    exact Finset.mem_biUnion.mpr ⟨(t₁, t₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
      Finset.mem_filter.mpr ⟨hqm, hb⟩⟩
  have hpair_term : ∀ p ∈ Pairs,
      (#(Qm.filter fun idx ↦ Bad (idx p.1) (idx p.2)) : ℝ) ≤
        (τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ m := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hcard_rest : 2 + Fintype.card ((Finset.univ.erase p.1).erase p.2) = m := by
      have hp2_mem : p.2 ∈ (Finset.univ : Finset (Fin m)).erase p.1 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩
      rw [Fintype.card_coe, Finset.card_erase_of_mem hp2_mem,
        Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
      omega
    have hnat := card_piFinset_bad_coord_pair_le p.1 p.2 Q Bad
    have hcast : (#(Qm.filter fun idx ↦ Bad (idx p.1) (idx p.2)) : ℝ) ≤
        (#BadQ : ℝ) * (#Q : ℝ) ^ Fintype.card ((Finset.univ.erase p.1).erase p.2) := by
      exact_mod_cast hnat
    calc
      (#(Qm.filter fun idx ↦ Bad (idx p.1) (idx p.2)) : ℝ)
          ≤ ((τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ 2) *
              (#Q : ℝ) ^ Fintype.card ((Finset.univ.erase p.1).erase p.2) :=
            hcast.trans (mul_le_mul_of_nonneg_right hBadQ_le (by positivity))
      _ = (τ * c⁻¹ ^ 2) * ((#Q : ℝ) ^ 2 *
            (#Q : ℝ) ^ Fintype.card ((Finset.univ.erase p.1).erase p.2)) := by ring
      _ = (τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ m := by rw [← pow_add, hcard_rest]
  have hPairs_le : (#Pairs : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h1 : #Pairs ≤ #(Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)) :=
      Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    rw [sq]; exact_mod_cast h1
  have hBadTup_le : (#BadTup : ℝ) ≤ ε * (#Q : ℝ) ^ m := by
    have hbi : (#BadTup : ℝ) ≤
        ∑ p ∈ Pairs, (#(Qm.filter fun idx ↦ Bad (idx p.1) (idx p.2)) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBadTup_sub).trans Finset.card_biUnion_le
    calc
      (#BadTup : ℝ) ≤ ∑ _p ∈ Pairs, (τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ m :=
        hbi.trans (Finset.sum_le_sum hpair_term)
      _ = (#Pairs : ℝ) * ((τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * ((τ * c⁻¹ ^ 2) * (#Q : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hPairs_le (by positivity)
      _ = ((m : ℝ) ^ 2 * (τ * c⁻¹ ^ 2)) * (#Q : ℝ) ^ m := by ring
      _ ≤ ε * (#Q : ℝ) ^ m := mul_le_mul_of_nonneg_right hε (by positivity)
  let GoodTup : Finset (Fin m → κ) :=
    Qm.filter fun idx ↦ ¬ ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ Bad (idx t₁) (idx t₂)
  have htot : #BadTup + #GoodTup = (#Q) ^ m := by
    have h1 : #BadTup + #GoodTup = #Qm := card_filter_add_card_filter_not Qm _
    rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have htot_r : (#BadTup : ℝ) + (#GoodTup : ℝ) = (#Q : ℝ) ^ m := by exact_mod_cast htot
  linarith [hBadTup_le]

private lemma card_codomain_coordPlusForms_le (n p : ℕ) [Fact p.Prime]
    (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
    (I : Finset (Fin n ⊕ ↥Φ)) {C : ℕ} (hIC : #I ≤ C) :
    (by
      classical
      exact Fintype.card (∀ z : I, coordPlusExtCod (Fin n) (fun _ : ↥Φ ↦ ZMod p) z.1)) ≤ p ^ C := by
  classical
  have hp : p.Prime := Fact.out
  rw [Fintype.card_pi]
  have hprod : (∏ z : I, Fintype.card (coordPlusExtCod (Fin n) (fun _ : ↥Φ ↦ ZMod p) z.1)) ≤
      ∏ _z : I, p := Finset.prod_le_prod fun z _ ↦ by
    rcases z.1 with i | ψ
    · rw [card_coordPlusExtCod_inl]; exact hp.two_le
    · rw [card_coordPlusExtCod_inr, ZMod.card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hprod
  exact hprod.trans (Nat.pow_le_pow_right hp.pos hIC)

end TupleCounting

/-! ### 2. Proposition `\label{Set Q for the proof of overlap}` and Integer-`A` Errata Refutation -/

section SetQForOverlap

/-- **Structure set $Q$ for overlap bounded below**:
given prime `p` and `δ, α > 0`, there exist `B, r ≥ 1` depending only on `p, δ, α` such that for all
`m ≥ 2` and `η, ε > 0`, there exist `A_real > 0` and `C ≥ 1` depending only on `p, m, δ, η, α, ε`
(uniform in `n` and `s`) so that every family `A : Fin s → Finset (Fin n → Bool)` (`1 ≤ s`) of
subsets of density at least `δ` admits `Q ⊆ Fin s` with `A_real * s ≤ #Q`, `#Φ ≤ B`, and `#I ≤ C`
satisfying properties (i), (ii), and (iii). -/
theorem exists_set_Q_for_overlap (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {η ε : ℝ}, 0 < η → 0 < ε →
        ∃ A_real : ℝ, 0 < A_real ∧ ∃ C : ℕ, 1 ≤ C ∧
          ∀ (n s : ℕ), 1 ≤ s → ∀ (A : Fin s → Finset (Fin n → Bool))
            (hA : ∀ i, (A i).Nonempty),
            (∀ i, δ ≤ subsetDensity (A i)) →
            ∃ (Q : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
              (I : Finset (Fin n ⊕ ↥Φ)),
              Q.Nonempty ∧
              A_real * (s : ℝ) ≤ (#Q : ℝ) ∧
              #Φ ≤ B ∧
              #I ≤ C ∧
              (1 - ε) * (#Q : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
                    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        α ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁))
                          (fun x ↦ φ (cubeVec p x)) ∧
                        α ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂))
                          (fun x ↦ φ (cubeVec p x))) →
                      φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)) : ℝ)) ∧
              (1 - ε) * (#Q : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
                    ∀ f : Fin n ⊕ ↥Φ,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        f ∈ irreducibleSupport (A (idx t₁)) (hA (idx t₁))
                          (coordPlusFormsFamily p Φ) (3 * r + B) η ∧
                        f ∈ irreducibleSupport (A (idx t₂)) (hA (idx t₂))
                          (coordPlusFormsFamily p Φ) (3 * r + B) η) →
                      f ∈ I) : ℝ)) ∧
              (by
                classical
                exact subsetFamilyDiam Q A (fun i _ ↦ hA i)
                  (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let δ_eff : ℝ := min δ 1
  have hδ_eff_pos : 0 < δ_eff := lt_min hδ zero_lt_one
  have hδ_eff_le1 : δ_eff ≤ 1 := min_le_right δ 1
  obtain ⟨B, hB, r, hr, hcov⟩ := exists_supportBall_cover_biased_linearForms.{0} p hδ_eff_pos hα
  refine ⟨B, hB, r, hr, fun {m} hm {η ε} hη hε ↦ ?_⟩
  let k : ℕ := 3 * r + B
  have hk1 : 1 ≤ k := by omega
  let C_real : ℝ :=
    (k : ℝ) * ((k + 1).factorial : ℝ) * (η⁻¹ * Real.log (δ_eff⁻¹ * (p : ℝ) ^ B)) ^ k
  let C : ℕ := Nat.ceil C_real + 1
  have hC1 : 1 ≤ C := Nat.le_add_left 1 _
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  obtain ⟨c_diam, hc_diam_pos, hc_diam⟩ :=
    exists_subfamily_subsetFamilyDiam_le.{0, 0, 0} (p ^ C) hη
  let ε'' : ℝ := min 1 (ε / ((m : ℝ) ^ 2 * c_diam⁻¹ ^ 2 + 1))
  have hε''_pos : 0 < ε'' := lt_min zero_lt_one (div_pos hε (by positivity))
  have hε''_le_C : ε'' ≤ (C : ℝ) := (min_le_left _ _).trans (by exact_mod_cast hC1)
  let c₁ : ℝ := c_diam * (ε'' / (C : ℝ)) ^ C
  have hc₁_pos : 0 < c₁ := by positivity
  let ε' : ℝ := min 1 (ε / ((m : ℝ) ^ 2 * c₁⁻¹ ^ 2 + 1))
  have hε'_pos : 0 < ε' := lt_min zero_lt_one (div_pos hε (by positivity))
  have hε'_le_B : ε' ≤ (B : ℝ) := (min_le_left _ _).trans (by exact_mod_cast hB)
  let A_real : ℝ := c₁ * (ε' / (B : ℝ)) ^ B
  have hA_real_pos : 0 < A_real := by positivity
  refine ⟨A_real, hA_real_pos, C, hC1, fun n s hs A hA hδA ↦ ?_⟩
  classical
  have hδ_eff_A : ∀ i : Fin s, δ_eff ≤ subsetDensity (A i) :=
    fun i ↦ (min_le_left δ 1).trans (hδA i)
  let Φ_init : Fin s → Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :=
    fun i ↦ (hcov (A i) (hδ_eff_A i)).choose
  have hΦ_init_card : ∀ i ∈ (Finset.univ : Finset (Fin s)), #(Φ_init i) ≤ B :=
    fun i _ ↦ (hcov (A i) (hδ_eff_A i)).choose_spec.1
  have hΦ_init_cov : ∀ (i : Fin s) (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      α ≤ subsetTVUniform (A i) (hA i) (fun x ↦ φ (cubeVec p x)) →
        ∃ y ∈ Φ_init i, supportDist y φ ≤ r := by
    intro i φ hφ
    have hmem := (hcov (A i) (hδ_eff_A i)).choose_spec.2 φ hφ
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨y, hy, mem_supportBall_iff.mp hball⟩
  obtain ⟨L₁, _, Φ, Res, hL₁_card, hΦ_card, hRes_cov, hBad₁_le, _⟩ :=
    Finset.exists_ball_cover_iterated supportDist supportDist_self supportDist_triangle
      (Finset.univ : Finset (Fin s)) Φ_init hB (r := r) hε'_pos hε'_le_B hΦ_init_card
  let Irr : Fin s → Finset (Fin n ⊕ ↥Φ) :=
    fun i ↦ irreducibleSupport (A i) (hA i) (coordPlusFormsFamily p Φ) k η
  have hIrr_le_C : ∀ i ∈ L₁, #(Irr i) ≤ C := by
    intro i _
    have hcard_sub := card_irreducibleSubfamilies_coordPlusFormsFamily_le Φ (hA i) hk1
      hδ_eff_pos hη (hδ_eff_A i)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    have hδ_inv1 : 1 ≤ δ_eff⁻¹ := (one_le_inv₀ hδ_eff_pos).mpr hδ_eff_le1
    have hpow_le : (p : ℝ) ^ #Φ ≤ (p : ℝ) ^ B := pow_le_pow_right₀ hp1 hΦ_card
    have hprod1 : 1 ≤ δ_eff⁻¹ * (p : ℝ) ^ #Φ :=
      one_le_mul_of_one_le_of_one_le hδ_inv1 (one_le_pow₀ hp1)
    have hlog_nn : 0 ≤ Real.log (δ_eff⁻¹ * (p : ℝ) ^ #Φ) := Real.log_nonneg hprod1
    have hlog_le : Real.log (δ_eff⁻¹ * (p : ℝ) ^ #Φ) ≤ Real.log (δ_eff⁻¹ * (p : ℝ) ^ B) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hpow_k : (η⁻¹ * Real.log (δ_eff⁻¹ * (p : ℝ) ^ #Φ)) ^ k ≤
        (η⁻¹ * Real.log (δ_eff⁻¹ * (p : ℝ) ^ B)) ^ k :=
      pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hη.le) hlog_nn)
        (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hη.le)) k
    have hIrr_r : (#(Irr i) : ℝ) ≤ C_real := by
      have h1 : (#(Irr i) : ℝ) ≤
          (k : ℝ) *
            (#(irreducibleSubfamilies (A i) (hA i) (coordPlusFormsFamily p Φ) k η) : ℝ) := by
        exact_mod_cast card_irreducibleSupport_le (A i) (hA i) (coordPlusFormsFamily p Φ) k η
      calc
        (#(Irr i) : ℝ)
            ≤ (k : ℝ) * (((k + 1).factorial : ℝ) *
                (η⁻¹ * Real.log (δ_eff⁻¹ * (p : ℝ) ^ #Φ)) ^ k) :=
              h1.trans (mul_le_mul_of_nonneg_left hcard_sub (Nat.cast_nonneg k))
        _ ≤ (k : ℝ) * (((k + 1).factorial : ℝ) *
              (η⁻¹ * Real.log (δ_eff⁻¹ * (p : ℝ) ^ B)) ^ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_k (Nat.cast_nonneg _)) (Nat.cast_nonneg k)
        _ = C_real := by dsimp only [C_real]; ring
    have hceil : (#(Irr i) : ℝ) ≤ (C : ℝ) :=
      hIrr_r.trans ((Nat.le_ceil C_real).trans (by exact_mod_cast Nat.le_succ _))
    exact_mod_cast hceil
  obtain ⟨Q_pre, hQ_pre_L₁, I, hQ_pre_card, hI_card, _, hGoodPairs₂⟩ :=
    Finset.exists_common_core_iterated L₁ Irr hC1 hε''_pos hε''_le_C hIrr_le_C
  obtain ⟨Q, hQ_pre, hQ_diam_card, hQ_diam⟩ :=
    hc_diam (card_codomain_coordPlusForms_le n p Φ I hI_card) Q_pre A (fun i _ ↦ hA i)
      (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x)
  have hQ_L₁ : Q ⊆ L₁ := hQ_pre.trans hQ_pre_L₁
  have hQ_c₁ : c₁ * (#L₁ : ℝ) ≤ (#Q : ℝ) := by
    calc
      c₁ * (#L₁ : ℝ) = c_diam * ((ε'' / (C : ℝ)) ^ C * (#L₁ : ℝ)) := by dsimp only [c₁]; ring
      _ ≤ c_diam * (#Q_pre : ℝ) := mul_le_mul_of_nonneg_left hQ_pre_card hc_diam_pos.le
      _ ≤ (#Q : ℝ) := hQ_diam_card
  have hQ_size : A_real * (s : ℝ) ≤ (#Q : ℝ) := by
    have hL₁_s : (ε' / (B : ℝ)) ^ B * (s : ℝ) ≤ (#L₁ : ℝ) := by
      simpa [Finset.card_univ, Fintype.card_fin] using hL₁_card
    calc
      A_real * (s : ℝ) = c₁ * ((ε' / (B : ℝ)) ^ B * (s : ℝ)) := by dsimp only [A_real]; ring
      _ ≤ c₁ * (#L₁ : ℝ) := mul_le_mul_of_nonneg_left hL₁_s hc₁_pos.le
      _ ≤ (#Q : ℝ) := hQ_c₁
  have hQ_ne : Q.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    exact (mul_pos hA_real_pos hs_pos).trans_le hQ_size
  have hε'_bound : (m : ℝ) ^ 2 * (ε' * c₁⁻¹ ^ 2) ≤ ε := by
    have hle : ε' ≤ ε / ((m : ℝ) ^ 2 * c₁⁻¹ ^ 2 + 1) := min_le_right _ _
    have hden_pos : 0 < (m : ℝ) ^ 2 * c₁⁻¹ ^ 2 + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (m : ℝ) ^ 2 * c₁⁻¹ ^ 2)
    have hfrac : (ε / ((m : ℝ) ^ 2 * c₁⁻¹ ^ 2 + 1)) * ((m : ℝ) ^ 2 * c₁⁻¹ ^ 2) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      nlinarith [hε.le]
    linarith [show (m : ℝ) ^ 2 * (ε' * c₁⁻¹ ^ 2) = ε' * ((m : ℝ) ^ 2 * c₁⁻¹ ^ 2) by ring]
  have hgood₁_raw := card_goodTuples_ge_of_badPairs_le hm hQ_L₁
    (fun i j ↦ ∃ x ∈ Res i, ∃ y ∈ Res j, supportDist x y ≤ 2 * r)
    hc₁_pos hε'_pos.le hQ_c₁ hBad₁_le hε'_bound
  have hgood₁ : (1 - ε) * (#Q : ℝ) ^ m ≤
      (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
        ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
          (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
            α ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁)) (fun x ↦ φ (cubeVec p x)) ∧
            α ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂)) (fun x ↦ φ (cubeVec p x))) →
          φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)) : ℝ) := by
    refine hgood₁_raw.trans (cast_card_filter_mono _ fun idx hidx hno_bad φ hφ ↦ ?_)
    obtain ⟨t₁, t₂, hne, hα₁, hα₂⟩ := hφ
    have huL₁ : idx t₁ ∈ L₁ := hQ_L₁ ((Fintype.mem_piFinset.mp hidx) t₁)
    have hvL₁ : idx t₂ ∈ L₁ := hQ_L₁ ((Fintype.mem_piFinset.mp hidx) t₂)
    obtain ⟨y₁, hy₁_mem, hy₁_dist⟩ := hΦ_init_cov (idx t₁) φ hα₁
    obtain ⟨y₂, hy₂_mem, hy₂_dist⟩ := hΦ_init_cov (idx t₂) φ hα₂
    by_cases hy₁_res : y₁ ∈ Res (idx t₁)
    · by_cases hy₂_res : y₂ ∈ Res (idx t₂)
      · exfalso
        refine hno_bad ⟨t₁, t₂, hne, y₁, hy₁_res, y₂, hy₂_res, ?_⟩
        calc
          supportDist y₁ y₂ ≤ supportDist y₁ φ + supportDist φ y₂ := supportDist_triangle y₁ φ y₂
          _ = supportDist y₁ φ + supportDist y₂ φ := by rw [supportDist_comm φ y₂]
          _ ≤ 2 * r := by omega
      · obtain ⟨ψ, hψ, hψ_ball⟩ :=
          (hRes_cov (idx t₂) hvL₁).2 y₂ (Finset.mem_sdiff.mpr ⟨hy₂_mem, hy₂_res⟩)
        exact Set.mem_iUnion₂.mpr ⟨ψ, hψ, mem_supportBall_iff.mpr (hψ_ball φ hy₂_dist)⟩
    · obtain ⟨ψ, hψ, hψ_ball⟩ :=
        (hRes_cov (idx t₁) huL₁).2 y₁ (Finset.mem_sdiff.mpr ⟨hy₁_mem, hy₁_res⟩)
      exact Set.mem_iUnion₂.mpr ⟨ψ, hψ, mem_supportBall_iff.mpr (hψ_ball φ hy₁_dist)⟩
  have hBad₂_le :
      (#((Q_pre ×ˢ Q_pre).filter fun q ↦ Irr q.1 ∩ Irr q.2 ≠ I) : ℝ) ≤
        ε'' * (#Q_pre : ℝ) ^ 2 := by
    have hsum :
        #((Q_pre ×ˢ Q_pre).filter fun q ↦ Irr q.1 ∩ Irr q.2 = I) +
          #((Q_pre ×ˢ Q_pre).filter fun q ↦ Irr q.1 ∩ Irr q.2 ≠ I) = (#Q_pre) ^ 2 := by
      have h1 := card_filter_add_card_filter_not
        (Q_pre ×ˢ Q_pre) (fun q ↦ Irr q.1 ∩ Irr q.2 = I)
      rwa [Finset.card_product, ← sq] at h1
    have hsum_r :
        (#((Q_pre ×ˢ Q_pre).filter fun q ↦ Irr q.1 ∩ Irr q.2 = I) : ℝ) +
          (#((Q_pre ×ˢ Q_pre).filter fun q ↦ Irr q.1 ∩ Irr q.2 ≠ I) : ℝ) = (#Q_pre : ℝ) ^ 2 := by
      exact_mod_cast hsum
    linarith [hGoodPairs₂]
  have hε''_bound : (m : ℝ) ^ 2 * (ε'' * c_diam⁻¹ ^ 2) ≤ ε := by
    have hle : ε'' ≤ ε / ((m : ℝ) ^ 2 * c_diam⁻¹ ^ 2 + 1) := min_le_right _ _
    have hden_pos : 0 < (m : ℝ) ^ 2 * c_diam⁻¹ ^ 2 + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (m : ℝ) ^ 2 * c_diam⁻¹ ^ 2)
    have hfrac : (ε / ((m : ℝ) ^ 2 * c_diam⁻¹ ^ 2 + 1)) * ((m : ℝ) ^ 2 * c_diam⁻¹ ^ 2) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      nlinarith [hε.le]
    linarith [show (m : ℝ) ^ 2 * (ε'' * c_diam⁻¹ ^ 2) = ε'' * ((m : ℝ) ^ 2 * c_diam⁻¹ ^ 2) by ring]
  have hgood₂_raw := card_goodTuples_ge_of_badPairs_le hm hQ_pre
    (fun i j ↦ Irr i ∩ Irr j ≠ I) hc_diam_pos hε''_pos.le hQ_diam_card hBad₂_le hε''_bound
  have hgood₂ : (1 - ε) * (#Q : ℝ) ^ m ≤
      (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
        ∀ f : Fin n ⊕ ↥Φ,
          (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ f ∈ Irr (idx t₁) ∧ f ∈ Irr (idx t₂)) → f ∈ I) : ℝ) := by
    refine hgood₂_raw.trans (cast_card_filter_mono _ fun idx _ hno_bad f hf ↦ ?_)
    obtain ⟨t₁, t₂, hne, hf₁, hf₂⟩ := hf
    have heq : Irr (idx t₁) ∩ Irr (idx t₂) = I := by
      by_contra hneq
      exact hno_bad ⟨t₁, t₂, hne, hneq⟩
    rw [← heq]; exact Finset.mem_inter.mpr ⟨hf₁, hf₂⟩
  refine ⟨Q, Φ, I, hQ_ne, hQ_size, hΦ_card, hI_card,
    hgood₁.trans (cast_card_filter_mono _ fun _ _ h ↦ h),
    hgood₂.trans (cast_card_filter_mono _ fun _ _ h ↦ h), ?_⟩
  convert hQ_diam using 2

/-- **Reciprocal-integer formulation of `exists_set_Q_for_overlap`**: equivalent form with an
integer `A_inv ≥ 1` satisfying `(s : ℝ) / (A_inv : ℝ) ≤ (#Q : ℝ)`. -/
theorem exists_set_Q_for_overlap_nat_div (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {η ε : ℝ}, 0 < η → 0 < ε →
        ∃ A_inv : ℕ, 1 ≤ A_inv ∧ ∃ C : ℕ, 1 ≤ C ∧
          ∀ (n s : ℕ), 1 ≤ s → ∀ (A : Fin s → Finset (Fin n → Bool))
            (hA : ∀ i, (A i).Nonempty),
            (∀ i, δ ≤ subsetDensity (A i)) →
            ∃ (Q : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
              (I : Finset (Fin n ⊕ ↥Φ)),
              Q.Nonempty ∧
              (s : ℝ) / (A_inv : ℝ) ≤ (#Q : ℝ) ∧
              #Φ ≤ B ∧
              #I ≤ C ∧
              (1 - ε) * (#Q : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
                    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        α ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁))
                          (fun x ↦ φ (cubeVec p x)) ∧
                        α ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂))
                          (fun x ↦ φ (cubeVec p x))) →
                      φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)) : ℝ)) ∧
              (1 - ε) * (#Q : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
                    ∀ f : Fin n ⊕ ↥Φ,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        f ∈ irreducibleSupport (A (idx t₁)) (hA (idx t₁))
                          (coordPlusFormsFamily p Φ) (3 * r + B) η ∧
                        f ∈ irreducibleSupport (A (idx t₂)) (hA (idx t₂))
                          (coordPlusFormsFamily p Φ) (3 * r + B) η) →
                      f ∈ I) : ℝ)) ∧
              (by
                classical
                exact subsetFamilyDiam Q A (fun i _ ↦ hA i)
                  (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) := by
  obtain ⟨B, hB, r, hr, hprop⟩ := exists_set_Q_for_overlap p hδ hα
  refine ⟨B, hB, r, hr, fun {m} hm {η ε} hη hε ↦ ?_⟩
  obtain ⟨A_real, hA_real_pos, C, hC, hgen⟩ := hprop hm hη hε
  let A_inv : ℕ := Nat.ceil A_real⁻¹ + 1
  have hA_inv1 : 1 ≤ A_inv := Nat.le_add_left 1 _
  have hA_inv_pos : (0 : ℝ) < (A_inv : ℝ) := Nat.cast_pos.mpr hA_inv1
  have hinv_le : (A_inv : ℝ)⁻¹ ≤ A_real := by
    have hge : A_real⁻¹ ≤ (A_inv : ℝ) :=
      (Nat.le_ceil A_real⁻¹).trans (by exact_mod_cast Nat.le_succ _)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hA_real_pos) hge
  refine ⟨A_inv, hA_inv1, C, hC, fun n s hs A hA hδA ↦ ?_⟩
  obtain ⟨Q, Φ, I, hQ_ne, hQ_size, hΦ, hI, hg₁, hg₂, hdiam⟩ := hgen n s hs A hA hδA
  refine ⟨Q, Φ, I, hQ_ne, ?_, hΦ, hI, hg₁, hg₂, hdiam⟩
  calc
    (s : ℝ) / (A_inv : ℝ) = (A_inv : ℝ)⁻¹ * (s : ℝ) := by ring
    _ ≤ A_real * (s : ℝ) := mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg s)
    _ ≤ (#Q : ℝ) := hQ_size

/-- **Linear-span center formulation of `exists_set_Q_for_overlap`**: deduces the linear-combination
wording `∃ ψ ∈ Submodule.span (ZMod p) (Φ : Set _), φ ∈ supportBall ψ (3 * r)` in property (i)
directly from `exists_set_Q_for_overlap`. -/
theorem exists_set_Q_for_overlap_span (p : ℕ) [Fact p.Prime]
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ {η ε : ℝ}, 0 < η → 0 < ε →
        ∃ A_real : ℝ, 0 < A_real ∧ ∃ C : ℕ, 1 ≤ C ∧
          ∀ (n s : ℕ), 1 ≤ s → ∀ (A : Fin s → Finset (Fin n → Bool))
            (hA : ∀ i, (A i).Nonempty),
            (∀ i, δ ≤ subsetDensity (A i)) →
            ∃ (Q : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p))
              (I : Finset (Fin n ⊕ ↥Φ)),
              Q.Nonempty ∧
              A_real * (s : ℝ) ≤ (#Q : ℝ) ∧
              #Φ ≤ B ∧
              #I ≤ C ∧
              (1 - ε) * (#Q : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
                    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        α ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁))
                          (fun x ↦ φ (cubeVec p x)) ∧
                        α ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂))
                          (fun x ↦ φ (cubeVec p x))) →
                      ∃ ψ ∈ Submodule.span (ZMod p)
                        (Φ : Set ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p)),
                        φ ∈ supportBall ψ (3 * r)) : ℝ)) ∧
              (1 - ε) * (#Q : ℝ) ^ m ≤
                (by
                  classical
                  exact (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
                    ∀ f : Fin n ⊕ ↥Φ,
                      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
                        f ∈ irreducibleSupport (A (idx t₁)) (hA (idx t₁))
                          (coordPlusFormsFamily p Φ) (3 * r + B) η ∧
                        f ∈ irreducibleSupport (A (idx t₂)) (hA (idx t₂))
                          (coordPlusFormsFamily p Φ) (3 * r + B) η) →
                      f ∈ I) : ℝ)) ∧
              (by
                classical
                exact subsetFamilyDiam Q A (fun i _ ↦ hA i)
                  (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) := by
  obtain ⟨B, hB, r, hr, hprop⟩ := exists_set_Q_for_overlap p hδ hα
  refine ⟨B, hB, r, hr, fun {m} hm {η ε} hη hε ↦ ?_⟩
  obtain ⟨A_real, hA_real_pos, C, hC, hgen⟩ := hprop hm hη hε
  refine ⟨A_real, hA_real_pos, C, hC, fun n s hs A hA hδA ↦ ?_⟩
  obtain ⟨Q, Φ, I, hQ_ne, hQ_size, hΦ, hI, hg₁, hg₂, hdiam⟩ := hgen n s hs A hA hδA
  refine ⟨Q, Φ, I, hQ_ne, hQ_size, hΦ, hI,
    hg₁.trans (cast_card_filter_mono _ fun _ _ hidx φ hφ ↦ ?_), hg₂, hdiam⟩
  obtain ⟨ψ, hψΦ, hball⟩ := Set.mem_iUnion₂.mp (hidx φ hφ)
  exact ⟨ψ, Submodule.subset_span (Finset.mem_coe.mpr hψΦ), hball⟩

/-- **Counterexample refuting an integer constant `A_nat ≥ 1` in `|Q| ≥ A_nat s`**: on `p = 2`,
`n = 1`, `m = 2`, `s = 2` with the two point-mass subsets `A 0 = {fun _ ↦ false}` and
`A 1 = {fun _ ↦ true}` of density `δ = 1 / 2`, and parameters `η = 1 / 4`, `α = 1 / 2`,
`ε = 1 / 8`, no positive integer `A_nat ≥ 1` can satisfy `A_nat * s ≤ #Q` together with properties
(ii) and (iii) of `exists_set_Q_for_overlap_span`. -/
theorem not_exists_pos_nat_mul_set_Q_for_overlap :
    ¬ (∃ B : ℕ, 1 ≤ B ∧ ∃ r : ℕ, 1 ≤ r ∧ ∃ A_nat : ℕ, 1 ≤ A_nat ∧ ∃ C : ℕ, 1 ≤ C ∧
        ∀ (n s : ℕ), 1 ≤ s → ∀ (A : Fin s → Finset (Fin n → Bool))
          (hA : ∀ i, (A i).Nonempty),
          (∀ i, (1 / 2 : ℝ) ≤ subsetDensity (A i)) →
          ∃ (Q : Finset (Fin s)) (Φ : Finset ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2))
            (I : Finset (Fin n ⊕ ↥Φ)),
            A_nat * s ≤ #Q ∧
            #Φ ≤ B ∧
            #I ≤ C ∧
            (1 - 1 / 8 : ℝ) * (#Q : ℝ) ^ 2 ≤
              (by
                classical
                exact (#((Fintype.piFinset fun _ : Fin 2 ↦ Q).filter fun idx ↦
                  ∀ φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2,
                    (∃ t₁ t₂ : Fin 2, t₁ ≠ t₂ ∧
                      (1 / 2 : ℝ) ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁))
                        (fun x ↦ φ (cubeVec 2 x)) ∧
                      (1 / 2 : ℝ) ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂))
                        (fun x ↦ φ (cubeVec 2 x))) →
                    ∃ ψ ∈ Submodule.span (ZMod 2)
                      (Φ : Set ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
                      φ ∈ supportBall ψ (3 * r)) : ℝ)) ∧
            (1 - 1 / 8 : ℝ) * (#Q : ℝ) ^ 2 ≤
              (by
                classical
                exact (#((Fintype.piFinset fun _ : Fin 2 ↦ Q).filter fun idx ↦
                  ∀ f : Fin n ⊕ ↥Φ,
                    (∃ t₁ t₂ : Fin 2, t₁ ≠ t₂ ∧
                      f ∈ irreducibleSupport (A (idx t₁)) (hA (idx t₁))
                        (coordPlusFormsFamily 2 Φ) (3 * r + B) (1 / 4) ∧
                      f ∈ irreducibleSupport (A (idx t₂)) (hA (idx t₂))
                        (coordPlusFormsFamily 2 Φ) (3 * r + B) (1 / 4)) →
                    f ∈ I) : ℝ)) ∧
            (by
              classical
              exact subsetFamilyDiam Q A (fun i _ ↦ hA i)
                (fun x (z : I) ↦ coordPlusFormsFamily 2 Φ z.1 x) ≤ 1 / 4)) := by
  rintro ⟨B, hB, r, _, A_nat, hA_nat, _, _, hclaim⟩
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  let x₁ : Fin 1 → Bool := fun _ ↦ true
  let A : Fin 2 → Finset (Fin 1 → Bool) := ![{x₀}, {x₁}]
  have hA : ∀ i, (A i).Nonempty := fun i ↦ by fin_cases i <;> exact Finset.singleton_nonempty _
  have hδA : ∀ i, (1 / 2 : ℝ) ≤ subsetDensity (A i) := fun i ↦ by
    fin_cases i <;> simp [A, subsetDensity_def, Finset.card_singleton]
  obtain ⟨Q, Φ, I, hQ_mul, _, _, _, hgood₂, hdiam⟩ := hclaim 1 2 (by omega) A hA hδA
  classical
  have hQ_le : #Q ≤ 2 := (Finset.card_le_univ Q).trans_eq (Fintype.card_fin 2)
  have hQ_eq2 : #Q = 2 := by omega
  have hQ_univ : Q = Finset.univ := Finset.eq_univ_of_card Q (by simpa using hQ_eq2)
  let P₂ : (Fin 2 → Fin 2) → Prop := fun idx ↦
    ∀ f : Fin 1 ⊕ ↥Φ,
      (∃ t₁ t₂ : Fin 2, t₁ ≠ t₂ ∧
        f ∈ irreducibleSupport (A (idx t₁)) (hA (idx t₁))
          (coordPlusFormsFamily 2 Φ) (3 * r + B) (1 / 4) ∧
        f ∈ irreducibleSupport (A (idx t₂)) (hA (idx t₂))
          (coordPlusFormsFamily 2 Φ) (3 * r + B) (1 / 4)) →
      f ∈ I
  let Good₂ : Finset (Fin 2 → Fin 2) := (Fintype.piFinset fun _ : Fin 2 ↦ Q).filter P₂
  have hGood₂_ge : (7 / 2 : ℝ) ≤ (#Good₂ : ℝ) := by
    have hcard_r : (#Q : ℝ) = 2 := by exact_mod_cast hQ_eq2
    have hg : (1 - 1 / 8 : ℝ) * (2 : ℝ) ^ 2 ≤ (#Good₂ : ℝ) := by
      refine (by rw [hcard_r] : (1 - 1 / 8 : ℝ) * (2 : ℝ) ^ 2 =
        (1 - 1 / 8 : ℝ) * (#Q : ℝ) ^ 2).le.trans (hgood₂.trans ?_)
      exact cast_card_filter_mono _ fun _ _ h ↦ h
    linarith
  have hpi_card : #(Fintype.piFinset fun _ : Fin 2 ↦ Q) = 4 := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hQ_eq2]; rfl
  have hGood₂_gt3 : 3 < #Good₂ := by
    have hgt : (3 : ℝ) < (#Good₂ : ℝ) := by linarith
    exact_mod_cast hgt
  have hGood₂_le4 : #Good₂ ≤ 4 := (Finset.card_filter_le _ _).trans_eq hpi_card
  have hGood₂_all : Good₂ = Fintype.piFinset fun _ : Fin 2 ↦ Q :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  let idx₀₁ : Fin 2 → Fin 2 := ![0, 1]
  have hidx₀₁_mem : idx₀₁ ∈ Good₂ := by
    rw [hGood₂_all, Fintype.mem_piFinset]
    intro t; simp [hQ_univ]
  have hJ_ge : ∀ i : Fin 2,
      (1 / 4 : ℝ) ≤ subsetNegentropy (A i) (hA i) (fun x : Fin 1 → Bool ↦ x 0) := by
    intro i
    have htv1 : subsetTVUniform (A i) (hA i) (fun x : Fin 1 → Bool ↦ x 0) = 1 := by
      rw [subsetTVUniform_eq_sum_abs, Fintype.sum_bool, Fintype.card_bool]
      simp only [subsetProb_eq_card_filter_div]
      fin_cases i
      · change |(#(({x₀} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = true) : ℝ) / #{x₀} -
            (2 : ℝ)⁻¹| +
          |(#(({x₀} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) : ℝ) / #{x₀} -
            (2 : ℝ)⁻¹| = 1
        have ht : (({x₀} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = true) = ∅ := by decide
        have hf : (({x₀} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) = {x₀} := by decide
        rw [ht, hf, Finset.card_empty, Finset.card_singleton]; norm_num
      · change |(#(({x₁} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = true) : ℝ) / #{x₁} -
            (2 : ℝ)⁻¹| +
          |(#(({x₁} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) : ℝ) / #{x₁} -
            (2 : ℝ)⁻¹| = 1
        have ht : (({x₁} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = true) = {x₁} := by decide
        have hf : (({x₁} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) = ∅ := by decide
        rw [ht, hf, Finset.card_singleton, Finset.card_empty]; norm_num
    have hpinsk := pmfTV_uniformFintype_sq_le_two_mul_pmfNegentropyReal
      ((subsetUniformPMF (A i) (hA i)).map (fun x : Fin 1 → Bool ↦ x 0))
    rw [← subsetNegentropy_def, ← subsetPushPMF_def, ← subsetTVUniform_def, htv1] at hpinsk
    linarith
  have hirr_mem : ∀ i : Fin 2,
      (Sum.inl 0 : Fin 1 ⊕ ↥Φ) ∈ irreducibleSupport (A i) (hA i)
        (coordPlusFormsFamily 2 Φ) (3 * r + B) (1 / 4) := by
    intro i
    rw [mem_irreducibleSupport_iff]
    refine ⟨{Sum.inl 0}, mem_irreducibleSubfamilies_iff.mpr ⟨by simp; omega, ?_⟩,
      Finset.mem_singleton_self _⟩
    rw [isIrreducibleSubfamily_singleton_iff, subsetFamilyNegentropy_singleton]
    exact (hJ_ge i).trans_eq
      (subsetNegentropy_comp_equiv (A i) (hA i) (fun x : Fin 1 → Bool ↦ x 0) Equiv.ulift.symm).symm
  have hz₀ : (Sum.inl 0 : Fin 1 ⊕ ↥Φ) ∈ I :=
    (Finset.mem_filter.mp hidx₀₁_mem).2 (Sum.inl 0)
      ⟨0, 1, by decide, hirr_mem 0, hirr_mem 1⟩
  let proj : (∀ z : I, coordPlusExtCod (Fin 1) (fun _ : ↥Φ ↦ ZMod 2) z.1) → Bool :=
    fun g ↦ (g ⟨Sum.inl 0, hz₀⟩).down
  have htv_le : subsetTV (A 0) (hA 0) (A 1) (hA 1) (fun x : Fin 1 → Bool ↦ x 0) ≤ 1 / 4 := by
    have hcomp : proj ∘ (fun x (z : I) ↦ coordPlusFormsFamily 2 Φ z.1 x) =
        fun x : Fin 1 → Bool ↦ x 0 := rfl
    rw [← hcomp]
    refine (subsetTV_comp_le (A 0) (hA 0) (A 1) (hA 1) _ proj).trans ?_
    have h0Q : (0 : Fin 2) ∈ Q := by simp [hQ_univ]
    have h1Q : (1 : Fin 2) ∈ Q := by simp [hQ_univ]
    have hd : subsetFamilyDiam Q A (fun i _ ↦ hA i)
        (fun x (z : I) ↦ coordPlusFormsFamily 2 Φ z.1 x) ≤ 1 / 4 := by
      convert hdiam using 2
    exact (subsetTV_le_subsetFamilyDiam h0Q h1Q).trans hd
  have hprob0 : subsetProb (A 0) (hA 0) (fun x : Fin 1 → Bool ↦ x 0 = false) = 1 := by
    rw [subsetProb_eq_card_filter_div]
    change (#(({x₀} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) : ℝ) / #{x₀} = 1
    have hf : (({x₀} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) = {x₀} := by decide
    rw [hf, Finset.card_singleton]; norm_num
  have hprob1 : subsetProb (A 1) (hA 1) (fun x : Fin 1 → Bool ↦ x 0 = false) = 0 := by
    rw [subsetProb_eq_card_filter_div]
    change (#(({x₁} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) : ℝ) / #{x₁} = 0
    have hf : (({x₁} : Finset (Fin 1 → Bool)).filter fun x ↦ x 0 = false) = ∅ := by decide
    rw [hf, Finset.card_empty]; norm_num
  have htv_ge : 1 ≤ subsetTV (A 0) (hA 0) (A 1) (hA 1) (fun x : Fin 1 → Bool ↦ x 0) := by
    have habs := abs_subsetProb_sub_le_subsetTV (A 0) (hA 0) (A 1) (hA 1)
      (fun x : Fin 1 → Bool ↦ x 0) false
    rw [hprob0, hprob1] at habs; norm_num at habs; exact habs
  linarith

end SetQForOverlap

/-! ### 3. Main Theorem: Overlap Bounded Below -/

section OverlapBoundedBelowTheorem

private lemma inv_two_pow_le_inv_two_mul_prime {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    ((2 : ℝ)⁻¹) ^ ((m + 1) * (p - 1)) ≤ (2 * (p : ℝ))⁻¹ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hexp : p + 1 ≤ (m + 1) * (p - 1) := by
    have h1 : p + 1 ≤ 3 * (p - 1) := by omega
    exact h1.trans (Nat.mul_le_mul_right (p - 1) (by omega))
  have hnat : 2 * p ≤ 2 ^ ((m + 1) * (p - 1)) := by
    have hlt : 2 * p ≤ 2 * 2 ^ p := Nat.mul_le_mul_left 2 p.lt_two_pow_self.le
    rw [mul_comm 2 (2 ^ p), ← pow_succ] at hlt
    exact hlt.trans (Nat.pow_le_pow_right (by omega) hexp)
  have hreal : 2 * (p : ℝ) ≤ (2 : ℝ) ^ ((m + 1) * (p - 1)) := by exact_mod_cast hnat
  have hp_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  rw [inv_pow]
  exact inv_anti₀ hp_pos hreal

/-- **Overlap bounded below away from zero for mod-$p$ linear forms on dense cube subsets**: for
every prime `p`, integer `m ≥ 2`, and parameters `δ > 0`, `ν > 0`, `ε > 0`, there exists `c_ω > 0`
depending only on `p`, `m`, `δ`, `ν`, and `ε` such that for all `n, s : ℕ` (`1 ≤ s`) and nonempty
subsets `A : Fin s → Finset (Fin n → Bool)` each of density at least `δ`, there exists
`Q : Finset (Fin s)` of size at least `c_ω * s` such that at least `(1 - ε) * (#Q) ^ m` tuples
`idx ∈ Q ^ m` satisfy
`(2⁻¹) ^ ((m + 1) * (p - 1)) - ν ≤ subsetOverlap (A ∘ idx) _ (φ ∘ cubeVec p)` simultaneously for
every mod-`p` linear form `φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p`. -/
theorem overlap_bounded_below (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m)
    {δ ν ε : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (hε : 0 < ε) :
    ∃ c_ω > 0, ∀ (n s : ℕ), 1 ≤ s → ∀ (A : Fin s → Finset (Fin n → Bool))
      (hA : ∀ i, (A i).Nonempty),
      (∀ i, δ ≤ subsetDensity (A i)) →
      ∃ Q : Finset (Fin s),
        c_ω * (s : ℝ) ≤ (#Q : ℝ) ∧
        (1 - ε) * (#Q : ℝ) ^ m ≤
          (by
            classical
            exact (#((Fintype.piFinset fun _ : Fin m ↦ Q).filter fun idx ↦
              ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
                ((2 : ℝ)⁻¹) ^ ((m + 1) * (p - 1)) - ν ≤
                  subsetOverlap (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
                    (fun x ↦ φ (cubeVec p x))) : ℝ)) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let α : ℝ := (2 * (p : ℝ))⁻¹
  have hα_pos : 0 < α := by positivity
  have hα_gap : ((2 : ℝ)⁻¹) ^ ((m + 1) * (p - 1)) - ν ≤ (p : ℝ)⁻¹ - α := by
    have hsub : (p : ℝ)⁻¹ - α = (2 * (p : ℝ))⁻¹ := by
      dsimp only [α]; field_simp [hp_pos.ne']; ring
    linarith [inv_two_pow_le_inv_two_mul_prime hp hm]
  obtain ⟨B, hB, r, hr, hSetQ⟩ := exists_set_Q_for_overlap p hδ hα_pos
  let k : ℕ := 3 * r + B
  obtain ⟨η₀, hη₀_pos, hCore⟩ :=
    exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset.{0} p
      (k := k) (m := m) (by omega) hm hν
  let η : ℝ := η₀ / 2
  have hη_pos : 0 < η := half_pos hη₀_pos
  have hη_mem : η ∈ Set.Ioo 0 η₀ := ⟨hη_pos, half_lt_self hη₀_pos⟩
  obtain ⟨c_ω, hc_ω_pos, _, _, hgenQ⟩ := hSetQ hm hη_pos (half_pos hε)
  refine ⟨c_ω, hc_ω_pos, fun n s hs A hA hδA ↦ ?_⟩
  obtain ⟨Q, Φ, I, _, hQ_size, hΦ_card, _, hg₁, hg₂, hdiam⟩ := hgenQ n s hs A hA hδA
  classical
  let Qm : Finset (Fin m → Fin s) := Fintype.piFinset fun _ : Fin m ↦ Q
  let Good₁ : Finset (Fin m → Fin s) := Qm.filter fun idx ↦
    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
        α ≤ subsetTVUniform (A (idx t₁)) (hA (idx t₁)) (fun x ↦ φ (cubeVec p x)) ∧
        α ≤ subsetTVUniform (A (idx t₂)) (hA (idx t₂)) (fun x ↦ φ (cubeVec p x))) →
      φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)
  let Good₂ : Finset (Fin m → Fin s) := Qm.filter fun idx ↦
    ∀ f : Fin n ⊕ ↥Φ,
      (∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧
        f ∈ irreducibleSupport (A (idx t₁)) (hA (idx t₁)) (coordPlusFormsFamily p Φ) k η ∧
        f ∈ irreducibleSupport (A (idx t₂)) (hA (idx t₂)) (coordPlusFormsFamily p Φ) k η) →
      f ∈ I
  have hGood₁_ge : (1 - ε / 2) * (#Q : ℝ) ^ m ≤ (#Good₁ : ℝ) :=
    hg₁.trans (cast_card_filter_mono _ fun _ _ h ↦ h)
  have hGood₂_ge : (1 - ε / 2) * (#Q : ℝ) ^ m ≤ (#Good₂ : ℝ) :=
    hg₂.trans (cast_card_filter_mono _ fun _ _ h ↦ h)
  have hInter_ge : (1 - ε) * (#Q : ℝ) ^ m ≤ (#(Good₁ ∩ Good₂) : ℝ) := by
    have hunion_sub : Good₁ ∪ Good₂ ⊆ Qm :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hunion_le : #(Good₁ ∪ Good₂) ≤ (#Q) ^ m :=
      (Finset.card_le_card hunion_sub).trans_eq
        (by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hunion_r : (#(Good₁ ∪ Good₂) : ℝ) ≤ (#Q : ℝ) ^ m := by exact_mod_cast hunion_le
    have hie : (#(Good₁ ∪ Good₂) : ℝ) + (#(Good₁ ∩ Good₂) : ℝ) =
        (#Good₁ : ℝ) + (#Good₂ : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter Good₁ Good₂
    linarith
  let Target : Finset (Fin m → Fin s) := Qm.filter fun idx ↦
    ∀ φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      ((2 : ℝ)⁻¹) ^ ((m + 1) * (p - 1)) - ν ≤
        subsetOverlap (fun t ↦ A (idx t)) (fun t ↦ hA (idx t)) (fun x ↦ φ (cubeVec p x))
  have hInter_sub : Good₁ ∩ Good₂ ⊆ Target := by
    intro idx hidx
    rw [Finset.mem_inter] at hidx
    have hqm : idx ∈ Qm := (Finset.mem_filter.mp hidx.1).1
    have hidxQ : ∀ t : Fin m, idx t ∈ Q := Fintype.mem_piFinset.mp hqm
    have hp₁ := (Finset.mem_filter.mp hidx.1).2
    have hp₂ := (Finset.mem_filter.mp hidx.2).2
    refine Finset.mem_filter.mpr ⟨hqm, fun φ ↦ ?_⟩
    by_cases hball : φ ∈ ⋃ ψ ∈ Φ, supportBall ψ (3 * r)
    · let I_part : Fin m → Finset (Fin n ⊕ ↥Φ) := fun t ↦
        irreducibleSupport (A (idx t)) (hA (idx t)) (coordPlusFormsFamily p Φ) k η \ I
      have hd₀ : ∀ t : Fin m, Disjoint I (I_part t) := fun _ ↦ disjoint_sdiff_self_right
      have hdI : Pairwise fun t₁ t₂ ↦ Disjoint (I_part t₁) (I_part t₂) := by
        intro t₁ t₂ hne
        refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
        rw [Finset.mem_sdiff] at hf₁ hf₂
        exact hf₁.2 (hp₂ f ⟨t₁, t₂, hne, hf₁.1, hf₂.1⟩)
      have hirr_sub : ∀ t : Fin m,
          irreducibleSupport (A (idx t)) (hA (idx t)) (coordPlusFormsFamily p Φ) k η ⊆
            I ∪ I_part t := fun t f hf ↦ by
        by_cases hfI : f ∈ I
        · exact Finset.mem_union_left _ hfI
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hfI⟩)
      have hdiam_idx :
          subsetDiam (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
            (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η := by
        have hd : subsetFamilyDiam Q A (fun i _ ↦ hA i)
            (fun x (z : I) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η := by
          convert hdiam using 2
        exact (subsetDiam_le_iff hη_pos.le).mpr fun t₁ t₂ ↦
          (subsetTV_le_subsetFamilyDiam (hidxQ t₁) (hidxQ t₂)).trans hd
      exact hCore hη_mem hB (by omega : B + 3 * r ≤ k) Φ hΦ_card
        (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
        I I_part hd₀ hdI (fun t ↦ by convert hirr_sub t) (by convert hdiam_idx) φ hball
    · have hex_one : ∃ t₀ : Fin m, ∀ t ≠ t₀,
          pmfTV (subsetPushPMF (A (idx t)) (hA (idx t)) (fun x ↦ φ (cubeVec p x)))
            (PMF.uniformFintype (ZMod p)) ≤ α := by
        by_cases hex : ∃ t₀ : Fin m,
            α ≤ subsetTVUniform (A (idx t₀)) (hA (idx t₀)) (fun x ↦ φ (cubeVec p x))
        · obtain ⟨t₀, ht₀⟩ := hex
          refine ⟨t₀, fun t hne ↦ ?_⟩
          rw [← subsetTVUniform_def]
          by_contra! hgt
          exact hball (hp₁ φ ⟨t₀, t, hne.symm, ht₀, hgt.le⟩)
        · push Not at hex
          refine ⟨⟨0, by omega⟩, fun t _ ↦ ?_⟩
          rw [← subsetTVUniform_def]
          exact (hex t).le
      have hov := inv_card_sub_le_pmfOverlap_of_pmfTV_uniform_le_except_one hm hα_pos.le hex_one
      rw [ZMod.card, ← subsetOverlap_def] at hov
      exact hα_gap.trans hov
  have hTarget_ge : (1 - ε) * (#Q : ℝ) ^ m ≤ (#Target : ℝ) :=
    hInter_ge.trans (Nat.cast_le.mpr (Finset.card_le_card hInter_sub))
  exact ⟨Q, hQ_size, hTarget_ge.trans (cast_card_filter_mono _ fun _ _ h ↦ h)⟩

end OverlapBoundedBelowTheorem

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain non-vacuity witness instantiating `overlap_bounded_below` on
`Fin 3 → Bool` over `ZMod 3` (`p = 3`, `m = 2`, `n = 3`, `s = 2`, `δ = 1 / 2`, `ν = 1 / 128`,
`ε = 1 / 2`) with two distinct half-cubes `A 0 ≠ A 1` of density `1 / 2`. -/
theorem overlap_bounded_below_fin_three_zmod_three_witness :
    let A : Fin 2 → Finset (Fin 3 → Bool) :=
      ![Finset.univ.filter (fun x ↦ x 0 = false), Finset.univ.filter (fun x ↦ x 1 = false)]
    have hA : ∀ i, (A i).Nonempty := fun i ↦ by
      fin_cases i <;> exact ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    A 0 ≠ A 1 ∧ (∀ i, subsetDensity (A i) = 1 / 2) ∧
      ∃ c_ω > 0, ∃ Q : Finset (Fin 2),
        Q.Nonempty ∧ c_ω * 2 ≤ (#Q : ℝ) ∧
        (∃ idx ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Q),
          ∀ φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3,
            (1 / 128 : ℝ) ≤ subsetOverlap (fun t ↦ A (idx t)) (fun t ↦ hA (idx t))
              (fun x ↦ φ (cubeVec 3 x))) := by
  dsimp only
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let half (j : Fin 3) : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x j = false
  let A : Fin 2 → Finset (Fin 3 → Bool) := ![half 0, half 1]
  have hA : ∀ i, (A i).Nonempty := fun i ↦ by
    fin_cases i <;> exact ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hA_ne : A 0 ≠ A 1 := fun h ↦ by
    have h01 : half 0 = half 1 := h
    have hx : (fun j : Fin 3 ↦ decide (j = 0)) ∈ half 1 := by simp [half]
    rw [← h01] at hx; simp [half] at hx
  have hc0 : #(half 0) = 4 := by decide
  have hc1 : #(half 1) = 4 := by decide
  have hdens : ∀ i, subsetDensity (A i) = 1 / 2 := fun i ↦ by
    fin_cases i
    · change subsetDensity (half 0) = 1 / 2
      rw [subsetDensity_def, hc0, Fintype.card_fin]; norm_num
    · change subsetDensity (half 1) = 1 / 2
      rw [subsetDensity_def, hc1, Fintype.card_fin]; norm_num
  obtain ⟨c_ω, hc_ω_pos, hmain⟩ :=
    overlap_bounded_below 3 (m := 2) (δ := 1 / 2) (ν := 1 / 128) (ε := 1 / 2)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Q, hQ_size, hgood⟩ := hmain 3 2 (by omega) A hA (fun i ↦ (hdens i).ge)
  classical
  have hQ_pos : (0 : ℝ) < (#Q : ℝ) := (by linarith : 0 < c_ω * (2 : ℝ)).trans_le hQ_size
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by exact_mod_cast hQ_pos)
  let Good : Finset (Fin 2 → Fin 2) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Q).filter fun idx ↦
      ∀ φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3,
        ((2 : ℝ)⁻¹) ^ ((2 + 1) * (3 - 1)) - 1 / 128 ≤
          subsetOverlap (fun t ↦ A (idx t)) (fun t ↦ hA (idx t)) (fun x ↦ φ (cubeVec 3 x))
  have hGood_ge : (1 - 1 / 2 : ℝ) * (#Q : ℝ) ^ 2 ≤ (#Good : ℝ) :=
    hgood.trans (cast_card_filter_mono _ fun _ _ h ↦ h)
  have hGood_pos : (0 : ℝ) < (#Good : ℝ) :=
    (by positivity : 0 < (1 - 1 / 2 : ℝ) * (#Q : ℝ) ^ 2).trans_le hGood_ge
  obtain ⟨idx, hidx⟩ := Finset.card_pos.mp (by exact_mod_cast hGood_pos : 0 < #Good)
  refine ⟨hA_ne, hdens, c_ω, hc_ω_pos, Q, hQ_ne, by simpa using hQ_size,
    idx, (Finset.mem_filter.mp hidx).1, fun φ ↦ ?_⟩
  have hφ := (Finset.mem_filter.mp hidx).2 φ
  linarith [show ((2 : ℝ)⁻¹) ^ ((2 + 1) * (3 - 1)) - 1 / 128 = 1 / 128 by norm_num]

end Witness

end Papers.arxiv_2309_14229
