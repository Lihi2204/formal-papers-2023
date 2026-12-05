module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Sum-free sets in
   $Z_5^n$", arXiv:2301.06750 (v2), https://arxiv.org/abs/2301.06750v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06750.CosetStructure

import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.NormNum

/-!
# Three-Set Density Inequality and Rich-Coset Uniqueness in `Z_5^n`

This module formalizes the remaining additive-combinatorial ingredients of Section 2 of
Vsevolod F. Lev, *Sum-free sets in $\Z_5^n$* (`arXiv:2301.06750v2`):

1. **`Lemma \ref{l:new}` (`card_add_card_add_two_mul_card_le`,
   `card_add_card_add_two_mul_card_le_of_isCoatom`)**: If $A, B, C \subseteq \Z_5^n$ ($n \ge 1$)
   satisfy $(A + B) \cap C = \varnothing$, $\min\{|A|, |B|\} > 2 \cdot 5^{n-1}$, and
   $C \ne \varnothing$, then $|A| + |B| + 2|C| \le 6 \cdot 5^{n-1}$.
2. **`Proposition \ref{p:3}` (`card_rich_cosets_le_one`)**: If $A \subseteq \Z_5^n$ ($n \ge 1$) is
   sum-free with $|A| > \frac{3}{2} \cdot 5^{n-1}$ and $H < \Z_5^n$ is a maximal proper subgroup
   such that every $H$-coset contains fewer than $\frac{1}{2}|H|$ elements of $A$, then at most
   one $H$-coset contains more than $\frac{2}{5}|H|$ elements of $A$.

## Main declarations

- `card_add_card_add_two_mul_card_le`: Lemma 2 on `Fin n → ZMod 5`.
- `card_add_card_add_two_mul_card_le_of_isCoatom`: Lemma 2 transported to a maximal proper
  subgroup `H < Fin n → ZMod 5` (`n ≥ 2`).
- `card_rich_cosets_le_one`, `card_rich_quotient_cosets_le_one`: Proposition 3.
- `exists_nonvacuous_lemma_two`, `exists_nonvacuous_prop_three`: joint non-vacuity witnesses for
  Lemma 2 and Proposition 3.

## Source correspondence

Compiled `main.tex` (`arXiv:2301.06750v2`):
- Lemma 2 (, lines 301–325): `card_add_card_add_two_mul_card_le`.
- Proposition 3 (, lines 327–364): `card_rich_cosets_le_one`,
  `card_rich_quotient_cosets_le_one`.
-/

public section

namespace Papers.arxiv_2301_06750

open Finset
open scoped BigOperators Pointwise

/-! ### 1. Three-set density inequality (`Lemma \ref{l:new}`) -/

section ThreeSetDensity

private lemma card_addStabilizer_dvd_card_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) (X : Finset G) :
    #S.addStabilizer ∣ #(X + S.addStabilizer) := by
  classical
  let H : AddSubgroup G := AddAction.stabilizer G S
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let F : Finset G := S.addStabilizer
  have hF_iff : ∀ g : G, g ∈ F ↔ g ∈ H := fun g ↦
    Finset.mem_addStabilizer_iff_mem_stabilizer hS
  have hfiber : ∀ q ∈ X.image π,
      #((X + F).filter fun y ↦ π y = q) = #F := by
    intro q hq
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hq
    have hset : ((X + F).filter fun y ↦ π y = π x₀) = F.image (fun f ↦ x₀ + f) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, f, hf, rfl⟩, hpi⟩
        have hpi_f : π f = 0 := (QuotientAddGroup.eq_zero_iff f).mpr ((hF_iff f).mp hf)
        have hpi_x : π x = π x₀ := by simpa [map_add, hpi_f] using hpi
        have hdiff : x - x₀ ∈ H := by
          have hneg : -x + x₀ ∈ H := QuotientAddGroup.eq.mp hpi_x
          have hsub : x - x₀ = -(-x + x₀) := by abel
          rw [hsub]
          exact H.neg_mem hneg
        have hxf : (x - x₀) + f ∈ F :=
          (hF_iff _).mpr (H.add_mem hdiff ((hF_iff f).mp hf))
        exact ⟨(x - x₀) + f, hxf, by abel⟩
      · rintro ⟨f, hf, rfl⟩
        refine ⟨⟨x₀, hx₀, f, hf, rfl⟩, ?_⟩
        have hpi_f : π f = 0 := (QuotientAddGroup.eq_zero_iff f).mpr ((hF_iff f).mp hf)
        simp [map_add, hpi_f]
    rw [hset, Finset.card_image_of_injective _ (add_right_injective x₀)]
  have hmaps : ∀ y ∈ X + F, π y ∈ X.image π := by
    intro y hy
    obtain ⟨x, hx, f, hf, rfl⟩ := Finset.mem_add.mp hy
    have hpi_f : π f = 0 := (QuotientAddGroup.eq_zero_iff f).mpr ((hF_iff f).mp hf)
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    simp [map_add, hpi_f]
  refine ⟨#(X.image π), ?_⟩
  calc #(X + S.addStabilizer)
      = #(X + F) := rfl
    _ = ∑ q ∈ X.image π, #((X + F).filter fun y ↦ π y = q) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _ ∈ X.image π, #F := Finset.sum_congr rfl hfiber
    _ = #F * #(X.image π) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_le_card_add_addStabilizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S X : Finset G} (hS : S.Nonempty) :
    #X ≤ #(X + S.addStabilizer) := by
  have h0 : (0 : G) ∈ S.addStabilizer := Finset.zero_mem_addStabilizer hS
  have hsub : X.image (fun x ↦ x + 0) ⊆ X + S.addStabilizer := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.add_mem_add hx h0
  calc #X = #(X.image fun x ↦ x + 0) :=
        (Finset.card_image_of_injective _ (add_left_injective 0)).symm
    _ ≤ #(X + S.addStabilizer) := Finset.card_le_card hsub

/-- **Lemma 2** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A, B, C ⊆ Fin n → ZMod 5` satisfy `Disjoint (A + B) C`. If
`#A > 2 * 5 ^ (n - 1)`, `#B > 2 * 5 ^ (n - 1)`, and `C.Nonempty`, then
`#A + #B + 2 * #C ≤ 6 * 5 ^ (n - 1)`. -/
theorem card_add_card_add_two_mul_card_le {n : ℕ} (hn : 1 ≤ n)
    {A B C : Finset (Fin n → ZMod 5)} (hdisj : Disjoint (A + B) C)
    (hA : 2 * 5 ^ (n - 1) < #A) (hB : 2 * 5 ^ (n - 1) < #B) (hC : C.Nonempty) :
    #A + #B + 2 * #C ≤ 6 * 5 ^ (n - 1) := by
  classical
  let negC : Finset (Fin n → ZMod 5) := C.image Neg.neg
  have hnegC : negC.Nonempty := hC.image Neg.neg
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let T : Fin 3 → Finset (Fin n → ZMod 5) := ![A, B, negC]
  have hT_ne : ∀ i, (T i).Nonempty := by
    intro i
    fin_cases i
    · exact hA_ne
    · exact hB_ne
    · exact hnegC
  let S : Finset (Fin n → ZMod 5) := ∑ i : Fin 3, T i
  have hS_eq : S = A + B + negC := by
    simp [S, Fin.sum_univ_three, T, add_assoc]
  have hS_ne : S.Nonempty := by
    rw [hS_eq]
    exact (hA_ne.add hB_ne).add hnegC
  let H : Finset (Fin n → ZMod 5) := S.addStabilizer
  have hkneser := kneser_sum_finset (by omega : 1 ≤ 3) T hT_ne
  have hkneser3 : #(A + H) + #(B + H) + #(negC + H) ≤ #S + 2 * #H := by
    have hsum3 : ∑ i : Fin 3, #(T i + H) = #(A + H) + #(B + H) + #(negC + H) := by
      simp [Fin.sum_univ_three, T, add_assoc]
    change ∑ i : Fin 3, #(T i + H) ≤ #S + (3 - 1) * #H at hkneser
    rw [hsum3] at hkneser
    omega
  let F : AddSubgroup (Fin n → ZMod 5) := AddAction.stabilizer (Fin n → ZMod 5) S
  have hH_iff : ∀ g : Fin n → ZMod 5, g ∈ H ↔ g ∈ F := fun g ↦
    Finset.mem_addStabilizer_iff_mem_stabilizer hS_ne
  have hnegC_H_card : #(negC + H) = #(C + H) := by
    have hset : negC + H = (C + H).image Neg.neg := by
      ext y
      simp only [negC, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, h, hhH, rfl⟩
        refine ⟨c + (-h), ⟨c, hc, -h, (hH_iff (-h)).mpr (F.neg_mem ((hH_iff h).mp hhH)), rfl⟩, ?_⟩
        abel
      · rintro ⟨_, ⟨c, hc, h, hhH, rfl⟩, rfl⟩
        refine ⟨-c, ⟨c, hc, rfl⟩, -h, (hH_iff (-h)).mpr (F.neg_mem ((hH_iff h).mp hhH)), ?_⟩
        abel
    rw [hset, Finset.card_image_of_injective _ neg_injective]
  rw [hnegC_H_card] at hkneser3
  have h0_not_S : (0 : Fin n → ZMod 5) ∉ S := by
    rw [hS_eq]
    intro h0
    obtain ⟨ab, hab, nc, hnc, habnc⟩ := Finset.mem_add.mp h0
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hnc
    have hc_eq : c = ab := by
      have h1 : ab + (-c) + c = 0 + c := congrArg (· + c) habnc
      simp only [neg_add_cancel_right, zero_add] at h1
      exact h1.symm
    exact Finset.disjoint_left.mp hdisj hab (hc_eq ▸ hc)
  have hdisj_SH : Disjoint S H := by
    rw [Finset.disjoint_left]
    intro x hxS hxH
    have hnegxH : -x ∈ H := (hH_iff (-x)).mpr (F.neg_mem ((hH_iff x).mp hxH))
    have h0_in : (0 : Fin n → ZMod 5) ∈ S + H := by
      have : x + (-x) ∈ S + H := Finset.add_mem_add hxS hnegxH
      simpa using this
    have hSH_self : S + H = S := Finset.add_addStabilizer_eq_self hS_ne
    rw [hSH_self] at h0_in
    exact h0_not_S h0_in
  have hS_add_H_le : #S + #H ≤ 5 ^ n := by
    have hunion : S ∪ H ⊆ Finset.univ := Finset.subset_univ _
    calc #S + #H = #(S ∪ H) := (Finset.card_union_of_disjoint hdisj_SH).symm
      _ ≤ #(Finset.univ : Finset (Fin n → ZMod 5)) := Finset.card_le_card hunion
      _ = 5 ^ n := by simp [ZMod.card]
  have hH_card_F : #H = Nat.card F := Finset.card_addStabilizer_eq_natCard hS_ne
  obtain ⟨m, hmn, hmF⟩ := natCard_addSubgroup_eq_five_pow F
  let k : ℕ := n - m
  have hkn : k ≤ n := Nat.sub_le n m
  have hm_eq : m = n - k := by omega
  have hH_pow : #H = 5 ^ (n - k) := by rw [hH_card_F, hmF, hm_eq]
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkn0 : n - k = n := by omega
    rw [hkn0] at hH_pow
    have hH_univ : H = Finset.univ := Finset.eq_univ_of_card H (by simp [hH_pow, ZMod.card])
    obtain ⟨s, hs⟩ := hS_ne
    exact Finset.disjoint_left.mp hdisj_SH hs (hH_univ ▸ Finset.mem_univ s)
  have h5_decomp : 5 ^ (n - 1) = 5 ^ (k - 1) * #H := by
    rw [hH_pow, ← pow_add]
    congr 1
    omega
  have h5n_decomp : 5 ^ n = 5 * 5 ^ (n - 1) := by
    have hsub1 : (n - 1) + 1 = n := by omega
    calc 5 ^ n = 5 ^ ((n - 1) + 1) := by rw [hsub1]
      _ = 5 * 5 ^ (n - 1) := pow_succ' 5 (n - 1)
  have hH_pos : 0 < #H := by rw [hH_pow]; positivity
  have hAH_gt : (2 * 5 ^ (k - 1) + 1) * #H ≤ #(A + H) := by
    obtain ⟨qA, hqA⟩ := card_addStabilizer_dvd_card_add S hS_ne A
    have hA_le : #A ≤ #(A + H) := card_le_card_add_addStabilizer hS_ne
    have hq_gt : 2 * 5 ^ (k - 1) < qA := by
      have hmul : 2 * 5 ^ (k - 1) * #H < qA * #H := by
        calc 2 * 5 ^ (k - 1) * #H = 2 * (5 ^ (k - 1) * #H) := by ring
          _ = 2 * 5 ^ (n - 1) := by rw [← h5_decomp]
          _ < #A := hA
          _ ≤ #(A + H) := hA_le
          _ = #H * qA := hqA
          _ = qA * #H := mul_comm _ _
      exact (Nat.mul_lt_mul_right hH_pos).mp hmul
    calc (2 * 5 ^ (k - 1) + 1) * #H ≤ qA * #H := Nat.mul_le_mul_right #H (by omega)
      _ = #H * qA := mul_comm _ _
      _ = #(A + H) := hqA.symm
  have hBH_gt : (2 * 5 ^ (k - 1) + 1) * #H ≤ #(B + H) := by
    obtain ⟨qB, hqB⟩ := card_addStabilizer_dvd_card_add S hS_ne B
    have hB_le : #B ≤ #(B + H) := card_le_card_add_addStabilizer hS_ne
    have hq_gt : 2 * 5 ^ (k - 1) < qB := by
      have hmul : 2 * 5 ^ (k - 1) * #H < qB * #H := by
        calc 2 * 5 ^ (k - 1) * #H = 2 * (5 ^ (k - 1) * #H) := by ring
          _ = 2 * 5 ^ (n - 1) := by rw [← h5_decomp]
          _ < #B := hB
          _ ≤ #(B + H) := hB_le
          _ = #H * qB := hqB
          _ = qB * #H := mul_comm _ _
      exact (Nat.mul_lt_mul_right hH_pos).mp hmul
    calc (2 * 5 ^ (k - 1) + 1) * #H ≤ qB * #H := Nat.mul_le_mul_right #H (by omega)
      _ = #H * qB := mul_comm _ _
      _ = #(B + H) := hqB.symm
  have h2_mul : 2 * (2 * 5 ^ (k - 1) + 1) * #H = 4 * 5 ^ (n - 1) + 2 * #H := by
    calc 2 * (2 * 5 ^ (k - 1) + 1) * #H
        = 4 * (5 ^ (k - 1) * #H) + 2 * #H := by ring
      _ = 4 * 5 ^ (n - 1) + 2 * #H := by rw [← h5_decomp]
  have hmul_assoc : 2 * ((2 * 5 ^ (k - 1) + 1) * #H) = 2 * (2 * 5 ^ (k - 1) + 1) * #H :=
    (mul_assoc _ _ _).symm
  have hCH_le : #(C + H) + #H ≤ 5 ^ (n - 1) := by omega
  have hC_le : #C ≤ #(C + H) := card_le_card_add_addStabilizer hS_ne
  have hA_le : #A ≤ #(A + H) := card_le_card_add_addStabilizer hS_ne
  have hB_le : #B ≤ #(B + H) := card_le_card_add_addStabilizer hS_ne
  omega

/-- Subgroup version of **Lemma 2**:
For `n ≥ 2` and a maximal proper subgroup `H < Fin n → ZMod 5` (so `H ≃+ (Fin (n - 1) → ZMod 5)`),
any subsets `A, B, C ⊆ H` with `Disjoint (A + B) C`, `#A > 2 * 5 ^ (n - 2)`, `#B > 2 * 5 ^ (n - 2)`,
and `C.Nonempty` satisfy `#A + #B + 2 * #C ≤ 6 * 5 ^ (n - 2)`. -/
theorem card_add_card_add_two_mul_card_le_of_isCoatom {n : ℕ} (hn : 2 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {A B C : Finset (Fin n → ZMod 5)}
    (hAH : (A : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hBH : (B : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hCH : (C : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hdisj : Disjoint (A + B) C)
    (hA : 2 * 5 ^ (n - 2) < #A) (hB : 2 * 5 ^ (n - 2) < #B) (hC : C.Nonempty) :
    #A + #B + 2 * #C ≤ 6 * 5 ^ (n - 2) := by
  classical
  obtain ⟨e⟩ := nonempty_addEquiv_fin_sub_one_of_isCoatom (by omega : 1 ≤ n) hH
  let φ : (Fin n → ZMod 5) → H := fun x ↦ if hx : x ∈ H then ⟨x, hx⟩ else 0
  have hφ_inj : ∀ {X : Finset (Fin n → ZMod 5)},
      (X : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)) →
      Set.InjOn (fun x ↦ e (φ x)) X := by
    intro X hXH x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have hx₁H : x₁ ∈ H := hXH hx₁
    have hx₂H : x₂ ∈ H := hXH hx₂
    have h1 : φ x₁ = ⟨x₁, hx₁H⟩ := by simp [φ, hx₁H]
    have h2 : φ x₂ = ⟨x₂, hx₂H⟩ := by simp [φ, hx₂H]
    rw [h1, h2] at heq
    exact congrArg Subtype.val (e.injective heq)
  let A' : Finset (Fin (n - 1) → ZMod 5) := A.image fun x ↦ e (φ x)
  let B' : Finset (Fin (n - 1) → ZMod 5) := B.image fun x ↦ e (φ x)
  let C' : Finset (Fin (n - 1) → ZMod 5) := C.image fun x ↦ e (φ x)
  have hA'_card : #A' = #A := Finset.card_image_of_injOn (hφ_inj hAH)
  have hB'_card : #B' = #B := Finset.card_image_of_injOn (hφ_inj hBH)
  have hC'_card : #C' = #C := Finset.card_image_of_injOn (hφ_inj hCH)
  have hdisj' : Disjoint (A' + B') C' := by
    rw [Finset.disjoint_left]
    intro z hzAB hzC
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hzAB
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c, hcC, hceq⟩ := Finset.mem_image.mp hzC
    have haH : a ∈ H := hAH haA
    have hbH : b ∈ H := hBH hbB
    have hcH : c ∈ H := hCH hcC
    have habH : a + b ∈ H := H.add_mem haH hbH
    have heq_sub : (⟨a + b, habH⟩ : H) = ⟨c, hcH⟩ := by
      apply e.injective
      have h1 : φ a = ⟨a, haH⟩ := by simp [φ, haH]
      have h2 : φ b = ⟨b, hbH⟩ := by simp [φ, hbH]
      have h3 : φ c = ⟨c, hcH⟩ := by simp [φ, hcH]
      rw [h1, h2, h3] at hceq
      calc e ⟨a + b, habH⟩ = e (⟨a, haH⟩ + ⟨b, hbH⟩) := rfl
        _ = e ⟨a, haH⟩ + e ⟨b, hbH⟩ := map_add e _ _
        _ = e ⟨c, hcH⟩ := hceq.symm
    have hab_eq_c : a + b = c := congrArg Subtype.val heq_sub
    exact Finset.disjoint_left.mp hdisj (Finset.add_mem_add haA hbB) (hab_eq_c ▸ hcC)
  have hmain := card_add_card_add_two_mul_card_le (by omega : 1 ≤ n - 1) hdisj'
    (hA'_card.symm ▸ hA) (hB'_card.symm ▸ hB) (hC.image _)
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hA'_card, hB'_card, hC'_card, hsub2] at hmain
  exact hmain

end ThreeSetDensity

/-! ### 2. Uniqueness of rich cosets (`Proposition \ref{p:3}`) -/

section RichCosets

private lemma card_add_card_add_two_mul_card_le_of_isCoatom_or_empty {n : ℕ} (hn : 2 ≤ n)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {A B C : Finset (Fin n → ZMod 5)}
    (hAH : (A : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hBH : (B : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hCH : (C : Set (Fin n → ZMod 5)) ⊆ (H : Set (Fin n → ZMod 5)))
    (hdisj : Disjoint (A + B) C)
    (hA_lt : 2 * #A < 5 ^ (n - 1)) (hB_lt : 2 * #B < 5 ^ (n - 1))
    (hA_gt : 2 * 5 ^ (n - 2) < #A) (hB_gt : 2 * 5 ^ (n - 2) < #B) :
    #A + #B + 2 * #C ≤ 6 * 5 ^ (n - 2) := by
  by_cases hC : C.Nonempty
  · exact card_add_card_add_two_mul_card_le_of_isCoatom hn hH hAH hBH hCH hdisj hA_gt hB_gt hC
  · rw [Finset.not_nonempty_iff_eq_empty] at hC
    subst hC
    have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ']
    simp only [Finset.card_empty, mul_zero, add_zero]
    omega

/-- **Proposition 3** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is sum-free with `2 * #A > 3 * 5 ^ (n - 1)`. If
`H < Fin n → ZMod 5` is a maximal proper subgroup such that every `H`-coset contains fewer than
`|H| / 2` elements of `A`, then at most one `H`-coset contains more than `(2 / 5) * |H|` elements
of `A`. -/
theorem card_rich_cosets_le_one {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    {e : Fin n → ZMod 5} (he : e ∉ H)
    (hno_half : ∀ i : ZMod 5, 2 * #(cosetFiber A H e i) < 5 ^ (n - 1)) :
    #(Finset.univ.filter fun i : ZMod 5 ↦ 2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e i)) ≤ 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hle5 : 2 * #A ≤ Fintype.card (Fin 1 → ZMod 5) :=
      Finset.two_mul_card_le_card_of_isSumFree hA
    have hV5 : Fintype.card (Fin 1 → ZMod 5) = 5 := by simp [ZMod.card]
    rw [hV5] at hle5
    have hA2 : #A = 2 := by simp at hcard; omega
    have htot := sum_card_cosetFiber (le_refl 1) A hH he
    have hzero : ∀ i : ZMod 5, #(cosetFiber A H e i) = 0 := by
      intro i
      have hi := hno_half i
      simp only [Nat.sub_self, pow_zero] at hi
      omega
    have hsum0 : ∑ i : ZMod 5, #(cosetFiber A H e i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hzero i
    rw [hA2, hsum0] at htot
    omega
  · have hn2 : 2 ≤ n := by omega
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hpow : 5 ^ (n - 1) = 5 * 5 ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ']
    by_contra hgt1
    push Not at hgt1
    let Rich : Finset (ZMod 5) :=
      Finset.univ.filter fun i : ZMod 5 ↦ 2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e i)
    change 1 < #Rich at hgt1
    have hrich_iff : ∀ (e' : Fin n → ZMod 5) (i : ZMod 5),
        2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e' i) ↔
          2 * 5 ^ (n - 2) < #(cosetFiber A H e' i) := by
      intro e' i
      rw [hpow]
      omega
    have hscale : ∀ (c : (ZMod 5)ˣ),
        c.1 • e ∉ H ∧
          (∀ i : ZMod 5, 2 * #(cosetFiber A H (c.1 • e) i) < 5 ^ (n - 1)) := by
      intro c
      refine ⟨?_, ?_⟩
      · intro hcH
        apply he
        have : e = c⁻¹.1 • (c.1 • e) := by
          rw [← mul_smul, c.inv_mul, one_smul]
        rw [this]
        exact (AddSubgroup.toZModSubmodule 5 H).smul_mem c⁻¹.1 hcH
      · intro i
        have hfib : cosetFiber A H (c.1 • e) i = cosetFiber A H e (c.1 * i) :=
          cosetFiber_smul_unit A H e c i
        rw [hfib]
        exact hno_half (c.1 * i)
    obtain ⟨i₁, hi₁R, i₂, hi₂R, hne₁₂⟩ := Finset.one_lt_card.mp hgt1
    have hr_i₁ : 2 * 5 ^ (n - 2) < #(cosetFiber A H e i₁) :=
      (hrich_iff e i₁).mp (Finset.mem_filter.mp hi₁R).2
    have hr_i₂ : 2 * 5 ^ (n - 2) < #(cosetFiber A H e i₂) :=
      (hrich_iff e i₂).mp (Finset.mem_filter.mp hi₂R).2
    have hnorm : ∃ c : (ZMod 5)ˣ,
        let e' := c.1 • e
        ((2 * 5 ^ (n - 2) < #(cosetFiber A H e' 0) ∧
            2 * 5 ^ (n - 2) < #(cosetFiber A H e' 1)) ∨
         (2 * 5 ^ (n - 2) < #(cosetFiber A H e' 1) ∧
            2 * 5 ^ (n - 2) < #(cosetFiber A H e' 2)) ∨
         (2 * 5 ^ (n - 2) < #(cosetFiber A H e' 1) ∧
            2 * 5 ^ (n - 2) < #(cosetFiber A H e' 4))) := by
      let u1 : (ZMod 5)ˣ := Units.mk0 (1 : ZMod 5) (by decide)
      let u2 : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
      let u3 : (ZMod 5)ˣ := Units.mk0 (3 : ZMod 5) (by decide)
      let u4 : (ZMod 5)ˣ := Units.mk0 (4 : ZMod 5) (by decide)
      have h_cases : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
        intro x
        rcases x with ⟨_ | _ | _ | _ | _ | k, hk⟩
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; right; right; rfl
        · change k + 5 < 5 at hk; omega
      have hfib_gt : ∀ (u : (ZMod 5)ˣ) (j i : ZMod 5), u.1 * j = i →
          2 * 5 ^ (n - 2) < #(cosetFiber A H e i) →
          2 * 5 ^ (n - 2) < #(cosetFiber A H (u.1 • e) j) := by
        intro u j i hmul hi
        rw [cosetFiber_smul_unit, hmul]
        exact hi
      rcases h_cases i₁ with rfl | rfl | rfl | rfl | rfl <;>
        rcases h_cases i₂ with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne₁₂
      · exact ⟨u1, Or.inl ⟨hfib_gt u1 0 0 (by decide) hr_i₁, hfib_gt u1 1 1 (by decide) hr_i₂⟩⟩
      · exact ⟨u2, Or.inl ⟨hfib_gt u2 0 0 (by decide) hr_i₁, hfib_gt u2 1 2 (by decide) hr_i₂⟩⟩
      · exact ⟨u3, Or.inl ⟨hfib_gt u3 0 0 (by decide) hr_i₁, hfib_gt u3 1 3 (by decide) hr_i₂⟩⟩
      · exact ⟨u4, Or.inl ⟨hfib_gt u4 0 0 (by decide) hr_i₁, hfib_gt u4 1 4 (by decide) hr_i₂⟩⟩
      · exact ⟨u1, Or.inl ⟨hfib_gt u1 0 0 (by decide) hr_i₂, hfib_gt u1 1 1 (by decide) hr_i₁⟩⟩
      · exact absurd rfl hne₁₂
      · exact ⟨u1, Or.inr (Or.inl ⟨hfib_gt u1 1 1 (by decide) hr_i₁,
          hfib_gt u1 2 2 (by decide) hr_i₂⟩)⟩
      · exact ⟨u3, Or.inr (Or.inl ⟨hfib_gt u3 1 3 (by decide) hr_i₂,
          hfib_gt u3 2 1 (by decide) hr_i₁⟩)⟩
      · exact ⟨u1, Or.inr (Or.inr ⟨hfib_gt u1 1 1 (by decide) hr_i₁,
          hfib_gt u1 4 4 (by decide) hr_i₂⟩)⟩
      · exact ⟨u2, Or.inl ⟨hfib_gt u2 0 0 (by decide) hr_i₂, hfib_gt u2 1 2 (by decide) hr_i₁⟩⟩
      · exact ⟨u1, Or.inr (Or.inl ⟨hfib_gt u1 1 1 (by decide) hr_i₂,
          hfib_gt u1 2 2 (by decide) hr_i₁⟩)⟩
      · exact absurd rfl hne₁₂
      · exact ⟨u2, Or.inr (Or.inr ⟨hfib_gt u2 1 2 (by decide) hr_i₁,
          hfib_gt u2 4 3 (by decide) hr_i₂⟩)⟩
      · exact ⟨u2, Or.inr (Or.inl ⟨hfib_gt u2 1 2 (by decide) hr_i₁,
          hfib_gt u2 2 4 (by decide) hr_i₂⟩)⟩
      · exact ⟨u3, Or.inl ⟨hfib_gt u3 0 0 (by decide) hr_i₂, hfib_gt u3 1 3 (by decide) hr_i₁⟩⟩
      · exact ⟨u3, Or.inr (Or.inl ⟨hfib_gt u3 1 3 (by decide) hr_i₁,
          hfib_gt u3 2 1 (by decide) hr_i₂⟩)⟩
      · exact ⟨u2, Or.inr (Or.inr ⟨hfib_gt u2 1 2 (by decide) hr_i₂,
          hfib_gt u2 4 3 (by decide) hr_i₁⟩)⟩
      · exact absurd rfl hne₁₂
      · exact ⟨u4, Or.inr (Or.inl ⟨hfib_gt u4 1 4 (by decide) hr_i₂,
          hfib_gt u4 2 3 (by decide) hr_i₁⟩)⟩
      · exact ⟨u4, Or.inl ⟨hfib_gt u4 0 0 (by decide) hr_i₂, hfib_gt u4 1 4 (by decide) hr_i₁⟩⟩
      · exact ⟨u1, Or.inr (Or.inr ⟨hfib_gt u1 1 1 (by decide) hr_i₂,
          hfib_gt u1 4 4 (by decide) hr_i₁⟩)⟩
      · exact ⟨u2, Or.inr (Or.inl ⟨hfib_gt u2 1 2 (by decide) hr_i₂,
          hfib_gt u2 2 4 (by decide) hr_i₁⟩)⟩
      · exact ⟨u4, Or.inr (Or.inl ⟨hfib_gt u4 1 4 (by decide) hr_i₁,
          hfib_gt u4 2 3 (by decide) hr_i₂⟩)⟩
      · exact absurd rfl hne₁₂
    obtain ⟨c, hcases⟩ := hnorm
    set e' : Fin n → ZMod 5 := c.1 • e
    have hno_half' : ∀ i : ZMod 5, 2 * #(cosetFiber A H e' i) < 5 ^ (n - 1) := (hscale c).2
    rcases hcases with ⟨hr0, hr1⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr4⟩
    · -- Case 1: A'_0 and A'_1 are rich; (A'_0 + A'_1) ∩ A'_1 = ∅
      have hdisj01 : Disjoint (cosetFiber A H e' 0 + cosetFiber A H e' 1)
          (cosetFiber A H e' 1) := by
        simpa only [zero_add] using disjoint_add_cosetFiber_of_isSumFree hA H e' 0 1
      have hle := card_add_card_add_two_mul_card_le_of_isCoatom hn2 hH
        (cosetFiber_subset_subgroup A H e' 0) (cosetFiber_subset_subgroup A H e' 1)
        (cosetFiber_subset_subgroup A H e' 1) hdisj01 hr0 hr1
        (Finset.card_pos.mp (by omega))
      omega
    · -- Case 2: A'_1 and A'_2 are rich; (A'_1 + A'_1) ∩ A'_2 = ∅
      have hdisj12 : Disjoint (cosetFiber A H e' 1 + cosetFiber A H e' 1)
          (cosetFiber A H e' 2) := by
        have h11 : (1 : ZMod 5) + 1 = 2 := by decide
        simpa only [h11] using disjoint_add_cosetFiber_of_isSumFree hA H e' 1 1
      have hle := card_add_card_add_two_mul_card_le_of_isCoatom hn2 hH
        (cosetFiber_subset_subgroup A H e' 1) (cosetFiber_subset_subgroup A H e' 1)
        (cosetFiber_subset_subgroup A H e' 2) hdisj12 hr1 hr1
        (Finset.card_pos.mp (by omega))
      omega
    · -- Case 3: A'_1 and A'_4 are rich
      have hdisj140 : Disjoint (cosetFiber A H e' 1 + cosetFiber A H e' 4)
          (cosetFiber A H e' 0) := by
        have h14 : (1 : ZMod 5) + 4 = 0 := by decide
        simpa only [h14] using disjoint_add_cosetFiber_of_isSumFree hA H e' 1 4
      have hdisj112 : Disjoint (cosetFiber A H e' 1 + cosetFiber A H e' 1)
          (cosetFiber A H e' 2) := by
        have h11 : (1 : ZMod 5) + 1 = 2 := by decide
        simpa only [h11] using disjoint_add_cosetFiber_of_isSumFree hA H e' 1 1
      have hdisj443 : Disjoint (cosetFiber A H e' 4 + cosetFiber A H e' 4)
          (cosetFiber A H e' 3) := by
        have h44 : (4 : ZMod 5) + 4 = 3 := by decide
        simpa only [h44] using disjoint_add_cosetFiber_of_isSumFree hA H e' 4 4
      have hle1 := card_add_card_add_two_mul_card_le_of_isCoatom_or_empty hn2 hH
        (cosetFiber_subset_subgroup A H e' 1) (cosetFiber_subset_subgroup A H e' 4)
        (cosetFiber_subset_subgroup A H e' 0) hdisj140 (hno_half' 1) (hno_half' 4) hr1 hr4
      have hle2 := card_add_card_add_two_mul_card_le_of_isCoatom_or_empty hn2 hH
        (cosetFiber_subset_subgroup A H e' 1) (cosetFiber_subset_subgroup A H e' 1)
        (cosetFiber_subset_subgroup A H e' 2) hdisj112 (hno_half' 1) (hno_half' 1) hr1 hr1
      have hle3 := card_add_card_add_two_mul_card_le_of_isCoatom_or_empty hn2 hH
        (cosetFiber_subset_subgroup A H e' 4) (cosetFiber_subset_subgroup A H e' 4)
        (cosetFiber_subset_subgroup A H e' 3) hdisj443 (hno_half' 4) (hno_half' 4) hr4 hr4
      have hsumA : #(cosetFiber A H e' 0) + #(cosetFiber A H e' 1) + #(cosetFiber A H e' 2) +
          #(cosetFiber A H e' 3) + #(cosetFiber A H e' 4) = #A := by
        have htot := sum_card_cosetFiber (by omega) A hH (hscale c).1
        have h5 : ∑ i : ZMod 5, #(cosetFiber A H e' i) =
            #(cosetFiber A H e' 0) + #(cosetFiber A H e' 1) + #(cosetFiber A H e' 2) +
              #(cosetFiber A H e' 3) + #(cosetFiber A H e' 4) := by
          change ∑ i : Fin 5, #(cosetFiber A H e' i) = _
          rw [Fin.sum_univ_five]
          rfl
        rw [← h5]
        exact htot
      omega

private lemma exists_not_mem_of_isCoatom_rich {n : ℕ} {H : AddSubgroup (Fin n → ZMod 5)}
    (hH : IsCoatom H) : ∃ e : Fin n → ZMod 5, e ∉ H := by
  by_contra hall
  push Not at hall
  exact hH.1 (eq_top_iff.mpr fun x _ ↦ hall x)

private lemma mk'_smul_injective_rich {n : ℕ} (hn : 1 ≤ n) {H : AddSubgroup (Fin n → ZMod 5)}
    (hH : IsCoatom H) {e : Fin n → ZMod 5} (he : e ∉ H) :
    Function.Injective (fun i : ZMod 5 ↦ QuotientAddGroup.mk' H (i • e)) := by
  intro i j hij
  have hdiff : -(i • e) + j • e ∈ H := QuotientAddGroup.eq.mp hij
  have hu := (existsUnique_coset_decomp hn hH he (j • e)).unique
    ⟨hdiff, show (i, -(i • e) + j • e).1 • e + (i, -(i • e) + j • e).2 = j • e by
      dsimp only; abel⟩
    ⟨H.zero_mem, show (j, (0 : Fin n → ZMod 5)).1 • e + (j, 0).2 = j • e by simp⟩
  exact congrArg Prod.fst hu

private lemma card_filter_mk'_eq_card_cosetFiber_rich {n : ℕ} (A : Finset (Fin n → ZMod 5))
    {H : AddSubgroup (Fin n → ZMod 5)} (e : Fin n → ZMod 5) (i : ZMod 5)
    [DecidableEq ((Fin n → ZMod 5) ⧸ H)] :
    #(A.filter fun a ↦ QuotientAddGroup.mk' H a = QuotientAddGroup.mk' H (i • e)) =
      #(cosetFiber A H e i) := by
  have hset : (A.filter fun a ↦ QuotientAddGroup.mk' H a = QuotientAddGroup.mk' H (i • e)) =
      (cosetFiber A H e i).image (fun h ↦ i • e + h) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, mem_cosetFiber_iff]
    constructor
    · rintro ⟨haA, hmk⟩
      have hdiff : -(i • e) + a ∈ H := QuotientAddGroup.eq.mp hmk.symm
      exact ⟨-(i • e) + a, ⟨hdiff, by rwa [add_neg_cancel_left]⟩, add_neg_cancel_left (i • e) a⟩
    · rintro ⟨h, ⟨hhH, hmem⟩, rfl⟩
      refine ⟨hmem, ?_⟩
      have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hhH
      rw [map_add, h0, add_zero]
  rw [hset, Finset.card_image_of_injective _ (add_right_injective (i • e))]

/-- Coordinate-free quotient form of **Proposition 3** of `arXiv:2301.06750`:
Let `n ≥ 1` and suppose `A ⊆ Fin n → ZMod 5` is sum-free with `2 * #A > 3 * 5 ^ (n - 1)`. If
`H < Fin n → ZMod 5` is a maximal proper subgroup such that every coset in `(Fin n → ZMod 5) ⧸ H`
contains fewer than `|H| / 2` elements of `A`, then at most one coset contains more than
`(2 / 5) * |H|` elements of `A`. -/
theorem card_rich_quotient_cosets_le_one {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : Set.IsSumFree (A : Set (Fin n → ZMod 5)))
    (hcard : 3 * 5 ^ (n - 1) < 2 * #A)
    {H : AddSubgroup (Fin n → ZMod 5)} (hH : IsCoatom H)
    [Fintype ((Fin n → ZMod 5) ⧸ H)] [DecidableEq ((Fin n → ZMod 5) ⧸ H)]
    (hno_half : ∀ q : (Fin n → ZMod 5) ⧸ H,
      2 * #(A.filter fun a ↦ QuotientAddGroup.mk' H a = q) < 5 ^ (n - 1)) :
    #(Finset.univ.filter fun q : (Fin n → ZMod 5) ⧸ H ↦
      2 * 5 ^ (n - 1) < 5 * #(A.filter fun a ↦ QuotientAddGroup.mk' H a = q)) ≤ 1 := by
  obtain ⟨e, he⟩ := exists_not_mem_of_isCoatom_rich hH
  have hno_half_i : ∀ i : ZMod 5, 2 * #(cosetFiber A H e i) < 5 ^ (n - 1) := by
    intro i
    rw [← card_filter_mk'_eq_card_cosetFiber_rich A e i]
    exact hno_half (QuotientAddGroup.mk' H (i • e))
  have hcard_eq :
      #(Finset.univ.filter fun q : (Fin n → ZMod 5) ⧸ H ↦
        2 * 5 ^ (n - 1) < 5 * #(A.filter fun a ↦ QuotientAddGroup.mk' H a = q)) =
      #(Finset.univ.filter fun i : ZMod 5 ↦ 2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e i)) := by
    symm
    refine Finset.card_bij (fun i _ ↦ QuotientAddGroup.mk' H (i • e)) ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [card_filter_mk'_eq_card_cosetFiber_rich A e i]
      exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact mk'_smul_injective_rich hn hH he hij
    · intro q hq
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
      obtain ⟨⟨i, h⟩, ⟨hhH, rfl⟩, -⟩ := existsUnique_coset_decomp hn hH he x
      have hmk : QuotientAddGroup.mk' H (i • e + h) = QuotientAddGroup.mk' H (i • e) := by
        have h0 : QuotientAddGroup.mk' H h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hhH
        rw [map_add, h0, add_zero]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmk.symm⟩
      have hq' := (Finset.mem_filter.mp hq).2
      rwa [hmk, card_filter_mk'_eq_card_cosetFiber_rich A e i] at hq'
  rw [hcard_eq]
  exact card_rich_cosets_le_one hn hA hcard hH he hno_half_i

end RichCosets

/-! ### 3. Joint non-vacuity witnesses -/

section NonVacuity

private lemma fin2_eta (x : Fin 2 → ZMod 5) : ![x 0, x 1] = x := by
  ext i
  fin_cases i <;> rfl

/-- Joint non-vacuity witness for **Lemma 2**
(`card_add_card_add_two_mul_card_le`) in `Fin 2 → ZMod 5` with `#A = #B = 11 > 10` and `#C = 1`. -/
theorem exists_nonvacuous_lemma_two :
    ∃ (n : ℕ) (A B C : Finset (Fin n → ZMod 5)),
      1 ≤ n ∧ Disjoint (A + B) C ∧
      2 * 5 ^ (n - 1) < #A ∧ 2 * 5 ^ (n - 1) < #B ∧ C.Nonempty ∧
      #A + #B + 2 * #C ≤ 6 * 5 ^ (n - 1) := by
  let A : Finset (Fin 2 → ZMod 5) :=
    Finset.univ.filter fun x ↦ x 0 = 0 ∨ x 0 = 1 ∨ x = ![2, 0]
  let C : Finset (Fin 2 → ZMod 5) := {![4, 1]}
  let S₀ : Finset (Fin 2 → ZMod 5) := Finset.univ.image fun y : ZMod 5 ↦ ![0, y]
  let S₁ : Finset (Fin 2 → ZMod 5) := Finset.univ.image fun y : ZMod 5 ↦ ![1, y]
  have hS₀_mem : ∀ x : Fin 2 → ZMod 5, x ∈ S₀ ↔ x 0 = 0 := by
    intro x
    simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro hx0; exact ⟨x 1, by rw [← hx0, fin2_eta]⟩
  have hS₁_mem : ∀ x : Fin 2 → ZMod 5, x ∈ S₁ ↔ x 0 = 1 := by
    intro x
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro hx0; exact ⟨x 1, by rw [← hx0, fin2_eta]⟩
  have hA_eq : A = (S₀ ∪ S₁) ∪ {![2, 0]} := by
    ext x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, hS₀_mem, hS₁_mem, or_assoc]
  have hS₀_card : #S₀ = 5 := by
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ congrFun h 1), Finset.card_univ,
      ZMod.card]
  have hS₁_card : #S₁ = 5 := by
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ congrFun h 1), Finset.card_univ,
      ZMod.card]
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have h0 := (hS₀_mem x).mp hx0
    have h1 := (hS₁_mem x).mp hx1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have h20_not : (![2, 0] : Fin 2 → ZMod 5) ∉ S₀ ∪ S₁ := by
    simp only [Finset.mem_union, hS₀_mem, hS₁_mem, Matrix.cons_val_zero]
    decide
  have hA_card : #A = 11 := by
    rw [hA_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr h20_not),
      Finset.card_union_of_disjoint hdisj01, hS₀_card, hS₁_card, Finset.card_singleton]
  have hdisj : Disjoint (A + A) C := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    obtain ⟨a, haA, b, hbA, hab⟩ := Finset.mem_add.mp hmem
    have ha := (Finset.mem_filter.mp haA).2
    have hb := (Finset.mem_filter.mp hbA).2
    have h0 : a 0 + b 0 = 4 := congrFun hab 0
    have h1 : a 1 + b 1 = 1 := congrFun hab 1
    rcases ha with ha0 | ha0 | rfl <;> rcases hb with hb0 | hb0 | rfl
    · rw [ha0, hb0] at h0; exact absurd h0 (by decide)
    · rw [ha0, hb0] at h0; exact absurd h0 (by decide)
    · rw [ha0] at h0; exact absurd h0 (by decide)
    · rw [ha0, hb0] at h0; exact absurd h0 (by decide)
    · rw [ha0, hb0] at h0; exact absurd h0 (by decide)
    · rw [ha0] at h0; exact absurd h0 (by decide)
    · rw [hb0] at h0; exact absurd h0 (by decide)
    · rw [hb0] at h0; exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
  have hA_gt : 2 * 5 ^ (2 - 1) < #A := by rw [hA_card]; norm_num
  have hC_ne : C.Nonempty := Finset.singleton_nonempty _
  exact ⟨2, A, A, C, by norm_num, hdisj, hA_gt, hA_gt, hC_ne,
    card_add_card_add_two_mul_card_le (by norm_num) hdisj hA_gt hA_gt hC_ne⟩

/-- Joint non-vacuity witness for **Proposition 3** (`card_rich_cosets_le_one`) in
`Fin 2 → ZMod 5` with `A = {x | x 0 = 1 ∨ x 0 = 4}` (`#A = 10`), `H = {x | x 1 = 0}`, and
`e = ![0, 1]`, where every `H`-coset fiber has size `2`. -/
theorem exists_nonvacuous_prop_three :
    ∃ (n : ℕ) (A : Finset (Fin n → ZMod 5)) (H : AddSubgroup (Fin n → ZMod 5))
      (e : Fin n → ZMod 5),
      1 ≤ n ∧ Set.IsSumFree (A : Set (Fin n → ZMod 5)) ∧
      3 * 5 ^ (n - 1) < 2 * #A ∧ IsCoatom H ∧ e ∉ H ∧
      (∀ i : ZMod 5, 2 * #(cosetFiber A H e i) < 5 ^ (n - 1)) ∧
      #(Finset.univ.filter fun i : ZMod 5 ↦
        2 * 5 ^ (n - 1) < 5 * #(cosetFiber A H e i)) ≤ 1 := by
  let A : Finset (Fin 2 → ZMod 5) := Finset.univ.filter fun x ↦ x 0 = 1 ∨ x 0 = 4
  let H : AddSubgroup (Fin 2 → ZMod 5) :=
    { carrier := {x | x 1 = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_eq_zero] at ha ⊢
        exact ha }
  let e : Fin 2 → ZMod 5 := ![0, 1]
  have hA_sf : Set.IsSumFree (A : Set (Fin 2 → ZMod 5)) := by
    intro a ha b hb hab
    have ha0 := (Finset.mem_filter.mp ha).2
    have hb0 := (Finset.mem_filter.mp hb).2
    have hab0 := (Finset.mem_filter.mp hab).2
    change a 0 + b 0 = 1 ∨ a 0 + b 0 = 4 at hab0
    rcases ha0 with ha0 | ha0 <;> rcases hb0 with hb0 | hb0 <;>
      rw [ha0, hb0] at hab0 <;> exact absurd hab0 (by decide)
  let S₁ : Finset (Fin 2 → ZMod 5) := Finset.univ.image fun y : ZMod 5 ↦ ![1, y]
  let S₄ : Finset (Fin 2 → ZMod 5) := Finset.univ.image fun y : ZMod 5 ↦ ![4, y]
  have hS₁_mem : ∀ x : Fin 2 → ZMod 5, x ∈ S₁ ↔ x 0 = 1 := by
    intro x
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro hx0; exact ⟨x 1, by rw [← hx0, fin2_eta]⟩
  have hS₄_mem : ∀ x : Fin 2 → ZMod 5, x ∈ S₄ ↔ x 0 = 4 := by
    intro x
    simp only [S₄, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro hx0; exact ⟨x 1, by rw [← hx0, fin2_eta]⟩
  have hA_eq : A = S₁ ∪ S₄ := by
    ext x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hS₁_mem, hS₄_mem]
  have hdisj14 : Disjoint S₁ S₄ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx4
    have h1 := (hS₁_mem x).mp hx1
    have h4 := (hS₄_mem x).mp hx4
    rw [h1] at h4
    exact absurd h4 (by decide)
  have hA_card : #A = 10 := by
    rw [hA_eq, Finset.card_union_of_disjoint hdisj14,
      Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ congrFun h 1),
      Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ congrFun h 1), Finset.card_univ, ZMod.card]
  have hcard : 3 * 5 ^ (2 - 1) < 2 * #A := by rw [hA_card]; norm_num
  have hH : IsCoatom H := by
    rw [isCoatom_iff_natCard_eq_five_pow (by norm_num : 1 ≤ 2) H]
    let eqv : H ≃ ZMod 5 :=
      { toFun := fun x ↦ x.1 0
        invFun := fun y ↦ ⟨![y, 0], rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
          change ![x 0, 0] = x
          rw [← (show x 1 = 0 from hx), fin2_eta])
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  have he : e ∉ H := by
    change e 1 ≠ 0
    decide
  have hno_half : ∀ i : ZMod 5, 2 * #(cosetFiber A H e i) < 5 ^ (2 - 1) := by
    intro i
    have hfib : cosetFiber A H e i = {![1, 0], ![4, 0]} := by
      ext h
      simp only [mem_cosetFiber_iff, Finset.mem_insert, Finset.mem_singleton, A, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have h0 : (i • e + h) 0 = h 0 := by simp [e]
      rw [h0]
      change (h 1 = 0 ∧ (h 0 = 1 ∨ h 0 = 4)) ↔ _
      constructor
      · rintro ⟨hh1, hh0 | hh0⟩
        · left; rw [← hh0, ← hh1, fin2_eta]
        · right; rw [← hh0, ← hh1, fin2_eta]
      · rintro (rfl | rfl)
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr rfl⟩
    have hne : (![1, 0] : Fin 2 → ZMod 5) ≠ ![4, 0] := fun h ↦
      absurd (congrFun h 0) (by decide)
    rw [hfib, Finset.card_pair hne]
    norm_num
  exact ⟨2, A, H, e, by norm_num, hA_sf, hcard, hH, he, hno_half,
    card_rich_cosets_le_one (by norm_num) hA_sf hcard hH he hno_half⟩

end NonVacuity

end Papers.arxiv_2301_06750
