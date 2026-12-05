module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", arXiv:2311.11733 (v1),
https://arxiv.org/abs/2311.11733 (CC-BY-4.0). Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2311_11733.PartitionColoring

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Linearity of `r`-Unique and Partial `η`-Injective Colourings in `G(n, p)`

Probabilistic-method `q`-colouring analysis and main Section 2 linearity bounds for Ghurumuruhan
Ganesan, "Linearity Property of Unique
Colourings in Random Graphs", `arXiv:2311.11733v1`:

1. **Probabilistic-method uniform `q`-colouring (`con_col24.tex:453-470`)**:
   combinatorial counting bound `bad_uniqueColorCount_prob_le` on uniform `q`-colourings via
   `Fintype.piFinset` and factorial estimates, showing that any deterministic graph satisfying
   `degreeConcentrationEvent` admits an `r`-unique colouring with `⌈D * n * p⌉₊` colours
   (`exists_rUniqueColoring_of_degreeConcentration`).
2. **Main Linearity Bounds**:
   - `rUniqueChromaticNumber_bounds`: with probability at least
     `1 - n ^ (-γ)`, `r ≤ χ_{U,r}(G) ≤ D₀ max(r, log n)` for all `1 ≤ r ≤ θ n p`.
   - `etaInjectiveChromaticNumber_bounds`: with probability
     at least `1 - n ^ (-γ)`, `η n p / 2 ≤ χ_{i,η}(G) ≤ D n p`.
   - Concrete intended-domain non-vacuity witnesses `exists_rUniqueChromaticNumber_bounds_witness`
     and `exists_etaInjectiveChromaticNumber_bounds_witness`.

## Main declarations

- `Papers.arxiv_2311_11733.badColoringSet`
- `Papers.arxiv_2311_11733.bad_uniqueColorCount_prob_le`
- `Papers.arxiv_2311_11733.exists_rUniqueColoring_of_degreeConcentration`
- `Papers.arxiv_2311_11733.rUniqueChromaticNumber_bounds`
- `Papers.arxiv_2311_11733.etaInjectiveChromaticNumber_bounds`
- `Papers.arxiv_2311_11733.exists_rUniqueChromaticNumber_bounds_witness`
- `Papers.arxiv_2311_11733.exists_etaInjectiveChromaticNumber_bounds_witness`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11733

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset SimpleGraph

/-! ### 1. Probabilistic-Method Uniform `q`-Colouring -/

section ProbabilisticMethod

/-- Event that a `q`-colouring `f : V → Fin q` has at most `b` unique colours on `S`
(`con_col24.tex:455-466`). -/
def badColoringSet {V : Type*} (S : Set V) (b q : ℕ) : Set (V → Fin q) :=
  {f | uniqueColorCount S f ≤ b}

@[simp]
theorem mem_badColoringSet {V : Type*} {S : Set V} {b q : ℕ} {f : V → Fin q} :
    f ∈ badColoringSet S b q ↔ uniqueColorCount S f ≤ b :=
  Iff.rfl

private lemma exp_half_le_sixteen_ninths_local : Real.exp (1 / 2 : ℝ) ≤ 16 / 9 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have hsq : (9 / 16 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    calc
      (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp (-1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp (2 * (-1 / 4 : ℝ)) := (Real.exp_nat_mul (-1 / 4 : ℝ) 2).symm
      _ = Real.exp (-1 / 2 : ℝ) := by ring_nf
  have hprod := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (1 / 2 : ℝ)).le
  have hsimp : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [hsimp] at hprod
  linarith

private lemma self_pow_le_three_pow_mul_factorial :
    ∀ ℓ : ℕ, (ℓ : ℝ) ^ ℓ ≤ (3 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)
  | 0 => by simp
  | ℓ + 1 => by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · norm_num
    · have ih := self_pow_le_three_pow_mul_factorial ℓ
      have hℓ_real : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
      have hstep : ((ℓ + 1 : ℝ) / (ℓ : ℝ)) ^ ℓ ≤ 3 := by
        have hdiv : (ℓ + 1 : ℝ) / (ℓ : ℝ) = 1 + 1 / (ℓ : ℝ) := by field_simp [hℓ_real.ne']
        have hexp : 1 + 1 / (ℓ : ℝ) ≤ Real.exp (1 / (ℓ : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (ℓ : ℝ))]
        have hpow : (1 + 1 / (ℓ : ℝ)) ^ ℓ ≤ Real.exp 1 := by
          calc
            (1 + 1 / (ℓ : ℝ)) ^ ℓ ≤ Real.exp (1 / (ℓ : ℝ)) ^ ℓ :=
              pow_le_pow_left₀ (by positivity) hexp ℓ
            _ = Real.exp ((ℓ : ℝ) * (1 / (ℓ : ℝ))) := (Real.exp_nat_mul _ ℓ).symm
            _ = Real.exp 1 := by rw [mul_one_div_cancel hℓ_real.ne']
        have he1_le3 : Real.exp 1 ≤ 3 := by
          have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
            linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
          have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 : ℝ) := by
            calc
              (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6 : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
              _ = Real.exp (6 * (-1 / 6 : ℝ)) := (Real.exp_nat_mul (-1 / 6 : ℝ) 6).symm
              _ = Real.exp (-1 : ℝ) := by ring_nf
          have hprod := mul_le_mul_of_nonneg_right h6 (Real.exp_pos 1).le
          rw [← Real.exp_add] at hprod
          norm_num at hprod
          linarith
        rw [hdiv]
        exact hpow.trans he1_le3
      have hpow_mul : ((ℓ : ℝ) + 1) ^ ℓ ≤ 3 * (ℓ : ℝ) ^ ℓ := by
        have hpos_pow : 0 < (ℓ : ℝ) ^ ℓ := pow_pos hℓ_real ℓ
        have hm := mul_le_mul_of_nonneg_right hstep hpos_pow.le
        rwa [div_pow, div_mul_cancel₀ _ hpos_pow.ne'] at hm
      rw [Nat.factorial_succ]
      push_cast
      have h3 : ((ℓ : ℝ) + 1) ^ ℓ ≤ 3 * ((3 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) :=
        hpow_mul.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
      calc
        ((ℓ : ℝ) + 1) ^ (ℓ + 1) = ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) ^ ℓ := by ring
        _ ≤ ((ℓ : ℝ) + 1) * (3 * ((3 : ℝ) ^ ℓ * (ℓ.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (3 : ℝ) ^ (ℓ + 1) * (((ℓ : ℝ) + 1) * (ℓ.factorial : ℝ)) := by ring

private lemma choose_mul_self_pow_le_three_mul_pow (q ℓ : ℕ) :
    (q.choose ℓ : ℝ) * (ℓ : ℝ) ^ ℓ ≤ (3 * (q : ℝ)) ^ ℓ := by
  have hch : (q.choose ℓ : ℝ) ≤ ((q : ℝ) ^ ℓ) / (ℓ.factorial : ℝ) := by
    simpa using Nat.choose_le_pow_div ℓ q (α := ℝ)
  have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hch_mul : (q.choose ℓ : ℝ) * (ℓ.factorial : ℝ) ≤ (q : ℝ) ^ ℓ :=
    (le_div_iff₀ hfac_pos).mp hch
  have hself := self_pow_le_three_pow_mul_factorial ℓ
  have hprod : ((q.choose ℓ : ℝ) * (ℓ : ℝ) ^ ℓ) * (ℓ.factorial : ℝ) ≤
      ((3 * (q : ℝ)) ^ ℓ) * (ℓ.factorial : ℝ) := by
    calc
      ((q.choose ℓ : ℝ) * (ℓ : ℝ) ^ ℓ) * (ℓ.factorial : ℝ)
        = ((q.choose ℓ : ℝ) * (ℓ.factorial : ℝ)) * (ℓ : ℝ) ^ ℓ := by ring
      _ ≤ (q : ℝ) ^ ℓ * ((3 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) :=
        mul_le_mul hch_mul hself (by positivity) (by positivity)
      _ = ((3 * (q : ℝ)) ^ ℓ) * (ℓ.factorial : ℝ) := by
        rw [mul_pow]
        ring
  exact le_of_mul_le_mul_right hprod hfac_pos

/-- Combinatorial probability bound on uniform `q`-colourings (`\label{stich}`,
`con_col24.tex:455-466`): for any subset `S` of a finite vertex type `V` of size `m = #S`,
`b ≤ m`, and `q ≥ 1` with `m ≤ 2 * q`,
`ℙ_X(uniqueColorCount S f ≤ b) ≤ 6 ^ m * (m / (2 q)) ^ (m - b - (m - b) / 2)`. -/
theorem bad_uniqueColorCount_prob_le {V : Type*} [Fintype V]
    (S : Finset V) {b q : ℕ} (hb : b ≤ #S) (hq1 : 1 ≤ q) (hmq : #S ≤ 2 * q) :
    have : NeZero q := ⟨by omega⟩
    (uniformColoringMeasure V q).real (badColoringSet (S : Set V) b q) ≤
      (6 : ℝ) ^ #S * ((#S : ℝ) / (2 * (q : ℝ))) ^ (#S - b - (#S - b) / 2) := by
  classical
  have hnz : NeZero q := ⟨by omega⟩
  set m : ℕ := #S
  let badFin : Finset (V → Fin q) :=
    Finset.univ.filter fun f : V → Fin q ↦ uniqueColorCount (S : Set V) f ≤ b
  have hncard : (badColoringSet (S : Set V) b q).ncard = #badFin := by
    rw [← Set.ncard_coe_finset badFin]
    congr 1
    ext f
    simp [badFin]
  let box : Finset V → Finset (Fin q) → Finset (V → Fin q) := fun U L' ↦
    Fintype.piFinset fun v : V ↦ if v ∈ S \ U then L' else Finset.univ
  let layer : ℕ → Finset (V → Fin q) := fun k ↦
    (S.powersetCard k).biUnion fun U ↦
      ((Finset.univ : Finset (Fin q)).powersetCard ((m - k) / 2)).biUnion fun L' ↦ box U L'
  have hcover : badFin ⊆ (Finset.range (b + 1)).biUnion layer := by
    intro f hf
    have hfb : uniqueColorCount (S : Set V) f ≤ b := (Finset.mem_filter.mp hf).2
    let U : Finset V := S.filter fun v ↦ ∀ w ∈ S, w ≠ v → f v ≠ f w
    have hU_card : #U = uniqueColorCount (S : Set V) f := by
      convert (uniqueColorCount_coe_finset S f).symm
    let k : ℕ := #U
    have hk_le : k ≤ b := hU_card.le.trans hfb
    have hU_sub : U ⊆ S := Finset.filter_subset _ S
    let R : Finset V := S \ U
    have hR_card : #R = m - k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub]
    let L : Finset (Fin q) := R.image f
    have htwo_mul_L : 2 * #L ≤ #R := by
      have hfib_ge2 : ∀ c ∈ L, 2 ≤ #(R.filter fun v ↦ f v = c) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hxR, rfl⟩
        obtain ⟨hxS, hx_notU⟩ := Finset.mem_sdiff.mp hxR
        simp only [U, Finset.mem_filter, hxS, true_and, not_forall, not_not] at hx_notU
        obtain ⟨y, hyS, hyx, hfy⟩ := hx_notU
        have hy_notU : y ∉ U := by
          intro hyU
          exact (Finset.mem_filter.mp hyU).2 x hxS hyx.symm hfy.symm
        have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyS, hy_notU⟩
        have hpair : ({x, y} : Finset V) ⊆ R.filter (fun v ↦ f v = f x) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzy
          · exact Finset.mem_filter.mpr ⟨hxR, rfl⟩
          · rw [Finset.mem_singleton.mp hzy]
            exact Finset.mem_filter.mpr ⟨hyR, hfy.symm⟩
        calc
          2 = #({x, y} : Finset V) := (Finset.card_pair hyx.symm).symm
          _ ≤ #(R.filter fun v ↦ f v = f x) := Finset.card_le_card hpair
      calc
        2 * #L = ∑ _c ∈ L, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ L, #(R.filter fun v ↦ f v = c) := Finset.sum_le_sum hfib_ge2
        _ = #R := (Finset.card_eq_sum_card_fiberwise
          (fun v hv ↦ Finset.mem_image_of_mem f hv)).symm
    have hL_le_ell : #L ≤ (m - k) / 2 := by omega
    have hell_le_q : (m - k) / 2 ≤ Fintype.card (Fin q) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨L', hLL', hL'_card⟩ := Finset.exists_superset_card_eq hL_le_ell hell_le_q
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨hU_sub, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨L', Finset.mem_powersetCard.mpr ⟨L'.subset_univ, hL'_card⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro v
    split_ifs with hvR
    · exact hLL' (Finset.mem_image_of_mem f hvR)
    · exact Finset.mem_univ _
  have hbox_card : ∀ {k : ℕ} {U : Finset V} {L' : Finset (Fin q)},
      U ∈ S.powersetCard k → L' ∈ (Finset.univ : Finset (Fin q)).powersetCard ((m - k) / 2) →
      #(box U L') = ((m - k) / 2) ^ (m - k) * q ^ (Fintype.card V - (m - k)) := by
    intro k U L' hU hL'
    obtain ⟨hU_sub, hU_card⟩ := Finset.mem_powersetCard.mp hU
    have hL'_card : #L' = (m - k) / 2 := (Finset.mem_powersetCard.mp hL').2
    have hR_card : #(S \ U) = m - k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub, hU_card]
    dsimp only [box]
    rw [Fintype.card_piFinset]
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v : V ↦ v ∈ S \ U)
      (f := fun v : V ↦ #(if v ∈ S \ U then L' else (Finset.univ : Finset (Fin q))))
    rw [← hsplit]
    have h1 : (∏ x ∈ Finset.univ.filter (fun v : V ↦ v ∈ S \ U),
        #(if x ∈ S \ U then L' else (Finset.univ : Finset (Fin q)))) =
        ((m - k) / 2) ^ (m - k) := by
      have hf1 : Finset.univ.filter (fun v : V ↦ v ∈ S \ U) = S \ U := by
        ext v
        simp
      rw [hf1]
      calc
        _ = ∏ _x ∈ S \ U, #L' :=
          Finset.prod_congr rfl fun x hx ↦ by simp [hx]
        _ = #L' ^ #(S \ U) := Finset.prod_const _
        _ = ((m - k) / 2) ^ (m - k) := by rw [hL'_card, hR_card]
    have h2 : (∏ x ∈ Finset.univ.filter (fun v : V ↦ ¬ v ∈ S \ U),
        #(if x ∈ S \ U then L' else (Finset.univ : Finset (Fin q)))) =
        q ^ (Fintype.card V - (m - k)) := by
      have hc2 : #(Finset.univ.filter fun v : V ↦ ¬ v ∈ S \ U) =
          Fintype.card V - (m - k) := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset V)) (p := fun v : V ↦ v ∈ S \ U)
        have hf1 : Finset.univ.filter (fun v : V ↦ v ∈ S \ U) = S \ U := by
          ext v
          simp
        rw [hf1, hR_card, Finset.card_univ] at htot
        omega
      calc
        _ = ∏ _x ∈ Finset.univ.filter (fun v : V ↦ ¬ v ∈ S \ U), q := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hnx : x ∉ S \ U := (Finset.mem_filter.mp hx).2
          simp [hnx]
        _ = q ^ #(Finset.univ.filter fun v : V ↦ ¬ v ∈ S \ U) := Finset.prod_const _
        _ = q ^ (Fintype.card V - (m - k)) := by rw [hc2]
    rw [h1, h2]
  have hlayer_real : ∀ k ∈ Finset.range (b + 1),
      (#(layer k) : ℝ) / (q : ℝ) ^ Fintype.card V ≤
        (m.choose k : ℝ) * (3 : ℝ) ^ m * ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2) := by
    intro k hk
    have hk_le_b : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_le_m : k ≤ m := hk_le_b.trans hb
    set ℓ : ℕ := (m - k) / 2
    have hlayer_nat : #(layer k) ≤
        m.choose k * (q.choose ℓ * (ℓ ^ (m - k) * q ^ (Fintype.card V - (m - k)))) := by
      dsimp only [layer]
      calc
        _ ≤ ∑ U ∈ S.powersetCard k,
            #(((Finset.univ : Finset (Fin q)).powersetCard ℓ).biUnion fun L' ↦ box U L') :=
          Finset.card_biUnion_le
        _ ≤ ∑ U ∈ S.powersetCard k,
            ∑ L' ∈ (Finset.univ : Finset (Fin q)).powersetCard ℓ, #(box U L') :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
        _ = ∑ U ∈ S.powersetCard k,
            ∑ _L' ∈ (Finset.univ : Finset (Fin q)).powersetCard ℓ,
              (ℓ ^ (m - k) * q ^ (Fintype.card V - (m - k))) := by
          refine Finset.sum_congr rfl fun U hU ↦ Finset.sum_congr rfl fun L' hL' ↦ ?_
          exact hbox_card hU hL'
        _ = m.choose k * (q.choose ℓ * (ℓ ^ (m - k) * q ^ (Fintype.card V - (m - k)))) := by
          simp [Finset.card_powersetCard, m]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hmk_le_V : m - k ≤ Fintype.card V :=
      (Nat.sub_le m k).trans (Finset.card_le_univ S)
    have hpow_split : (q : ℝ) ^ Fintype.card V =
        (q : ℝ) ^ (m - k) * (q : ℝ) ^ (Fintype.card V - (m - k)) := by
      rw [← pow_add, Nat.add_sub_of_le hmk_le_V]
    have hcancel_V : ((m.choose k * (q.choose ℓ * (ℓ ^ (m - k) *
          q ^ (Fintype.card V - (m - k)))) : ℕ) : ℝ) / (q : ℝ) ^ Fintype.card V =
        (m.choose k : ℝ) * (((q.choose ℓ : ℝ) * (ℓ : ℝ) ^ (m - k)) / (q : ℝ) ^ (m - k)) := by
      rw [hpow_split]
      push_cast
      have hq1_ne : (q : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero (m - k) hq_pos.ne'
      have hq2_ne : (q : ℝ) ^ (Fintype.card V - (m - k)) ≠ 0 :=
        pow_ne_zero (Fintype.card V - (m - k)) hq_pos.ne'
      field_simp [hq1_ne, hq2_ne]
    have hℓ_le_mk : ℓ ≤ m - k := Nat.div_le_self _ 2
    have hℓ_le_m : ℓ ≤ m := hℓ_le_mk.trans (Nat.sub_le m k)
    have hratio_k : ((q.choose ℓ : ℝ) * (ℓ : ℝ) ^ (m - k)) / (q : ℝ) ^ (m - k) ≤
        (3 : ℝ) ^ m * ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2) := by
      have hsplit_mk : m - k = ℓ + (m - k - ℓ) := (Nat.add_sub_of_le hℓ_le_mk).symm
      have hnum : (q.choose ℓ : ℝ) * (ℓ : ℝ) ^ (m - k) ≤
          ((3 * (q : ℝ)) ^ ℓ) * (ℓ : ℝ) ^ (m - k - ℓ) := by
        conv_lhs => rw [hsplit_mk, pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (choose_mul_self_pow_le_three_mul_pow q ℓ) (by positivity)
      have hdiv1 : ((q.choose ℓ : ℝ) * (ℓ : ℝ) ^ (m - k)) / (q : ℝ) ^ (m - k) ≤
          (3 : ℝ) ^ ℓ * ((ℓ : ℝ) / (q : ℝ)) ^ (m - k - ℓ) := by
        have hden : (q : ℝ) ^ (m - k) = (q : ℝ) ^ ℓ * (q : ℝ) ^ (m - k - ℓ) := by
          rw [← pow_add, ← hsplit_mk]
        calc
          ((q.choose ℓ : ℝ) * (ℓ : ℝ) ^ (m - k)) / (q : ℝ) ^ (m - k)
            ≤ (((3 * (q : ℝ)) ^ ℓ) * (ℓ : ℝ) ^ (m - k - ℓ)) / (q : ℝ) ^ (m - k) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (3 : ℝ) ^ ℓ * ((ℓ : ℝ) / (q : ℝ)) ^ (m - k - ℓ) := by
            rw [hden, mul_pow, div_pow]
            field_simp [pow_ne_zero ℓ hq_pos.ne', pow_ne_zero (m - k - ℓ) hq_pos.ne']
      have hℓ_div : (ℓ : ℝ) / (q : ℝ) ≤ (m : ℝ) / (2 * (q : ℝ)) := by
        have h2ℓ : (2 : ℝ) * (ℓ : ℝ) ≤ (m : ℝ) := by
          have : 2 * ℓ ≤ m := (Nat.mul_div_le (m - k) 2).trans (Nat.sub_le m k)
          exact_mod_cast this
        rw [div_le_div_iff₀ hq_pos (by positivity)]
        nlinarith
      have hm_div_le1 : (m : ℝ) / (2 * (q : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hmq
      have hexp_ge : m - b - (m - b) / 2 ≤ m - k - ℓ := by
        dsimp only [ℓ]
        omega
      have h3_le : (3 : ℝ) ^ ℓ ≤ (3 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hℓ_le_m
      have hpow_ratio : ((ℓ : ℝ) / (q : ℝ)) ^ (m - k - ℓ) ≤
          ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2) := by
        calc
          ((ℓ : ℝ) / (q : ℝ)) ^ (m - k - ℓ)
            ≤ ((m : ℝ) / (2 * (q : ℝ))) ^ (m - k - ℓ) :=
              pow_le_pow_left₀ (by positivity) hℓ_div _
          _ ≤ ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2) :=
              pow_le_pow_of_le_one (by positivity) hm_div_le1 hexp_ge
      exact hdiv1.trans (mul_le_mul h3_le hpow_ratio (by positivity) (by positivity))
    calc
      (#(layer k) : ℝ) / (q : ℝ) ^ Fintype.card V
        ≤ ((m.choose k * (q.choose ℓ * (ℓ ^ (m - k) *
            q ^ (Fintype.card V - (m - k)))) : ℕ) : ℝ) / (q : ℝ) ^ Fintype.card V :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlayer_nat) (by positivity)
      _ = (m.choose k : ℝ) * (((q.choose ℓ : ℝ) * (ℓ : ℝ) ^ (m - k)) / (q : ℝ) ^ (m - k)) :=
          hcancel_V
      _ ≤ (m.choose k : ℝ) * ((3 : ℝ) ^ m *
            ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2)) :=
          mul_le_mul_of_nonneg_left hratio_k (by positivity)
      _ = (m.choose k : ℝ) * (3 : ℝ) ^ m *
            ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2) := by ring
  have hbad_le_sum : (#badFin : ℝ) / (q : ℝ) ^ Fintype.card V ≤
      ∑ k ∈ Finset.range (b + 1), ((#(layer k) : ℝ) / (q : ℝ) ^ Fintype.card V) := by
    have hcard_cov : #badFin ≤ ∑ k ∈ Finset.range (b + 1), #(layer k) :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_cov) (by positivity)
  have hsum_choose : ∑ k ∈ Finset.range (b + 1), (m.choose k : ℝ) ≤ (2 : ℝ) ^ m := by
    have hsub_range : Finset.range (b + 1) ⊆ Finset.range (m + 1) :=
      Finset.range_mono (Nat.succ_le_succ hb)
    calc
      ∑ k ∈ Finset.range (b + 1), (m.choose k : ℝ)
        ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = ((∑ k ∈ Finset.range (m + 1), m.choose k : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ = (2 : ℝ) ^ m := by
          rw [Nat.sum_range_choose]
          norm_cast
  rw [uniformColoringMeasure_real_apply, hncard]
  calc
    (#badFin : ℝ) / (q : ℝ) ^ Fintype.card V
      ≤ ∑ k ∈ Finset.range (b + 1), ((#(layer k) : ℝ) / (q : ℝ) ^ Fintype.card V) := hbad_le_sum
    _ ≤ ∑ k ∈ Finset.range (b + 1),
          ((m.choose k : ℝ) * (3 : ℝ) ^ m *
            ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2)) :=
        Finset.sum_le_sum hlayer_real
    _ = (∑ k ∈ Finset.range (b + 1), (m.choose k : ℝ)) *
          ((3 : ℝ) ^ m * ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
    _ ≤ (2 : ℝ) ^ m * ((3 : ℝ) ^ m * ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2)) :=
        mul_le_mul_of_nonneg_right hsum_choose (by positivity)
    _ = (6 : ℝ) ^ m * ((m : ℝ) / (2 * (q : ℝ))) ^ (m - b - (m - b) / 2) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

/-- Deterministic-to-probabilistic bridge (`con_col24.tex:453-470`): for every `0 < θ < 1`, setting
`ε = (1 - θ) / 4`, there exist constants `D ≥ 2` and `K ≥ 2` such that whenever `n ≥ 2`,
`K * log n ≤ n * p`, `0 ≤ r ≤ θ * n * p`, and `G ∈ degreeConcentrationEvent n p ε`, `G` admits an
`r`-unique colouring using at most `⌈D * n * p⌉₊` colours. -/
theorem exists_rUniqueColoring_of_degreeConcentration {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let ε : ℝ := (1 - θ) / 4
    ∃ D ≥ (2 : ℝ), ∃ K ≥ (2 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ (p : unitInterval) (r : ℝ),
      K * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) →
      0 ≤ r → r ≤ θ * (n : ℝ) * (p : ℝ) →
      ∀ G ∈ degreeConcentrationEvent n p ε,
        rUniqueChromaticNumber G r ≤ ⌈D * (n : ℝ) * (p : ℝ)⌉₊ := by
  dsimp only
  set ε : ℝ := (1 - θ) / 4
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    linarith
  let D : ℝ := 3 * Real.exp (12 / ε) + 4
  have hD_ge2 : (2 : ℝ) ≤ D := by
    dsimp only [D]
    linarith [Real.exp_pos (12 / ε)]
  let K : ℝ := max 4 ((2 : ℝ) / ε)
  have hK_ge2 : (2 : ℝ) ≤ K := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨D, hD_ge2, K, hK_ge2, fun n hn p r hnp hr0 hr_up G hG ↦ ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hlog_half : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : Real.exp (1 / 2 : ℝ) < 2 :=
      lt_of_le_of_lt exp_half_le_sixteen_ninths_local (by norm_num)
    exact Real.exp_lt_exp.mp (by
      rw [Real.exp_log hn_pos]
      exact hexp.trans_le h2le)
  have hnp_ge2 : 2 ≤ (n : ℝ) * (p : ℝ) := by
    have hK4 : (4 : ℝ) ≤ K := le_max_left _ _
    nlinarith
  set q : ℕ := ⌈D * (n : ℝ) * (p : ℝ)⌉₊
  have hq_ge : D * (n : ℝ) * (p : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hq1 : 1 ≤ q := Nat.ceil_pos.mpr (by nlinarith)
  have hnz : NeZero q := ⟨by omega⟩
  have hv_prob : ∀ v : Fin n,
      (uniformColoringMeasure (Fin n) q).real
        {f : Fin n → Fin q | (uniqueColorCount (closedNeighborSet G v) f : ℝ) < r} <
          1 / (n : ℝ) := by
    intro v
    rcases le_or_gt r 0 with hr_le0 | hr_pos
    · have hr_eq0 : r = 0 := le_antisymm hr_le0 hr0
      have hempty : {f : Fin n → Fin q |
          (uniqueColorCount (closedNeighborSet G v) f : ℝ) < r} = ∅ := by
        ext f
        simp [hr_eq0]
      rw [hempty, measureReal_empty]
      exact one_div_pos.mpr hn_pos
    · let S_v : Finset (Fin n) := (closedNeighborSet G v).toFinset
      have hS_coe : (S_v : Set (Fin n)) = closedNeighborSet G v := Set.coe_toFinset _
      set m : ℕ := #S_v
      have hm_eq : m = (G.neighborSet v).ncard + 1 := by
        dsimp only [m]
        rw [← Set.ncard_coe_finset S_v, hS_coe, closedNeighborSet_ncard]
      obtain ⟨hd_lo, hd_hi⟩ := hG v
      have hε_lt1 : ε < 1 / 4 := by
        dsimp only [ε]
        linarith [hθ0]
      have hm_lo : (1 - ε) * (n : ℝ) * (p : ℝ) + 1 ≤ (m : ℝ) := by
        rw [hm_eq]
        push_cast
        linarith
      have hm_hi : (m : ℝ) ≤ 3 * ((n : ℝ) * (p : ℝ)) := by
        rw [hm_eq]
        push_cast
        nlinarith
      set b : ℕ := ⌈r⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈r⌉₊ := Nat.ceil_pos.mpr hr_pos
      have hb_lt_r_iff : ∀ u_c : ℕ, (u_c : ℝ) < r → u_c ≤ b := by
        intro u_c hlt
        have hlt_ceil : u_c < ⌈r⌉₊ := Nat.lt_ceil.mpr hlt
        omega
      have hb_le_r : (b : ℝ) ≤ r := by
        have hlt1 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr_pos.le
        have hb_cast : (b : ℝ) = (⌈r⌉₊ : ℝ) - 1 := by
          dsimp only [b]
          exact_mod_cast Nat.cast_sub (R := ℝ) hceil_pos
        linarith
      have hb_le_m : b ≤ m := by
        have hbr : (b : ℝ) ≤ (m : ℝ) := by
          have hθ_eq : θ = 1 - 4 * ε := by
            dsimp only [ε]
            ring
          nlinarith [hr_up]
        exact_mod_cast hbr
      have hmq : m ≤ 2 * q := by
        have hreal : (m : ℝ) ≤ 2 * (q : ℝ) := by nlinarith [hq_ge, hD_ge2]
        exact_mod_cast hreal
      have hsub_bad : {f : Fin n → Fin q |
          (uniqueColorCount (closedNeighborSet G v) f : ℝ) < r} ⊆
          badColoringSet (S_v : Set (Fin n)) b q := by
        intro f hf
        simp only [Set.mem_ofPred_eq, mem_badColoringSet, hS_coe] at hf ⊢
        exact hb_lt_r_iff _ hf
      have hprob_b := bad_uniqueColorCount_prob_le S_v hb_le_m hq1 hmq
      have hratio_le : (m : ℝ) / (2 * (q : ℝ)) ≤ Real.exp (-(12 / ε)) := by
        have h2q : 3 * Real.exp (12 / ε) * ((n : ℝ) * (p : ℝ)) ≤ 2 * (q : ℝ) := by
          have hDe : 3 * Real.exp (12 / ε) ≤ D := by
            dsimp only [D]
            linarith
          nlinarith [hq_ge, Real.exp_pos (12 / ε)]
        have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
        have hdiv : (m : ℝ) / (2 * (q : ℝ)) ≤ 1 / Real.exp (12 / ε) := by
          rw [div_le_div_iff₀ hq_pos (Real.exp_pos _)]
          nlinarith [hm_hi, Real.exp_pos (12 / ε)]
        rwa [one_div, ← Real.exp_neg] at hdiv
      set E_exp : ℕ := m - b - (m - b) / 2
      have hE_ge : ε * ((n : ℝ) * (p : ℝ)) ≤ (E_exp : ℝ) := by
        have h2E : m - b ≤ 2 * E_exp := by
          dsimp only [E_exp]
          omega
        have hmb_real : 3 * ε * ((n : ℝ) * (p : ℝ)) ≤ ((m - b : ℕ) : ℝ) := by
          have hcast : ((m - b : ℕ) : ℝ) = (m : ℝ) - (b : ℝ) := by
            simpa using Nat.cast_sub (R := ℝ) hb_le_m
          have hθ_eq : θ = 1 - 4 * ε := by
            dsimp only [ε]
            ring
          rw [hcast]
          nlinarith [hm_lo, hb_le_r, hr_up]
        have h2E_real : ((m - b : ℕ) : ℝ) ≤ 2 * (E_exp : ℝ) := by exact_mod_cast h2E
        nlinarith
      have h6m_le : (6 : ℝ) ^ m ≤ Real.exp (9 * ((n : ℝ) * (p : ℝ))) := by
        have h6_exp3 : (6 : ℝ) ≤ Real.exp 3 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h8 : (8 : ℝ) ≤ Real.exp 3 := by
            calc
              (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
              _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
              _ = Real.exp (3 * 1) := (Real.exp_nat_mul 1 3).symm
              _ = Real.exp 3 := by ring_nf
          linarith
        calc
          (6 : ℝ) ^ m ≤ Real.exp 3 ^ m := pow_le_pow_left₀ (by norm_num) h6_exp3 m
          _ = Real.exp ((m : ℝ) * 3) := (Real.exp_nat_mul 3 m).symm
          _ ≤ Real.exp (9 * ((n : ℝ) * (p : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith [hm_hi])
      have hexp_E_le : Real.exp (-(12 / ε)) ^ E_exp ≤
          Real.exp (-12 * ((n : ℝ) * (p : ℝ))) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hE_ge (by positivity : 0 ≤ 12 / ε)
        have hsimp : ε * ((n : ℝ) * (p : ℝ)) * (12 / ε) = 12 * ((n : ℝ) * (p : ℝ)) := by
          field_simp [hε_pos.ne']
        linarith
      have hexp_lt : Real.exp (-3 * ((n : ℝ) * (p : ℝ))) < 1 / (n : ℝ) := by
        have hK4 : (4 : ℝ) ≤ K := le_max_left _ _
        have h4log : 4 * Real.log (n : ℝ) ≤ K * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hK4 (by linarith [hlog_half])
        have hnp_gt_log : 2 * Real.log (n : ℝ) < (n : ℝ) * (p : ℝ) := by
          linarith [hnp, hlog_half]
        have h1_n : 1 / (n : ℝ) = Real.exp (-Real.log (n : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
        rw [h1_n]
        exact Real.exp_lt_exp.mpr (by linarith [hlog_half])
      calc
        (uniformColoringMeasure (Fin n) q).real
            {f : Fin n → Fin q | (uniqueColorCount (closedNeighborSet G v) f : ℝ) < r}
          ≤ (uniformColoringMeasure (Fin n) q).real
              (badColoringSet (S_v : Set (Fin n)) b q) := measureReal_mono hsub_bad
        _ ≤ (6 : ℝ) ^ m * ((m : ℝ) / (2 * (q : ℝ))) ^ E_exp := hprob_b
        _ ≤ (6 : ℝ) ^ m * Real.exp (-(12 / ε)) ^ E_exp :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_le E_exp)
              (by positivity)
        _ ≤ Real.exp (9 * ((n : ℝ) * (p : ℝ))) * Real.exp (-12 * ((n : ℝ) * (p : ℝ))) :=
            mul_le_mul h6m_le hexp_E_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-3 * ((n : ℝ) * (p : ℝ))) := by
            rw [← Real.exp_add]
            ring_nf
        _ < 1 / (n : ℝ) := hexp_lt
  have hunion_lt1 : (uniformColoringMeasure (Fin n) q).real
      (⋃ v : Fin n, {f : Fin n → Fin q |
        (uniqueColorCount (closedNeighborSet G v) f : ℝ) < r}) < 1 := by
    calc
      (uniformColoringMeasure (Fin n) q).real (⋃ v : Fin n, _)
        ≤ ∑ v : Fin n, (uniformColoringMeasure (Fin n) q).real _ :=
          measureReal_iUnion_fintype_le _
      _ < ∑ _v : Fin n, (1 / (n : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            fun v _ ↦ hv_prob v
      _ = (n : ℝ) * (1 / (n : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hn_pos.ne'
  have hex_good : ∃ f : Fin n → Fin q, IsRUniqueColoring G r f := by
    by_contra hnone
    push Not at hnone
    have huniv : (⋃ v : Fin n, {f : Fin n → Fin q |
        (uniqueColorCount (closedNeighborSet G v) f : ℝ) < r}) = Set.univ := by
      ext f
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra hall
      push Not at hall
      exact hnone f fun v ↦ (min_le_left _ _).trans (hall v)
    rw [huniv, probReal_univ] at hunion_lt1
    exact lt_irrefl 1 hunion_lt1
  obtain ⟨f, hf⟩ := hex_good
  exact rUniqueChromaticNumber_le_of_coloring hq1 hf

end ProbabilisticMethod

/-! ### 2. Main Linearity Bounds and Non-Vacuity -/

section MainResults

/-- General `r`-unique colouring bounds in `G(n, p)` (`\label{thm_a}`,
`con_col24.tex:411-415`): for every `γ > 0` and `0 < θ < 1`, there exist positive constants
`M₀ = M₀(γ, θ)` and `D₀ = D₀(γ, θ)` such that whenever `n ≥ 2`, `p ≥ M₀ * log n / n`, and
`1 ≤ r ≤ θ * n * p`,
`ℙ(r ≤ χ_{U,r}(G) ≤ D₀ max(r, log n)) ≥ 1 - 1 / n ^ γ`. -/
theorem rUniqueChromaticNumber_bounds {γ θ : ℝ} (hγ : 0 < γ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ M₀ > 0, ∃ D₀ > 0, ∀ (n : ℕ), 2 ≤ n → ∀ (p : unitInterval) (r : ℝ),
      M₀ * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) →
      1 ≤ r → r ≤ θ * (n : ℝ) * (p : ℝ) →
      1 - 1 / (n : ℝ) ^ γ ≤
        G(Fin n, p).real {G | r ≤ (rUniqueChromaticNumber G r : ℝ) ∧
          (rUniqueChromaticNumber G r : ℝ) ≤ D₀ * max r (Real.log (n : ℝ))} := by
  let ε : ℝ := (1 - θ) / 4
  have hε0 : 0 < ε := by
    dsimp only [ε]
    linarith
  obtain ⟨M₁, hM₁_pos, D₁, hD₁_pos, hpart⟩ := prob_partitionColoring_rUnique_ge hγ
  obtain ⟨M_deg, hMdeg_pos, hdeg⟩ := prob_degreeConcentrationEvent_ge (γ := γ + 1)
    (by linarith) hε0
  obtain ⟨D_prob, hDprob_ge2, K_prob, hKprob_ge2, hprob_method⟩ :=
    exists_rUniqueColoring_of_degreeConcentration hθ0 hθ1
  let M₀ : ℝ := max M₁ (max M_deg K_prob)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hM₁_pos (le_max_left _ _)
  let D₀ : ℝ := max D₁ (160 * D_prob + 160)
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le hD₁_pos (le_max_left _ _)
  refine ⟨M₀, hM₀_pos, D₀, hD₀_pos, fun n hn p r hp hr1 hr_up ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnp_ge : M₀ * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hp hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hm
  have hp_deg : M_deg * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) := by
    have hle : M_deg ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hlog_pos.le) hn_pos.le).trans hp
  have hdeg_prob := hdeg n hn p hp_deg
  have hhalf_gamma : 1 / (n : ℝ) ^ (γ + 1) ≤ 1 / (2 * (n : ℝ) ^ γ) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    exact one_div_le_one_div_of_le (by positivity)
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h2le (Real.rpow_nonneg hn_pos.le γ))
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlow_on_deg : ∀ G ∈ degreeConcentrationEvent n p ε,
      r ≤ (rUniqueChromaticNumber G r : ℝ) := by
    intro G hG
    have hv0 := (hG ⟨0, by omega⟩).1
    have hθ_le : θ ≤ 1 - ε := by
      dsimp only [ε]
      linarith
    have hr_le_deg : r ≤ (((G.neighborSet ⟨0, by omega⟩).ncard + 1 : ℕ) : ℝ) := by
      push_cast
      have h1 : θ * (n : ℝ) * (p : ℝ) ≤ (1 - ε) * (n : ℝ) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hθ_le hn_pos.le) (unitInterval.nonneg p)
      linarith
    exact le_rUniqueChromaticNumber_of_exists_degree_ge hr_le_deg
  rcases le_or_gt r ((n : ℝ) * (p : ℝ) / 160) with hr_small | hr_large
  · have hp_part : M₁ * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) := by
      have hle : M₁ ≤ M₀ := le_max_left _ _
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle hlog_pos.le) hn_pos.le).trans hp
    have hpart_prob := hpart n hn p r hp_part hr1 hr_small
    let E₁ : Set (SimpleGraph (Fin n)) := degreeConcentrationEvent n p ε
    let E₂ : Set (SimpleGraph (Fin n)) :=
      {G | (rUniqueChromaticNumber G r : ℝ) ≤ D₁ * max r (Real.log (n : ℝ))}
    have hinter_sub : E₁ ∩ E₂ ⊆
        {G | r ≤ (rUniqueChromaticNumber G r : ℝ) ∧
          (rUniqueChromaticNumber G r : ℝ) ≤ D₀ * max r (Real.log (n : ℝ))} := by
      rintro G ⟨hG1, hG2⟩
      have hD1_le : D₁ ≤ D₀ := le_max_left _ _
      have hmax_nn : 0 ≤ max r (Real.log (n : ℝ)) := by
        linarith [le_max_right r (Real.log (n : ℝ))]
      exact ⟨hlow_on_deg G hG1, hG2.trans (mul_le_mul_of_nonneg_right hD1_le hmax_nn)⟩
    have hcompl_inter : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
    have hc1 := probReal_compl_eq_one_sub (μ := G(Fin n, p)) (Set.toFinite E₁).measurableSet
    have hc2 := probReal_compl_eq_one_sub (μ := G(Fin n, p)) (Set.toFinite E₂).measurableSet
    have hc12 := probReal_compl_eq_one_sub
      (μ := G(Fin n, p)) (Set.toFinite (E₁ ∩ E₂)).measurableSet
    have hunion_le : G(Fin n, p).real (E₁ ∩ E₂)ᶜ ≤ 1 / (n : ℝ) ^ γ := by
      rw [hcompl_inter]
      calc
        G(Fin n, p).real (E₁ᶜ ∪ E₂ᶜ)
          ≤ G(Fin n, p).real E₁ᶜ + G(Fin n, p).real E₂ᶜ := measureReal_union_le _ _
        _ ≤ 1 / (n : ℝ) ^ (γ + 1) + 1 / (2 * (n : ℝ) ^ γ) := by linarith
        _ ≤ 1 / (2 * (n : ℝ) ^ γ) + 1 / (2 * (n : ℝ) ^ γ) := by linarith [hhalf_gamma]
        _ = 1 / (n : ℝ) ^ γ := by ring
    have hinter_ge : 1 - 1 / (n : ℝ) ^ γ ≤ G(Fin n, p).real (E₁ ∩ E₂) := by linarith
    exact hinter_ge.trans (measureReal_mono hinter_sub)
  · have hK_np : K_prob * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
      have hle : K_prob ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_right hle hlog_pos.le).trans hnp_ge
    have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have hsub_deg : degreeConcentrationEvent n p ε ⊆
        {G | r ≤ (rUniqueChromaticNumber G r : ℝ) ∧
          (rUniqueChromaticNumber G r : ℝ) ≤ D₀ * max r (Real.log (n : ℝ))} := by
      intro G hG
      have hup_nat := hprob_method n hn p r hK_np (by linarith) hr_up G hG
      have hceil_lt : (⌈D_prob * (n : ℝ) * (p : ℝ)⌉₊ : ℝ) ≤
          D_prob * (n : ℝ) * (p : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hmax_ge_r : r ≤ max r (Real.log (n : ℝ)) := le_max_left _ _
      have hD0_ge : 160 * D_prob + 160 ≤ D₀ := le_max_right _ _
      have hup_real : (rUniqueChromaticNumber G r : ℝ) ≤ D₀ * max r (Real.log (n : ℝ)) := by
        have h1 : (rUniqueChromaticNumber G r : ℝ) ≤ (⌈D_prob * (n : ℝ) * (p : ℝ)⌉₊ : ℝ) := by
          exact_mod_cast hup_nat
        have hnp_lt : (n : ℝ) * (p : ℝ) < 160 * r := by linarith
        nlinarith [hDprob_ge2]
      exact ⟨hlow_on_deg G hG, hup_real⟩
    have h1_le : 1 - 1 / (n : ℝ) ^ γ ≤ 1 - 1 / (n : ℝ) ^ (γ + 1) := by
      have hinv_nn : 0 ≤ 1 / (n : ℝ) ^ γ := by positivity
      have hhalf_le : 1 / (2 * (n : ℝ) ^ γ) ≤ 1 / (n : ℝ) ^ γ := by
        have heq : 1 / (2 * (n : ℝ) ^ γ) = (1 / 2 : ℝ) * (1 / (n : ℝ) ^ γ) := by ring
        linarith
      linarith [hhalf_gamma]
    exact (h1_le.trans hdeg_prob).trans (measureReal_mono hsub_deg)

/-- Partial `η`-injective colouring linearity theorem (`\label{cor_one}`,
`con_col24.tex:398-403`): for every `γ > 0` and `0 < η < 1`, there exist positive constants
`M = M(γ, η)` and `D = D(γ, η)` such that whenever `n ≥ 2` and `p ≥ M * log n / n`,
`ℙ(η * n * p / 2 ≤ χ_{i,η}(G) ≤ D * n * p) ≥ 1 - 1 / n ^ γ`. -/
theorem etaInjectiveChromaticNumber_bounds {γ η : ℝ} (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ M > 0, ∃ D > 0, ∀ (n : ℕ), 2 ≤ n → ∀ p : unitInterval,
      M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) →
      1 - 1 / (n : ℝ) ^ γ ≤
        G(Fin n, p).real {G | η * (n : ℝ) * (p : ℝ) / 2 ≤ (etaInjectiveChromaticNumber G η : ℝ) ∧
          (etaInjectiveChromaticNumber G η : ℝ) ≤ D * (n : ℝ) * (p : ℝ)} := by
  let ε : ℝ := min (1 / 4) ((1 - η) / (4 * (1 + η)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_gap : ε ≤ (1 - η) / (4 * (1 + η)) := min_le_right _ _
  let θ : ℝ := (η * (1 + ε) + 1) / 2
  have hθ0 : 0 < θ := by
    dsimp only [θ]
    positivity
  have hη_eps_lt1 : η * (1 + ε) < 1 := by
    have hmul := mul_le_mul_of_nonneg_left hε_gap (by positivity : 0 ≤ 4 * (1 + η))
    have hsimp : 4 * (1 + η) * ((1 - η) / (4 * (1 + η))) = 1 - η := by
      field_simp [show (4 * (1 + η) : ℝ) ≠ 0 by positivity]
    rw [hsimp] at hmul
    nlinarith
  have hθ1 : θ < 1 := by
    dsimp only [θ]
    linarith
  have hgap_pos : 0 < θ - η * (1 + ε) := by
    dsimp only [θ]
    linarith
  obtain ⟨M₀, hM₀_pos, D₀, hD₀_pos, hr_bounds⟩ :=
    rUniqueChromaticNumber_bounds (γ := γ + 1) (θ := θ) (by linarith) hθ0 hθ1
  obtain ⟨M_deg, hMdeg_pos, hdeg⟩ :=
    prob_degreeConcentrationEvent_ge (γ := γ + 1) (ε := ε) (by linarith) hε0
  let M : ℝ := max (max M₀ M_deg) (max (2 / θ) (4 / (θ - η * (1 + ε))))
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos ((le_max_left _ _).trans (le_max_left _ _))
  let D : ℝ := D₀ * θ
  have hD_pos : 0 < D := mul_pos hD₀_pos hθ0
  refine ⟨M, hM_pos, D, hD_pos, fun n hn p hp ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_half : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : Real.exp (1 / 2 : ℝ) < 2 :=
      lt_of_le_of_lt exp_half_le_sixteen_ninths_local (by norm_num)
    exact Real.exp_lt_exp.mp (by
      rw [Real.exp_log hn_pos]
      exact hexp.trans_le h2le)
  have hnp_ge : M * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hp hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hm
  set r : ℝ := θ * (n : ℝ) * (p : ℝ)
  have hr_ge_log : Real.log (n : ℝ) ≤ r := by
    have hMθ : 2 / θ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : (2 / θ) * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) :=
      (mul_le_mul_of_nonneg_right hMθ hlog_pos.le).trans hnp_ge
    have hmul := mul_le_mul_of_nonneg_left h1 hθ0.le
    have hsimp : θ * ((2 / θ) * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) := by
      field_simp [hθ0.ne']
    dsimp only [r]
    linarith
  have hr_ge1 : 1 ≤ r := by
    have hMθ : 2 / θ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : (2 / θ) * (1 / 2) ≤ M * Real.log (n : ℝ) :=
      mul_le_mul hMθ hlog_half.le (by norm_num) hM_pos.le
    have hmul := mul_le_mul_of_nonneg_left (h1.trans hnp_ge) hθ0.le
    have hsimp : θ * ((2 / θ) * (1 / 2)) = 1 := by field_simp [hθ0.ne']
    dsimp only [r]
    linarith
  have hgap_np_ge1 : 1 ≤ (θ - η * (1 + ε)) * ((n : ℝ) * (p : ℝ)) := by
    have hMg : 4 / (θ - η * (1 + ε)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : (4 / (θ - η * (1 + ε))) * (1 / 2) ≤ (n : ℝ) * (p : ℝ) :=
      (mul_le_mul hMg hlog_half.le (by norm_num) hM_pos.le).trans hnp_ge
    have hmul := mul_le_mul_of_nonneg_left h1 hgap_pos.le
    have hsimp : (θ - η * (1 + ε)) * ((4 / (θ - η * (1 + ε))) * (1 / 2)) = 2 := by
      field_simp [hgap_pos.ne']
      ring
    linarith
  have hp_M0 : M₀ * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) := by
    have hle : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hlog_pos.le) hn_pos.le).trans hp
  have hp_deg : M_deg * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) := by
    have hle : M_deg ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hlog_pos.le) hn_pos.le).trans hp
  let E_theta : Set (SimpleGraph (Fin n)) :=
    {G | r ≤ (rUniqueChromaticNumber G r : ℝ) ∧
      (rUniqueChromaticNumber G r : ℝ) ≤ D₀ * max r (Real.log (n : ℝ))}
  let E_deg : Set (SimpleGraph (Fin n)) := degreeConcentrationEvent n p ε
  have hP_theta := hr_bounds n hn p r hp_M0 hr_ge1 le_rfl
  have hP_deg := hdeg n hn p hp_deg
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hinter_sub : E_deg ∩ E_theta ⊆
      {G | η * (n : ℝ) * (p : ℝ) / 2 ≤ (etaInjectiveChromaticNumber G η : ℝ) ∧
        (etaInjectiveChromaticNumber G η : ℝ) ≤ D * (n : ℝ) * (p : ℝ)} := by
    rintro G ⟨hGd, _hGr_lo, hGr_hi⟩
    have hlow : η * (n : ℝ) * (p : ℝ) / 2 ≤ (etaInjectiveChromaticNumber G η : ℝ) := by
      have hd0 := (hGd ⟨0, by omega⟩).1
      have hdet := mul_neighborSet_ncard_le_etaInjectiveChromaticNumber G hη1.le ⟨0, by omega⟩
      have h1ε_half : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
      have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
      have hηnp_nn : 0 ≤ η * ((n : ℝ) * (p : ℝ)) := by positivity
      calc
        η * (n : ℝ) * (p : ℝ) / 2
          = (1 / 2 : ℝ) * (η * ((n : ℝ) * (p : ℝ))) := by ring
        _ ≤ (1 - ε) * (η * ((n : ℝ) * (p : ℝ))) :=
            mul_le_mul_of_nonneg_right h1ε_half hηnp_nn
        _ = η * ((1 - ε) * (n : ℝ) * (p : ℝ)) := by ring
        _ ≤ η * ((G.neighborSet ⟨0, by omega⟩).ncard : ℝ) :=
            mul_le_mul_of_nonneg_left hd0 hη0.le
        _ ≤ (etaInjectiveChromaticNumber G η : ℝ) := hdet
    obtain ⟨hk_pos, _, f, hf⟩ := rUniqueChromaticNumber_spec G r
    have hf_eta : IsEtaInjectiveColoring G η f := by
      intro u
      obtain ⟨_hdu_lo, hdu_hi⟩ := hGd u
      have hstep := uniqueColorCount_closedNeighborSet_le_succ G u f
      have hru := hf u
      rcases le_or_gt r (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) with hr_le_d | hd_lt_r
      · have hmin : min r (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) = r := min_eq_left hr_le_d
        rw [hmin] at hru
        have hstep_r : (uniqueColorCount (closedNeighborSet G u) f : ℝ) ≤
            (uniqueColorCount (G.neighborSet u) f : ℝ) + 1 := by exact_mod_cast hstep
        have htarget : η * ((G.neighborSet u).ncard : ℝ) ≤ r - 1 := by
          have h1 : η * ((G.neighborSet u).ncard : ℝ) ≤ η * ((1 + ε) * (n : ℝ) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hdu_hi hη0.le
          dsimp only [r]
          linarith [hgap_np_ge1]
        linarith
      · have hmin : min r (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) =
            (((G.neighborSet u).ncard + 1 : ℕ) : ℝ) := min_eq_right hd_lt_r.le
        rw [hmin] at hru
        have hstep_r : (uniqueColorCount (closedNeighborSet G u) f : ℝ) ≤
            (uniqueColorCount (G.neighborSet u) f : ℝ) + 1 := by exact_mod_cast hstep
        push_cast at hru
        have hfull : ((G.neighborSet u).ncard : ℝ) ≤
            (uniqueColorCount (G.neighborSet u) f : ℝ) := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.neighborSet u).ncard]
    have hchi_le_r : etaInjectiveChromaticNumber G η ≤ rUniqueChromaticNumber G r :=
      etaInjectiveChromaticNumber_le_of_coloring hk_pos hf_eta
    have hmax_eq : max r (Real.log (n : ℝ)) = r := max_eq_left hr_ge_log
    have hhi : (etaInjectiveChromaticNumber G η : ℝ) ≤ D * (n : ℝ) * (p : ℝ) := by
      calc
        (etaInjectiveChromaticNumber G η : ℝ)
          ≤ (rUniqueChromaticNumber G r : ℝ) := Nat.cast_le.mpr hchi_le_r
        _ ≤ D₀ * max r (Real.log (n : ℝ)) := hGr_hi
        _ = D * (n : ℝ) * (p : ℝ) := by
            rw [hmax_eq]
            dsimp only [D, r]
            ring
    exact ⟨hlow, hhi⟩
  have h2_gamma : 2 / (n : ℝ) ^ (γ + 1) ≤ 1 / (n : ℝ) ^ γ := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hg_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
    rw [Real.rpow_add hn_pos, Real.rpow_one, div_le_div_iff₀ (mul_pos hg_pos hn_pos) hg_pos]
    nlinarith
  have hc1 := probReal_compl_eq_one_sub (μ := G(Fin n, p)) (Set.toFinite E_deg).measurableSet
  have hc2 := probReal_compl_eq_one_sub (μ := G(Fin n, p)) (Set.toFinite E_theta).measurableSet
  have hc12 := probReal_compl_eq_one_sub
    (μ := G(Fin n, p)) (Set.toFinite (E_deg ∩ E_theta)).measurableSet
  have hunion_le : G(Fin n, p).real (E_deg ∩ E_theta)ᶜ ≤ 1 / (n : ℝ) ^ γ := by
    rw [Set.compl_inter]
    calc
      G(Fin n, p).real (E_degᶜ ∪ E_thetaᶜ)
        ≤ G(Fin n, p).real E_degᶜ + G(Fin n, p).real E_thetaᶜ := measureReal_union_le _ _
      _ ≤ 1 / (n : ℝ) ^ (γ + 1) + 1 / (n : ℝ) ^ (γ + 1) := by linarith
      _ = 2 / (n : ℝ) ^ (γ + 1) := by ring
      _ ≤ 1 / (n : ℝ) ^ γ := h2_gamma
  have hinter_ge : 1 - 1 / (n : ℝ) ^ γ ≤ G(Fin n, p).real (E_deg ∩ E_theta) := by linarith
  exact hinter_ge.trans (measureReal_mono hinter_sub)

private lemma exists_large_n_log_div_le (M : ℝ) (hM : 0 < M) {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 16 ≤ n ∧ M * Real.log (n : ℝ) / (n : ℝ) ≤ c := by
  let B : ℝ := 4 * (M / c) + 8
  have hB_ge8 : 8 ≤ B := by
    dsimp only [B]
    linarith [div_pos hM hc]
  let n : ℕ := ⌈Real.exp B⌉₊
  have hn_ge_sq : B ^ 2 / 4 ≤ (n : ℝ) := by
    have hhalf : 1 + B / 2 ≤ Real.exp (B / 2) := by linarith [Real.add_one_le_exp (B / 2)]
    have hsq : (1 + B / 2) ^ 2 ≤ Real.exp B := by
      calc
        (1 + B / 2) ^ 2 ≤ Real.exp (B / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
        _ = Real.exp (2 * (B / 2)) := (Real.exp_nat_mul (B / 2) 2).symm
        _ = Real.exp B := by ring_nf
    have hb2 : B ^ 2 / 4 ≤ (1 + B / 2) ^ 2 := by nlinarith
    exact (hb2.trans hsq).trans (Nat.le_ceil _)
  have hn_ge16 : 16 ≤ n := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log (n : ℝ) ≤ B + 1 := by
    have hn_lt : (n : ℝ) < Real.exp B + 1 := Nat.ceil_lt_add_one (Real.exp_pos B).le
    have hexp_succ : Real.exp B + 1 ≤ Real.exp (B + 1) := by
      have hadd : Real.exp (B + 1) = Real.exp B * Real.exp 1 := Real.exp_add B 1
      have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1B : 1 ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
      nlinarith
    exact (Real.log_le_iff_le_exp hn_pos).mpr (hn_lt.le.trans hexp_succ)
  refine ⟨n, hn_ge16, ?_⟩
  rw [div_le_iff₀ hn_pos]
  have hMc : M * (B + 1) ≤ c * (B ^ 2 / 4) := by
    have hB_eq : 4 * (M / c) = B - 8 := by
      dsimp only [B]
      ring
    have h4M : 4 * M = c * (B - 8) := by
      have hm : c * (4 * (M / c)) = c * (B - 8) := congrArg (c * ·) hB_eq
      have hlhs : c * (4 * (M / c)) = 4 * M := by
        field_simp [hc.ne']
      linarith
    nlinarith
  exact (mul_le_mul_of_nonneg_left hlog_le hM.le).trans
    (hMc.trans (mul_le_mul_of_nonneg_left hn_ge_sq hc.le))

/-- Concrete intended-domain non-vacuity witness for `rUniqueChromaticNumber_bounds`: at `γ =
1`, `θ = 1 / 2`, `p = 1 / 2`, and `r = n / 4 ≥ 4`, the event
`r ≤ χ_{U,r}(G) ≤ D₀ max(r, log n)` holds with probability at least `1 / 2 > 0`. -/
theorem exists_rUniqueChromaticNumber_bounds_witness :
    ∃ M₀ > 0, ∃ D₀ > 0, ∃ (n : ℕ) (p : unitInterval) (r : ℝ),
      2 ≤ n ∧ (p : ℝ) = 1 / 2 ∧
      M₀ * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) ∧
      1 ≤ r ∧ r ≤ (1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) ∧
      (1 / 2 : ℝ) ≤ G(Fin n, p).real {G | r ≤ (rUniqueChromaticNumber G r : ℝ) ∧
        (rUniqueChromaticNumber G r : ℝ) ≤ D₀ * max r (Real.log (n : ℝ))} := by
  obtain ⟨M₀, hM₀, D₀, hD₀, hb⟩ :=
    rUniqueChromaticNumber_bounds (γ := 1) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n, hn16, hMlog⟩ := exists_large_n_log_div_le M₀ hM₀ (c := 1 / 2) (by norm_num)
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let r : ℝ := (n : ℝ) / 4
  have hn2 : 2 ≤ n := by omega
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    linarith
  have hr_up : r ≤ (1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) := by
    change (n : ℝ) / 4 ≤ (1 / 2 : ℝ) * (n : ℝ) * (1 / 2 : ℝ)
    linarith
  have hprob := hb n hn2 p r hMlog hr1 hr_up
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hinv : 1 / (n : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact ⟨M₀, hM₀, D₀, hD₀, n, p, r, hn2, rfl, hMlog, hr1, hr_up, hhalf.trans hprob⟩

/-- Concrete intended-domain non-vacuity witness for `etaInjectiveChromaticNumber_bounds`: at `γ
= 1`, `η = 1 / 2`, and `p = 1 / 2`, the linearity event
`η n p / 2 ≤ χ_{i,η}(G) ≤ D n p` holds with probability at least `1 / 2 > 0`. -/
theorem exists_etaInjectiveChromaticNumber_bounds_witness :
    ∃ M > 0, ∃ D > 0, ∃ (n : ℕ) (p : unitInterval),
      2 ≤ n ∧ (p : ℝ) = 1 / 2 ∧
      M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) ∧
      (1 / 2 : ℝ) ≤ G(Fin n, p).real
        {G | (1 / 2 : ℝ) * (n : ℝ) * (p : ℝ) / 2 ≤ (etaInjectiveChromaticNumber G (1 / 2) : ℝ) ∧
          (etaInjectiveChromaticNumber G (1 / 2) : ℝ) ≤ D * (n : ℝ) * (p : ℝ)} := by
  obtain ⟨M, hM, D, hD, hb⟩ :=
    etaInjectiveChromaticNumber_bounds (γ := 1) (η := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n, hn16, hMlog⟩ := exists_large_n_log_div_le M hM (c := 1 / 2) (by norm_num)
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hn2 : 2 ≤ n := by omega
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hprob := hb n hn2 p hMlog
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hinv : 1 / (n : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact ⟨M, hM, D, hD, n, p, hn2, rfl, hMlog, hhalf.trans hprob⟩

end MainResults

end Papers.arxiv_2311_11733
