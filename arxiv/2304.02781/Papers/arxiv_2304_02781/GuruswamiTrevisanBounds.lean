module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.Defs
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guruswami–Trevisan Inapproximability of 1-in-E`k`HS

Self-contained, zero-axiom proof of Guruswami & Trevisan (2005, Lemma 13), cited in
`main.tex` (lines 184–187): for every `δ > 0`, there exists `k ≥ 2`
such that `GapOneInEKHS k (e⁻¹ + δ)` is NP-hard, and in particular `GapOneInEKHS k (1 / 2)` is
NP-hard for some `k ≥ 2`.

The proof composes `GapThreeSAT_npHard` (`CslibFrontier`), `padToExactThreeSAT`, `regularCSP`
(`RegularCSP.lean`), Khot's smooth parallel repetition (`SmoothLabelCover.lean`), and the
Guruswami–Trevisan `m`-coloring hypergraph reduction `smoothToOneInEKHS`.

## Main definitions

* `padToExactThreeSAT`: pads width-`≤ 3` CNF formulas to exact width `3` with gap loss `≤ 2`.
* `smoothToOneInEKHS`: executable reduction from a loopless regular `Graph Bool` CSP to
  `OneInEKHS` of exact clause width `6 ^ r`.

## Main results

* `guruswami_trevisan_one_in_ekhs_npHard`: `GapOneInEKHS k (Real.exp (-1) + δ)` is NP-hard.
* `exists_one_in_ekhs_half_npHard`: `GapOneInEKHS k (1 / 2)` is NP-hard for some `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Finset
open Turing.MultiTapeTM

/-! ### Part 1: Finite probability bounds for the `m`-coloring test -/

/-- The single-hit probability function `gtG m W = (W / m) * (1 - 1 / m) ^ (W - 1)`. -/
@[expose] noncomputable def gtG (m W : ℕ) : ℝ :=
  (W : ℝ) / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (W - 1)

/-- Peak bound: `(1 - 1 / m) ^ (m - 1) ≤ e⁻¹ + 1 / (m - 1)` for `m ≥ 2`. -/
theorem peak_le_inv_e {m : ℕ} (hm : 2 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ (m - 1) ≤ Real.exp (-1) + 1 / ((m : ℝ) - 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.2 hm
    linarith
  have hbase_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
    have : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by field_simp
    rw [this]
    positivity
  have hexp1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-1 / (m : ℝ)) := by
    have h := Real.add_one_le_exp (-1 / (m : ℝ))
    have heq : -1 / (m : ℝ) + 1 = 1 - 1 / (m : ℝ) := by ring
    linarith
  have hpow : (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) := by
    calc (1 - 1 / (m : ℝ)) ^ m
        ≤ (Real.exp (-1 / (m : ℝ))) ^ m := pow_le_pow_left₀ hbase_pos.le hexp1 m
      _ = Real.exp ((m : ℝ) * (-1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-1) := by congr 1; field_simp
  have hsplit : (1 - 1 / (m : ℝ)) ^ (m - 1) * (1 - 1 / (m : ℝ)) = (1 - 1 / (m : ℝ)) ^ m := by
    have h1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    rw [← pow_succ, h1]
  have he1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hdiv : (1 - 1 / (m : ℝ)) ^ (m - 1) ≤ Real.exp (-1) / (1 - 1 / (m : ℝ)) := by
    rw [le_div_iff₀ hbase_pos, hsplit]
    exact hpow
  have hsimp : Real.exp (-1) / (1 - 1 / (m : ℝ)) =
      Real.exp (-1) + Real.exp (-1) / ((m : ℝ) - 1) := by
    field_simp
    ring
  rw [hsimp] at hdiv
  have htail : Real.exp (-1) / ((m : ℝ) - 1) ≤ 1 / ((m : ℝ) - 1) := by gcongr
  linarith

/-- Step ratio of `gtG`: `gtG m (W + 1) ≥ gtG m W` when `1 ≤ W < m`, and `≤` when `W ≥ m`. -/
private theorem gtG_succ_sub {m W : ℕ} (hm : 2 ≤ m) (hW : 1 ≤ W) :
    gtG m (W + 1) - gtG m W =
      (1 - 1 / (m : ℝ)) ^ (W - 1) / ((m : ℝ) ^ 2) * ((m : ℝ) - 1 - (W : ℝ)) := by
  unfold gtG
  have hW1 : W + 1 - 1 = (W - 1) + 1 := by omega
  rw [hW1, pow_succ]
  have hmR : (m : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `gtG m W ≤ gtG m m = (1 - 1 / m) ^ (m - 1)` for every `W : ℕ` and `m ≥ 2`. -/
theorem gtG_le_peak {m : ℕ} (hm : 2 ≤ m) (W : ℕ) :
    gtG m W ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  have hpeak : gtG m m = (1 - 1 / (m : ℝ)) ^ (m - 1) := by
    unfold gtG
    have hmR : (m : ℝ) ≠ 0 := by positivity
    rw [div_self hmR, one_mul]
  rw [← hpeak]
  have hinc : ∀ k, 1 ≤ k → k < m → gtG m k ≤ gtG m (k + 1) := by
    intro k hk1 hkm
    have hsub := gtG_succ_sub hm hk1
    have hnn : 0 ≤ (1 - 1 / (m : ℝ)) ^ (k - 1) / ((m : ℝ) ^ 2) *
        ((m : ℝ) - 1 - (k : ℝ)) := by
      refine mul_nonneg (by positivity) ?_
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
      linarith
    linarith
  have hdec : ∀ k, m ≤ k → gtG m (k + 1) ≤ gtG m k := by
    intro k hmk
    have hsub := gtG_succ_sub hm (by omega : 1 ≤ k)
    have hnp : (1 - 1 / (m : ℝ)) ^ (k - 1) / ((m : ℝ) ^ 2) *
        ((m : ℝ) - 1 - (k : ℝ)) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      linarith
    linarith
  rcases Nat.eq_zero_or_pos W with rfl | hWpos
  · simp only [gtG, Nat.cast_zero, zero_div, zero_mul]
    positivity
  · rcases le_or_gt W m with hle | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have : ∀ d' k, 1 ≤ k → k + d' = m → gtG m k ≤ gtG m m := by
        intro d'
        induction d' with
        | zero => intro k _ hk; have hk' : k = m := by omega
                  rw [hk']
        | succ d' ih =>
          intro k hk1 hk
          exact (hinc k hk1 (by omega)).trans (ih (k + 1) (by omega) (by omega))
      exact this d W hWpos hd.symm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
      rw [hd]
      clear hd hgt hWpos
      induction d with
      | zero => simp
      | succ d ih =>
        have heq : m + (d + 1) = (m + d) + 1 := by omega
        rw [heq]
        exact (hdec (m + d) (by omega)).trans ih

/-- Heavy-tail bound: for `m ≥ 2`, `R ≥ 1`, `W ≥ R * m`,
`gtG m W ≤ Real.exp 1 * R * Real.exp (-R)`. -/
theorem gtG_heavy_le {m R W : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) (hW : R * m ≤ W) :
    gtG m W ≤ Real.exp 1 * (R : ℝ) * Real.exp (-(R : ℝ)) := by
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  have hmono : gtG m W ≤ gtG m (R * m) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hW
    clear hW
    induction d with
    | zero => simp
    | succ d ih =>
      have hsub := gtG_succ_sub hm (by nlinarith : 1 ≤ R * m + d)
      have hnp : (1 - 1 / (m : ℝ)) ^ (R * m + d - 1) / ((m : ℝ) ^ 2) *
          ((m : ℝ) - 1 - ((R * m + d : ℕ) : ℝ)) ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        have hRm : m ≤ R * m + d := by nlinarith
        have hRmR : (m : ℝ) ≤ ((R * m + d : ℕ) : ℝ) := by exact_mod_cast hRm
        linarith
      have heq : R * m + d + 1 = R * m + (d + 1) := by omega
      rw [heq] at hsub
      linarith
  refine hmono.trans ?_
  unfold gtG
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hcoeff : ((R * m : ℕ) : ℝ) / (m : ℝ) = (R : ℝ) := by
    push_cast
    field_simp
  rw [hcoeff]
  have hexp1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-1 / (m : ℝ)) := by
    have h := Real.add_one_le_exp (-1 / (m : ℝ))
    have heq : -1 / (m : ℝ) + 1 = 1 - 1 / (m : ℝ) := by ring
    linarith
  have hpow : (1 - 1 / (m : ℝ)) ^ (R * m - 1) ≤ Real.exp (1 - (R : ℝ)) := by
    calc (1 - 1 / (m : ℝ)) ^ (R * m - 1)
        ≤ (Real.exp (-1 / (m : ℝ))) ^ (R * m - 1) :=
          pow_le_pow_left₀ hbase_nn hexp1 _
      _ = Real.exp (((R * m - 1 : ℕ) : ℝ) * (-1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 - (R : ℝ)) := by
          apply Real.exp_le_exp.2
          have h1 : 1 ≤ R * m := by nlinarith
          rw [Nat.cast_sub h1]
          push_cast
          have hinv : 1 / (m : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)
          have hcalc : ((R : ℝ) * (m : ℝ) - 1) * (-1 / (m : ℝ)) = -(R : ℝ) + 1 / (m : ℝ) := by
            field_simp; ring
          rw [hcalc]
          linarith
  have hsplit : Real.exp (1 - (R : ℝ)) = Real.exp 1 * Real.exp (-(R : ℝ)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [hsplit] at hpow
  calc (R : ℝ) * (1 - 1 / (m : ℝ)) ^ (R * m - 1)
      ≤ (R : ℝ) * (Real.exp 1 * Real.exp (-(R : ℝ))) := by gcongr
    _ = Real.exp 1 * (R : ℝ) * Real.exp (-(R : ℝ)) := by ring

/-- For every `ε > 0`, there exists `R ≥ 1` with `(1 + e * R) * e^(-R) ≤ ε`. -/
theorem exists_heavy_exp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) ≤ ε := by
  obtain ⟨R, hR⟩ := exists_nat_gt ((4 * (1 + Real.exp 1)) / ε)
  refine ⟨max 1 R, le_max_left _ _, ?_⟩
  set N : ℕ := max 1 R
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 R)
  have hNR : (4 * (1 + Real.exp 1)) / ε < (N : ℝ) :=
    lt_of_lt_of_le hR (by exact_mod_cast le_max_right 1 R)
  have hexp_ge : ((N : ℝ) ^ 2) / 4 ≤ Real.exp (N : ℝ) := by
    have hhalf : 1 + (N : ℝ) / 2 ≤ Real.exp ((N : ℝ) / 2) := by
      simpa [add_comm] using Real.add_one_le_exp ((N : ℝ) / 2)
    have hsq : (1 + (N : ℝ) / 2) ^ 2 ≤ (Real.exp ((N : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have he2 : (Real.exp ((N : ℝ) / 2)) ^ 2 = Real.exp (N : ℝ) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [he2] at hsq
    nlinarith
  have h1 : Real.exp (-(N : ℝ)) ≤ 4 / ((N : ℝ) ^ 2) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have h2 : 1 + Real.exp 1 * (N : ℝ) ≤ (1 + Real.exp 1) * (N : ℝ) := by
    nlinarith
  calc (1 + Real.exp 1 * (N : ℝ)) * Real.exp (-(N : ℝ))
      ≤ ((1 + Real.exp 1) * (N : ℝ)) * (4 / ((N : ℝ) ^ 2)) := by
        gcongr
    _ = 4 * (1 + Real.exp 1) / (N : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).1 hNR
        linarith

/-- Exact cardinality of `{χ : γ → Fin m | (U.filter fun b => χ b = target b).card = 1}`
for any `U : Finset γ` and `target : γ → Fin m`. -/
theorem card_filter_eq_one {γ : Type*} [Fintype γ] [DecidableEq γ] {m : ℕ}
    (U : Finset γ) (target : γ → Fin m) :
    (Finset.univ.filter fun χ : γ → Fin m =>
      (U.filter fun b => χ b = target b).card = 1).card =
      U.card * (m - 1) ^ (U.card - 1) * m ^ (Fintype.card γ - U.card) := by
  classical
  have hsplit : (Finset.univ.filter fun χ : γ → Fin m =>
        (U.filter fun b => χ b = target b).card = 1) =
      U.biUnion fun b₀ =>
        Finset.univ.filter fun χ : γ → Fin m =>
          χ b₀ = target b₀ ∧ ∀ b ∈ U, b ≠ b₀ → χ b ≠ target b := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.card_eq_one]
    constructor
    · rintro ⟨b₀, hb₀⟩
      have hmem : b₀ ∈ U.filter fun b => χ b = target b := by rw [hb₀]; simp
      refine ⟨b₀, (Finset.mem_filter.1 hmem).1, (Finset.mem_filter.1 hmem).2,
        fun b hb hne hEq => ?_⟩
      have : b ∈ ({b₀} : Finset γ) := hb₀ ▸ Finset.mem_filter.2 ⟨hb, hEq⟩
      exact hne (Finset.mem_singleton.1 this)
    · rintro ⟨b₀, hb₀U, hEq, hrest⟩
      refine ⟨b₀, ?_⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hbU, hbEq⟩
        by_contra hne
        exact hrest b hbU hne hbEq
      · rintro rfl
        exact ⟨hb₀U, hEq⟩
  rw [hsplit, Finset.card_biUnion]
  · have hterm : ∀ b₀ ∈ U,
        (Finset.univ.filter fun χ : γ → Fin m =>
          χ b₀ = target b₀ ∧ ∀ b ∈ U, b ≠ b₀ → χ b ≠ target b).card =
        (m - 1) ^ (U.card - 1) * m ^ (Fintype.card γ - U.card) := by
      intro b₀ hb₀
      let S : γ → Finset (Fin m) := fun b =>
        if b = b₀ then {target b₀}
        else if b ∈ U then Finset.univ.erase (target b)
        else Finset.univ
      have heq : (Finset.univ.filter fun χ : γ → Fin m =>
            χ b₀ = target b₀ ∧ ∀ b ∈ U, b ≠ b₀ → χ b ≠ target b) =
          Fintype.piFinset S := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
        constructor
        · rintro ⟨h0, hrest⟩ b
          split_ifs with h1 h2
          · simpa [h1] using h0
          · exact Finset.mem_erase.2 ⟨hrest b h2 h1, Finset.mem_univ _⟩
          · exact Finset.mem_univ _
        · intro h
          refine ⟨by simpa using h b₀, fun b hb hne => ?_⟩
          have hb' := h b
          simp only [hne, ↓reduceIte, hb] at hb'
          exact (Finset.mem_erase.1 hb').1
      rw [heq, Fintype.card_piFinset]
      have hprod : (∏ b : γ, (S b).card) =
          (∏ b ∈ U.erase b₀, (m - 1)) * (∏ b ∈ Uᶜ, m) := by
        have hpart : (Finset.univ : Finset γ) = insert b₀ (U.erase b₀ ∪ Uᶜ) := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
            Finset.mem_compl, true_iff]
          tauto
        have hdisj1 : b₀ ∉ U.erase b₀ ∪ Uᶜ := by
          simp [hb₀]
        have hdisj2 : Disjoint (U.erase b₀) Uᶜ := by
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          exact (Finset.mem_compl.1 hb2) (Finset.mem_of_mem_erase hb1)
        rw [hpart, Finset.prod_insert hdisj1, Finset.prod_union hdisj2]
        have hs0 : (S b₀).card = 1 := by simp [S]
        rw [hs0, one_mul]
        congr 1
        · refine Finset.prod_congr rfl fun b hb => ?_
          have hne : b ≠ b₀ := (Finset.mem_erase.1 hb).1
          have hmem : b ∈ U := (Finset.mem_erase.1 hb).2
          simp [S, hne, hmem, Finset.card_erase_of_mem]
        · refine Finset.prod_congr rfl fun b hb => ?_
          have hnot : b ∉ U := Finset.mem_compl.1 hb
          have hne : b ≠ b₀ := fun h => hnot (h ▸ hb₀)
          simp [S, hne, hnot]
      rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem hb₀,
        Finset.card_compl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro χ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 b₁ (by assumption) hne h1.1

/-- **Disjoint-images bound**: when `sets : Fin m → Finset γ` are pairwise disjoint and every
`b ∈ sets j` has multiplicity `mult j b ≥ 1`, the fraction of colorings `χ : γ → Fin m` giving
total weight `1` is at most `e⁻¹ + 1 / (m - 1)`. -/
theorem disjoint_clause_prob_bound {γ : Type*} [Fintype γ] [DecidableEq γ] {m : ℕ} (hm : 2 ≤ m)
    (sets : Fin m → Finset γ) (mult : Fin m → γ → ℕ)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (sets j₁) (sets j₂))
    (hmult : ∀ j b, b ∈ sets j → 1 ≤ mult j b) :
    ((Finset.univ.filter fun χ : γ → Fin m =>
      (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 1).card : ℝ) /
      ((m : ℝ) ^ Fintype.card γ) ≤ Real.exp (-1) + 1 / ((m : ℝ) - 1) := by
  classical
  let U : Finset γ := Finset.univ.biUnion sets
  let target : γ → Fin m := fun b =>
    if h : ∃ j : Fin m, b ∈ sets j then h.choose else ⟨0, by omega⟩
  have htarget : ∀ j b, b ∈ sets j → target b = j := by
    intro j b hb
    have hex : ∃ j', b ∈ sets j' := ⟨j, hb⟩
    simp only [target, hex, ↓reduceDIte]
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ _ hne) hex.choose_spec hb
  have hsub : (Finset.univ.filter fun χ : γ → Fin m =>
        (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 1).card ≤
      (Finset.univ.filter fun χ : γ → Fin m =>
        (U.filter fun b => χ b = target b).card = 1).card := by
    refine Finset.card_le_card fun χ hχ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    have hsum_ge : (U.filter fun b => χ b = target b).card ≤
        ∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0 := by
      have h1 : (U.filter fun b => χ b = target b).card =
          ∑ b ∈ U, if χ b = target b then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [h1, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne)]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b hb => ?_
      rw [htarget j b hb]
      split_ifs with h
      · exact hmult j b hb
      · exact Nat.zero_le _
    have hle1 : (U.filter fun b => χ b = target b).card ≤ 1 := hχ ▸ hsum_ge
    have hne0 : (U.filter fun b => χ b = target b).card ≠ 0 := by
      intro h0
      have hemp : ∀ b ∈ U, χ b ≠ target b := by
        intro b hb heq
        have : b ∈ U.filter fun b => χ b = target b := Finset.mem_filter.2 ⟨hb, heq⟩
        rw [Finset.card_eq_zero.1 h0] at this
        exact Finset.notMem_empty _ this
      have hzero : (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b hb => ?_
        have hneq : χ b ≠ j := by
          rw [← htarget j b hb]
          exact hemp b (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hb⟩)
        simp [hneq]
      omega
    omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  calc ((Finset.univ.filter fun χ : γ → Fin m =>
          (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 1).card : ℝ) /
        ((m : ℝ) ^ Fintype.card γ)
      ≤ ((Finset.univ.filter fun χ : γ → Fin m =>
          (U.filter fun b => χ b = target b).card = 1).card : ℝ) /
        ((m : ℝ) ^ Fintype.card γ) := by gcongr
    _ = gtG m U.card := by
        rw [card_filter_eq_one]
        rcases Nat.eq_zero_or_pos U.card with h0 | hpos
        · simp [gtG, h0]
        · have hUle : U.card ≤ Fintype.card γ := Finset.card_le_univ U
          have hpow : (m : ℝ) ^ Fintype.card γ =
              (m : ℝ) * (m : ℝ) ^ (U.card - 1) * (m : ℝ) ^ (Fintype.card γ - U.card) := by
            rw [← pow_succ', ← pow_add]
            congr 1; omega
          have hsub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          unfold gtG
          rw [hpow]
          push_cast
          rw [hsub1]
          have h1sub : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by field_simp
          rw [h1sub, div_pow]
          field_simp
    _ ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := gtG_le_peak hm U.card
    _ ≤ Real.exp (-1) + 1 / ((m : ℝ) - 1) := peak_le_inv_e hm

/-- Auxiliary monotonicity for the heavy-case probability bound: whenever `V.card ≥ m - 1` and
every `b ∈ V` has `1 / m ≤ p b ≤ 1`,
`∏ b ∈ V, (1 - p b) ≤ ∑ b₀ ∈ V, p b₀ * ∏ b ∈ V.erase b₀, (1 - p b)`. -/
private theorem prod_one_sub_le_sum_erase {γ : Type*} [DecidableEq γ] {m : ℕ} (hm : 2 ≤ m)
    (V : Finset γ) (hV : m - 1 ≤ V.card) (p : γ → ℝ)
    (hp : ∀ b ∈ V, 1 / (m : ℝ) ≤ p b ∧ p b ≤ 1) :
    (∏ b ∈ V, (1 - p b)) ≤
      ∑ b₀ ∈ V, p b₀ * (∏ b ∈ V.erase b₀, (1 - p b)) := by
  by_cases hex : ∃ b₀ ∈ V, p b₀ = 1
  · obtain ⟨b₀, hb₀, hp1⟩ := hex
    have hzero : (∏ b ∈ V, (1 - p b)) = 0 :=
      Finset.prod_eq_zero hb₀ (by linarith)
    rw [hzero]
    refine Finset.sum_nonneg fun b hb => mul_nonneg ?_ (Finset.prod_nonneg fun x hx => ?_)
    · exact le_trans (by positivity) (hp b hb).1
    · linarith [(hp x (Finset.mem_of_mem_erase hx)).2]
  · push Not at hex
    have hpos : ∀ b ∈ V, 0 < 1 - p b := fun b hb =>
      sub_pos.2 (lt_of_le_of_ne (hp b hb).2 (hex b hb))
    have hPpos : 0 < ∏ b ∈ V, (1 - p b) := Finset.prod_pos hpos
    have hfac : (∑ b₀ ∈ V, p b₀ * (∏ b ∈ V.erase b₀, (1 - p b))) =
        (∏ b ∈ V, (1 - p b)) * ∑ b₀ ∈ V, p b₀ / (1 - p b₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₀ hb₀ => ?_
      rw [← Finset.mul_prod_erase V (fun b => 1 - p b) hb₀]
      have hne : 1 - p b₀ ≠ 0 := (hpos b₀ hb₀).ne'
      field_simp
    rw [hfac]
    have hsum_ge : 1 ≤ ∑ b₀ ∈ V, p b₀ / (1 - p b₀) := by
      have hterm : ∀ b₀ ∈ V, (1 : ℝ) / ((m : ℝ) - 1) ≤ p b₀ / (1 - p b₀) := by
        intro b₀ hb₀
        have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        rw [div_le_div_iff₀ hm1 (hpos b₀ hb₀)]
        have hlb := (hp b₀ hb₀).1
        have hmR : (0 : ℝ) < (m : ℝ) := by positivity
        have hkm : 1 ≤ (m : ℝ) * p b₀ := by
          have := (div_le_iff₀ hmR).1 hlb
          linarith
        linarith
      have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      calc (1 : ℝ) = ((m - 1 : ℕ) : ℝ) / ((m : ℝ) - 1) := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            have hm1 : (m : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith
            exact (div_self hm1).symm
        _ ≤ (V.card : ℝ) / ((m : ℝ) - 1) := by
            gcongr
        _ = ∑ _b₀ ∈ V, (1 : ℝ) / ((m : ℝ) - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ ∑ b₀ ∈ V, p b₀ / (1 - p b₀) := Finset.sum_le_sum hterm
    nlinarith

/-- Lowering every `p b ∈ [1 / m, 1]` to `1 / m` on `U` (`U.card ≥ m`) increases
`∑ b₀ ∈ U, p b₀ * ∏ b ∈ U.erase b₀, (1 - p b)`. -/
private theorem sum_erase_le_uniform {γ : Type*} [DecidableEq γ] {m : ℕ} (hm : 2 ≤ m)
    (U : Finset γ) (hU : m ≤ U.card) (p : γ → ℝ)
    (hp : ∀ b ∈ U, 1 / (m : ℝ) ≤ p b ∧ p b ≤ 1) :
    (∑ b₀ ∈ U, p b₀ * (∏ b ∈ U.erase b₀, (1 - p b))) ≤
      (U.card : ℝ) * (1 / (m : ℝ)) * (1 - 1 / (m : ℝ)) ^ (U.card - 1) := by
  classical
  have hstep : ∀ (S : Finset γ), S ⊆ U → ∀ (q : γ → ℝ),
      (∀ b ∈ U, 1 / (m : ℝ) ≤ q b ∧ q b ≤ 1) →
      (∀ b ∈ U, b ∉ S → q b = 1 / (m : ℝ)) →
      (∑ b₀ ∈ U, q b₀ * (∏ b ∈ U.erase b₀, (1 - q b))) ≤
        (U.card : ℝ) * (1 / (m : ℝ)) * (1 - 1 / (m : ℝ)) ^ (U.card - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ q _ hq
      have hcongr : ∀ b₀ ∈ U, q b₀ * (∏ b ∈ U.erase b₀, (1 - q b)) =
          (1 / (m : ℝ)) * (1 - 1 / (m : ℝ)) ^ (U.card - 1) := by
        intro b₀ hb₀
        rw [hq b₀ hb₀ (Finset.notMem_empty _)]
        congr 1
        have hprod : (∏ b ∈ U.erase b₀, (1 - q b)) = ∏ _b ∈ U.erase b₀, (1 - 1 / (m : ℝ)) :=
          Finset.prod_congr rfl fun b hb => by
            rw [hq b (Finset.mem_of_mem_erase hb) (Finset.notMem_empty _)]
        rw [hprod, Finset.prod_const, Finset.card_erase_of_mem hb₀]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      exact le_of_eq (by ring)
    | @insert a S haS ih =>
      intro hsub q hq hqout
      have haU : a ∈ U := hsub (Finset.mem_insert_self _ _)
      let q' : γ → ℝ := fun b => if b = a then 1 / (m : ℝ) else q b
      have hq' : ∀ b ∈ U, 1 / (m : ℝ) ≤ q' b ∧ q' b ≤ 1 := by
        intro b hb
        simp only [q']
        split_ifs
        · refine ⟨le_rfl, div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)⟩
        · exact hq b hb
      have hq'out : ∀ b ∈ U, b ∉ S → q' b = 1 / (m : ℝ) := by
        intro b hb hbS
        simp only [q']
        split_ifs with hba
        · rfl
        · exact hqout b hb (fun h => by
            rcases Finset.mem_insert.1 h with rfl | h' <;> contradiction)
      have hswap : (∑ b₀ ∈ U, q b₀ * (∏ b ∈ U.erase b₀, (1 - q b))) ≤
          (∑ b₀ ∈ U, q' b₀ * (∏ b ∈ U.erase b₀, (1 - q' b))) := by
        have hsplitF : ∀ (f : γ → ℝ),
            (∑ b₀ ∈ U, f b₀ * (∏ b ∈ U.erase b₀, (1 - f b))) =
            f a * (∏ b ∈ U.erase a, (1 - f b)) +
            (1 - f a) * (∑ b₀ ∈ U.erase a, f b₀ * (∏ b ∈ (U.erase a).erase b₀, (1 - f b))) := by
          intro f
          rw [← Finset.add_sum_erase _ _ haU]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₀ hb₀ => ?_
          have hne : a ≠ b₀ := (Finset.mem_erase.1 hb₀).1.symm
          have ha_in : a ∈ U.erase b₀ := Finset.mem_erase.2 ⟨hne, haU⟩
          rw [← Finset.mul_prod_erase (U.erase b₀) (fun b => 1 - f b) ha_in,
            Finset.erase_right_comm]
          ring
        rw [hsplitF q, hsplitF q']
        have hprod_eq : (∏ b ∈ U.erase a, (1 - q' b)) = ∏ b ∈ U.erase a, (1 - q b) :=
          Finset.prod_congr rfl fun b hb => by simp [q', (Finset.mem_erase.1 hb).1]
        have hsum_eq : (∑ b₀ ∈ U.erase a, q' b₀ * (∏ b ∈ (U.erase a).erase b₀, (1 - q' b))) =
            ∑ b₀ ∈ U.erase a, q b₀ * (∏ b ∈ (U.erase a).erase b₀, (1 - q b)) := by
          refine Finset.sum_congr rfl fun b₀ hb₀ => ?_
          have hne : b₀ ≠ a := (Finset.mem_erase.1 hb₀).1
          simp only [q', hne, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun b hb => ?_
          have hne' : b ≠ a := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hb)).1
          simp [hne']
        rw [hprod_eq, hsum_eq]
        have hqa : q' a = 1 / (m : ℝ) := by simp [q']
        rw [hqa]
        have hcomp := prod_one_sub_le_sum_erase hm (U.erase a)
          (by rw [Finset.card_erase_of_mem haU]; omega) q
          (fun b hb => hq b (Finset.mem_of_mem_erase hb))
        have hle_qa : 1 / (m : ℝ) ≤ q a := (hq a haU).1
        nlinarith
      exact hswap.trans (ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub) q' hq' hq'out)
  exact hstep U (Finset.Subset.refl _) p hp (fun _ hU' hnot => absurd hU' hnot)

/-- **Heavy-vertex bound**: if some `j* : Fin m` has `U ⊆ sets j*` of cardinality `R * m`
(`R ≥ 1`, `m ≥ 2`), then the fraction of colorings `χ : γ → Fin m` giving total weight `1` is at
most `(1 + e * R) * e^(-R)`. -/
theorem heavy_clause_prob_bound {γ : Type*} [Fintype γ] [DecidableEq γ] {m R : ℕ}
    (hm : 2 ≤ m) (hR : 1 ≤ R)
    (sets : Fin m → Finset γ) (mult : Fin m → γ → ℕ)
    (hmult : ∀ j b, b ∈ sets j → 1 ≤ mult j b)
    (jStar : Fin m) (U : Finset γ) (hUsub : U ⊆ sets jStar) (hUcard : U.card = R * m) :
    ((Finset.univ.filter fun χ : γ → Fin m =>
      (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 1).card : ℝ) /
      ((m : ℝ) ^ Fintype.card γ) ≤ (1 + Real.exp 1 * (R : ℝ)) * Real.exp (-(R : ℝ)) := by
  classical
  let E : (γ → Fin m) → γ → Prop := fun χ b => ∃ j : Fin m, b ∈ sets j ∧ χ b = j
  let c : γ → ℕ := fun b => (Finset.univ.filter fun j : Fin m => b ∈ sets j).card
  have hc_pos : ∀ b ∈ U, 1 ≤ c b := fun b hb =>
    Finset.card_pos.2 ⟨jStar, Finset.mem_filter.2 ⟨Finset.mem_univ _, hUsub hb⟩⟩
  have hc_le : ∀ b : γ, c b ≤ m := fun b =>
    (Finset.card_le_univ _).trans (by simp)
  have hsub : (Finset.univ.filter fun χ : γ → Fin m =>
        (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 1).card ≤
      (Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 0).card +
      (Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 1).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun χ hχ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hχ ⊢
      have hcard_le : (U.filter fun b => E χ b).card ≤ 1 := by
        rw [← hχ]
        have h1 : (U.filter fun b => E χ b).card = ∑ b ∈ U, if E χ b then 1 else 0 := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [h1]
        have h2 : (∑ b ∈ U, if E χ b then 1 else 0) ≤
            ∑ b ∈ U, ∑ j : Fin m, if b ∈ sets j ∧ χ b = j then mult j b else 0 := by
          refine Finset.sum_le_sum fun b _ => ?_
          split_ifs with hE
          · obtain ⟨j, hbj, hχj⟩ := hE
            have hle := Finset.single_le_sum
              (f := fun j' : Fin m => if b ∈ sets j' ∧ χ b = j' then mult j' b else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            rw [ite_eq_left ⟨hbj, hχj⟩] at hle
            exact (hmult j b hbj).trans hle
          · exact Nat.zero_le _
        refine h2.trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        have h3 : (∑ b ∈ U, if b ∈ sets j ∧ χ b = j then mult j b else 0) =
            ∑ b ∈ U ∩ sets j, if χ b = j then mult j b else 0 := by
          have hrew : (∑ b ∈ U, if b ∈ sets j ∧ χ b = j then mult j b else 0) =
              ∑ b ∈ U, if b ∈ sets j then (if χ b = j then mult j b else 0) else 0 :=
            Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ sets j <;> simp [hb]
          rw [hrew, ← Finset.sum_filter,
            show U.filter (fun b => b ∈ sets j) = U ∩ sets j from by ext b; simp]
        rw [h3]
        exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
      omega
    · rw [Finset.disjoint_left]
      intro χ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hcount0 : (Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 0).card =
      (∏ b ∈ U, (m - c b)) * m ^ (Fintype.card γ - U.card) := by
    let S : γ → Finset (Fin m) := fun b =>
      if b ∈ U then Finset.univ.filter fun j : Fin m => b ∉ sets j else Finset.univ
    have heq : (Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 0) =
        Fintype.piFinset S := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, E]
      constructor
      · intro h b
        split_ifs with hb
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem
          exact h hb ⟨χ b, hmem, rfl⟩
        · exact Finset.mem_univ _
      · intro h b hb ⟨j, hbj, hχj⟩
        have hb' := h b
        simp only [hb, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        exact hb' (hχj ▸ hbj)
    rw [heq, Fintype.card_piFinset]
    have hpart : (∏ b : γ, (S b).card) = (∏ b ∈ U, (S b).card) * (∏ b ∈ Uᶜ, (S b).card) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hpart]
    congr 1
    · refine Finset.prod_congr rfl fun b hb => ?_
      simp only [S, hb, ↓reduceIte, c]
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun j => b ∈ sets j)
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    · have : (∏ b ∈ Uᶜ, (S b).card) = ∏ _b ∈ Uᶜ, m :=
        Finset.prod_congr rfl fun b hb => by simp [S, Finset.mem_compl.1 hb]
      rw [this, Finset.prod_const, Finset.card_compl]
  have hcount1 : (Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 1).card =
      (∑ b₀ ∈ U, c b₀ * ∏ b ∈ U.erase b₀, (m - c b)) * m ^ (Fintype.card γ - U.card) := by
    have hsplit : (Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 1) =
        U.biUnion fun b₀ =>
          Finset.univ.filter fun χ : γ → Fin m => E χ b₀ ∧ ∀ b ∈ U, b ≠ b₀ → ¬E χ b := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.card_eq_one]
      constructor
      · rintro ⟨b₀, hb₀⟩
        have hm0 : b₀ ∈ U.filter fun b => E χ b := by rw [hb₀]; simp
        refine ⟨b₀, (Finset.mem_filter.1 hm0).1, (Finset.mem_filter.1 hm0).2,
          fun b hb hne hEb => ?_⟩
        have : b ∈ ({b₀} : Finset γ) := hb₀ ▸ Finset.mem_filter.2 ⟨hb, hEb⟩
        exact hne (Finset.mem_singleton.1 this)
      · rintro ⟨b₀, hb₀U, hE0, hrest⟩
        refine ⟨b₀, ?_⟩
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hbU, hEb⟩
          by_contra hne
          exact hrest b hbU hne hEb
        · rintro rfl
          exact ⟨hb₀U, hE0⟩
    rw [hsplit, Finset.card_biUnion]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₀ hb₀ => ?_
      let S : γ → Finset (Fin m) := fun b =>
        if b = b₀ then Finset.univ.filter fun j : Fin m => b₀ ∈ sets j
        else if b ∈ U then Finset.univ.filter fun j : Fin m => b ∉ sets j
        else Finset.univ
      have heq : (Finset.univ.filter fun χ : γ → Fin m => E χ b₀ ∧ ∀ b ∈ U, b ≠ b₀ → ¬E χ b) =
          Fintype.piFinset S := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S, E]
        constructor
        · rintro ⟨⟨j₀, hj₀, hχ0⟩, hrest⟩ b
          split_ifs with h1 h2
          · simpa [h1, hχ0] using hj₀
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hmem
            exact hrest b h2 h1 ⟨χ b, hmem, rfl⟩
          · exact Finset.mem_univ _
        · intro h
          refine ⟨⟨χ b₀, ?_, rfl⟩, fun b hb hne ⟨j, hbj, hχj⟩ => ?_⟩
          · have hb0 := h b₀
            simpa using hb0
          · have hb' := h b
            simp only [hne, ↓reduceIte, hb, Finset.mem_filter, Finset.mem_univ, true_and] at hb'
            exact hb' (hχj ▸ hbj)
      rw [heq, Fintype.card_piFinset]
      have hpart : (Finset.univ : Finset γ) = insert b₀ (U.erase b₀ ∪ Uᶜ) := by
        ext b
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
          Finset.mem_compl, true_iff]
        tauto
      have hdisj1 : b₀ ∉ U.erase b₀ ∪ Uᶜ := by simp [hb₀]
      have hdisj2 : Disjoint (U.erase b₀) Uᶜ := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        exact (Finset.mem_compl.1 hb2) (Finset.mem_of_mem_erase hb1)
      rw [hpart, Finset.prod_insert hdisj1, Finset.prod_union hdisj2]
      have hs0 : (S b₀).card = c b₀ := by simp [S, c]
      rw [hs0, mul_assoc]
      congr 1
      congr 1
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hne : b ≠ b₀ := (Finset.mem_erase.1 hb).1
        have hmem : b ∈ U := (Finset.mem_erase.1 hb).2
        simp only [S, hne, ↓reduceIte, hmem, c]
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun j => b ∈ sets j)
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        omega
      · have : (∏ b ∈ Uᶜ, (S b).card) = ∏ _b ∈ Uᶜ, m :=
          Finset.prod_congr rfl fun b hb => by
            have hnot : b ∉ U := Finset.mem_compl.1 hb
            have hne : b ≠ b₀ := fun h => hnot (h ▸ hb₀)
            simp [S, hne, hnot]
        rw [this, Finset.prod_const, Finset.card_compl]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro χ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 b₁ (by assumption) hne h1.1
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hUle : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hpow : (m : ℝ) ^ Fintype.card γ =
      (m : ℝ) ^ U.card * (m : ℝ) ^ (Fintype.card γ - U.card) := by
    rw [← pow_add, Nat.add_sub_of_le hUle]
  have h0_le : (((∏ b ∈ U, (m - c b)) * m ^ (Fintype.card γ - U.card) : ℕ) : ℝ) /
      ((m : ℝ) ^ Fintype.card γ) ≤ Real.exp (-(R : ℝ)) := by
    rw [hpow, Nat.cast_mul, Nat.cast_pow, mul_div_mul_right _ _ (by positivity)]
    have hprod_le : ((∏ b ∈ U, (m - c b) : ℕ) : ℝ) / ((m : ℝ) ^ U.card) ≤
        (1 - 1 / (m : ℝ)) ^ (R * m) := by
      rw [← hUcard, ← Finset.prod_const (m : ℝ), Nat.cast_prod, ← Finset.prod_div_distrib,
        ← Finset.prod_const (1 - 1 / (m : ℝ))]
      gcongr with b hb
      rw [Nat.cast_sub (hc_le b)]
      have hc1 : (1 : ℝ) ≤ (c b : ℝ) := by exact_mod_cast hc_pos b hb
      have : ((m : ℝ) - (c b : ℝ)) / (m : ℝ) = 1 - (c b : ℝ) / (m : ℝ) := by field_simp
      rw [this]
      gcongr
    refine hprod_le.trans ?_
    have hexp1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-1 / (m : ℝ)) := by
      have h := Real.add_one_le_exp (-1 / (m : ℝ))
      have heq : -1 / (m : ℝ) + 1 = 1 - 1 / (m : ℝ) := by ring
      linarith
    have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)
      linarith
    calc (1 - 1 / (m : ℝ)) ^ (R * m)
        ≤ (Real.exp (-1 / (m : ℝ))) ^ (R * m) := pow_le_pow_left₀ hbase_nn hexp1 _
      _ = Real.exp (((R * m : ℕ) : ℝ) * (-1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(R : ℝ)) := by congr 1; push_cast; field_simp
  have h1_le : (((∑ b₀ ∈ U, c b₀ * ∏ b ∈ U.erase b₀, (m - c b)) *
        m ^ (Fintype.card γ - U.card) : ℕ) : ℝ) /
      ((m : ℝ) ^ Fintype.card γ) ≤ Real.exp 1 * (R : ℝ) * Real.exp (-(R : ℝ)) := by
    rw [hpow, Nat.cast_mul, Nat.cast_pow, mul_div_mul_right _ _ (by positivity)]
    have hrew : ((∑ b₀ ∈ U, c b₀ * ∏ b ∈ U.erase b₀, (m - c b) : ℕ) : ℝ) / ((m : ℝ) ^ U.card) =
        ∑ b₀ ∈ U, ((c b₀ : ℝ) / (m : ℝ)) * (∏ b ∈ U.erase b₀, (1 - (c b : ℝ) / (m : ℝ))) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun b₀ hb₀ => ?_
      have hpowU : (m : ℝ) ^ U.card = (m : ℝ) * (m : ℝ) ^ (U.erase b₀).card := by
        rw [Finset.card_erase_of_mem hb₀, ← pow_succ']
        congr 1; have := Finset.card_pos.2 ⟨b₀, hb₀⟩; omega
      rw [hpowU, Nat.cast_mul, Nat.cast_prod, mul_div_mul_comm]
      congr 1
      rw [← Finset.prod_const, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [Nat.cast_sub (hc_le b)]
      field_simp
    rw [hrew]
    have hmono := sum_erase_le_uniform hm U (by rw [hUcard]; nlinarith)
      (fun b => (c b : ℝ) / (m : ℝ))
      (fun b hb => ⟨by gcongr; exact_mod_cast hc_pos b hb,
        div_le_one_of_le₀ (by exact_mod_cast hc_le b) (by positivity)⟩)
    refine hmono.trans ?_
    have hgtG : (U.card : ℝ) * (1 / (m : ℝ)) * (1 - 1 / (m : ℝ)) ^ (U.card - 1) = gtG m U.card := by
      unfold gtG; ring
    rw [hgtG]
    exact gtG_heavy_le hm hR (by rw [hUcard])
  have hsubR : ((Finset.univ.filter fun χ : γ → Fin m =>
        (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 1).card : ℝ) /
        ((m : ℝ) ^ Fintype.card γ) ≤
      ((Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 0).card : ℝ) /
        ((m : ℝ) ^ Fintype.card γ) +
      ((Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 1).card : ℝ) /
        ((m : ℝ) ^ Fintype.card γ) := by
    rw [← add_div]
    have : ((Finset.univ.filter fun χ : γ → Fin m =>
        (∑ j : Fin m, ∑ b ∈ sets j, if χ b = j then mult j b else 0) = 1).card : ℝ) ≤
      ((Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 0).card : ℝ) +
      ((Finset.univ.filter fun χ : γ → Fin m => (U.filter fun b => E χ b).card = 1).card : ℝ) := by
      exact_mod_cast hsub
    gcongr
  rw [hcount0, hcount1] at hsubR
  linarith

/-! ### Part 2: Padding width-`≤ 3` CNF formulas to exact width `3` -/

/-- Shift all variable indices in a literal by `+ 1`. -/
@[expose] def shiftLit (l : ℕ × Bool) : ℕ × Bool :=
  (l.1 + 1, l.2)

/-- Pad a clause of width `≤ 3` (with shifted variables) to a nonempty list of width-`3` clauses:
an empty clause becomes both `[(0, true), (0, true), (0, true)]` and
`[(0, false), (0, false), (0, false)]` (so every assignment falsifies one of them); nonempty clauses
of width `1` or `2` simply repeat their last literal. -/
@[expose] def padClause (c : Clause ℕ) : List (Clause ℕ) :=
  match c with
  | [] => [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]
  | [a] => [[shiftLit a, shiftLit a, shiftLit a]]
  | [a, b] => [[shiftLit a, shiftLit b, shiftLit b]]
  | a :: b :: c :: _ => [[shiftLit a, shiftLit b, shiftLit c]]

/-- Pad every clause of a `CNF ℕ` formula to exact width `3`. -/
@[expose] def padToExactThreeSAT (φ : CNF ℕ) : CNF ℕ :=
  φ.flatMap padClause

/-- Every clause of `padToExactThreeSAT φ` has exact length `3`. -/
theorem length_mem_padToExactThreeSAT (φ : CNF ℕ) {c : Clause ℕ}
    (hc : c ∈ padToExactThreeSAT φ) : c.length = 3 := by
  obtain ⟨d, _, hc⟩ := List.mem_flatMap.1 hc
  rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨e, _⟩⟩⟩
  · simp only [padClause, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  · simp only [padClause, List.mem_singleton] at hc; subst hc; rfl
  · simp only [padClause, List.mem_singleton] at hc; subst hc; rfl
  · simp only [padClause, List.mem_singleton] at hc; subst hc; rfl

/-- `padToExactThreeSAT` preserves satisfiability for width-`≤ 3` formulas. -/
theorem satisfiable_padToExactThreeSAT {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3)
    (hsat : φ.Satisfiable) : (padToExactThreeSAT φ).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  refine ⟨fun v => match v with | 0 => false | v + 1 => σ v, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨d, hd, hcd⟩ := List.mem_flatMap.1 hc
  have hd_true : d.eval σ = true := (CNF.eval_eq_true_iff σ φ).1 hσ d hd
  have hd3 := h3 d hd
  rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | _⟩⟩⟩
  · simp [Clause.eval] at hd_true
  · simp only [padClause, List.mem_singleton] at hcd
    subst hcd
    simpa [Clause.eval, Literal.eval, shiftLit] using hd_true
  · simp only [padClause, List.mem_singleton] at hcd
    subst hcd
    simp only [Clause.eval, Literal.eval, shiftLit, List.any_cons, List.any_nil,
      Bool.or_false] at hd_true ⊢
    cases ha : (if a.2 then σ a.1 else !σ a.1) <;>
      cases hb : (if b.2 then σ b.1 else !σ b.1) <;> simp_all
  · simp only [padClause, List.mem_singleton] at hcd
    subst hcd
    simpa [Clause.eval, Literal.eval, shiftLit] using hd_true
  · simp at hd3; omega

/-- `padToExactThreeSAT` loses at most a factor of `2` in `unsatVal`. -/
theorem half_unsatVal_le_padToExactThreeSAT {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    φ.unsatVal / 2 ≤ (padToExactThreeSAT φ).unsatVal := by
  rcases eq_or_ne φ [] with rfl | hne
  · simp only [padToExactThreeSAT, List.flatMap_nil]
    linarith [CNF.unsatVal_nonneg ([] : CNF ℕ)]
  · have hlen_le : (padToExactThreeSAT φ).length ≤ 2 * φ.length := by
      have haux : ∀ l : CNF ℕ, (l.flatMap padClause).length ≤ 2 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons d ds ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 : (padClause d).length ≤ 2 := by
            rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨e, _⟩⟩⟩ <;> simp [padClause]
          omega
      exact haux φ
    have hlen_pos : 0 < (padToExactThreeSAT φ).length := by
      rcases φ with _ | ⟨d, ds⟩
      · exact absurd rfl hne
      · simp only [padToExactThreeSAT, List.flatMap_cons, List.length_append]
        have h1 : 1 ≤ (padClause d).length := by
          rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨e, _⟩⟩⟩ <;> simp [padClause]
        omega
    rw [CNF.le_unsatVal_iff]
    intro τ
    let σ : ℕ → Bool := fun v => τ (v + 1)
    have hcnt : φ.countP (fun c => !c.eval σ) ≤
        (padToExactThreeSAT φ).countP (fun c => !c.eval τ) := by
      have haux : ∀ l : CNF ℕ, (∀ c ∈ l, c.length ≤ 3) →
          l.countP (fun c => !c.eval σ) ≤ (l.flatMap padClause).countP (fun c => !c.eval τ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons d ds ih =>
          have hds := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
          have hd3 := hl d (List.mem_cons_self ..)
          rw [List.countP_cons, List.flatMap_cons, List.countP_append]
          rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | _⟩⟩⟩
          · have hhead : 1 ≤ (padClause []).countP (fun c => !c.eval τ) := by
              cases h0 : τ 0 <;> simp [padClause, Clause.eval, Literal.eval, h0]
            have h0 : (!Clause.eval σ ([] : Clause ℕ)) = true := rfl
            rw [h0]
            simp only [↓reduceIte]
            omega
          · have heq : Clause.eval τ [shiftLit a, shiftLit a, shiftLit a] =
                Clause.eval σ [a] := by
              simp [Clause.eval, Literal.eval, shiftLit, σ]
            simp only [padClause, List.countP_cons, List.countP_nil, heq, Nat.zero_add]
            omega
          · have heq : Clause.eval τ [shiftLit a, shiftLit b, shiftLit b] =
                Clause.eval σ [a, b] := by
              simp [Clause.eval, Literal.eval, shiftLit, σ]
            simp only [padClause, List.countP_cons, List.countP_nil, heq, Nat.zero_add]
            omega
          · have heq : Clause.eval τ [shiftLit a, shiftLit b, shiftLit e] =
                Clause.eval σ [a, b, e] := by
              simp [Clause.eval, Literal.eval, shiftLit, σ]
            simp only [padClause, List.countP_cons, List.countP_nil, heq, Nat.zero_add]
            omega
          · simp at hd3; omega
      exact haux φ h3
    have hval : φ.unsatVal ≤ (φ.countP (fun c => !c.eval σ) : ℝ) / (φ.length : ℝ) :=
      φ.unsatVal_le σ
    have hcntR : (φ.countP (fun c => !c.eval σ) : ℝ) ≤
        ((padToExactThreeSAT φ).countP (fun c => !c.eval τ) : ℝ) := Nat.cast_le.2 hcnt
    have hlenR : ((padToExactThreeSAT φ).length : ℝ) ≤ 2 * (φ.length : ℝ) := by
      exact_mod_cast hlen_le
    have hpos1 : (0 : ℝ) < (φ.length : ℝ) := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
    have hpos2 : (0 : ℝ) < ((padToExactThreeSAT φ).length : ℝ) := Nat.cast_pos.2 hlen_pos
    calc φ.unsatVal / 2
        ≤ ((φ.countP (fun c => !c.eval σ) : ℝ) / (φ.length : ℝ)) / 2 := by gcongr
      _ = (φ.countP (fun c => !c.eval σ) : ℝ) / (2 * (φ.length : ℝ)) := by ring
      _ ≤ ((padToExactThreeSAT φ).countP (fun c => !c.eval τ) : ℝ) /
            ((padToExactThreeSAT φ).length : ℝ) :=
          div_le_div₀ (by positivity) hcntR hpos2 hlenR

/-- `padToExactThreeSAT` is polynomial-time computable. -/
@[fun_prop]
theorem isPolyTime_padToExactThreeSAT :
    ComputableInPolyTime padToExactThreeSAT encCNF encCNF := by
  let encLit : (ℕ × Bool) ↪ List Bool := encPair encNat encBool
  let encCl : Clause ℕ ↪ List Bool := encList encLit
  have hshift : ComputableInPolyTime shiftLit encLit encLit := by
    have hadd : ComputableInPolyTime (fun x : ℕ => x + 1) encNat encNat := by
      simpa only [Function.comp_def] using
        ComputableInPolyTime.binary_add.comp (ComputableInPolyTime.id'.prod (.const 1))
    unfold shiftLit
    exact (hadd.comp (ComputableInPolyTime.fst encNat encBool)).prod
      (ComputableInPolyTime.snd encNat encBool)
  have hpad : ComputableInPolyTime padClause encCl (encList encCl) := by
    have hlen : ComputableInPolyTime (fun c : Clause ℕ => c.length) encCl encUnary :=
      ComputableInPolyTime.length_list encLit
    have h0 : ComputableInPolyTime (fun c : Clause ℕ => decide (c.length = 0)) encCl encBool :=
      ComputableInPolyTime.unary_beq hlen (.const 0)
    have h1 : ComputableInPolyTime (fun c : Clause ℕ => decide (c.length = 1)) encCl encBool :=
      ComputableInPolyTime.unary_beq hlen (.const 1)
    have h2 : ComputableInPolyTime (fun c : Clause ℕ => decide (c.length = 2)) encCl encBool :=
      ComputableInPolyTime.unary_beq hlen (.const 2)
    have hg0 : ComputableInPolyTime (fun c : Clause ℕ => shiftLit (c.getD 0 (0, false)))
        encCl encLit := by
      simpa only [Function.comp_def] using
        hshift.comp (ComputableInPolyTime.listGetDWithInput .id' (.const 0) (0, false))
    have hg1 : ComputableInPolyTime (fun c : Clause ℕ => shiftLit (c.getD 1 (0, false)))
        encCl encLit := by
      simpa only [Function.comp_def] using
        hshift.comp (ComputableInPolyTime.listGetDWithInput .id' (.const 1) (0, false))
    have hg2 : ComputableInPolyTime (fun c : Clause ℕ => shiftLit (c.getD 2 (0, false)))
        encCl encLit := by
      simpa only [Function.comp_def] using
        hshift.comp (ComputableInPolyTime.listGetDWithInput .id' (.const 2) (0, false))
    have hc1 : ComputableInPolyTime (fun c : Clause ℕ =>
        [[shiftLit (c.getD 0 (0, false)), shiftLit (c.getD 0 (0, false)),
          shiftLit (c.getD 0 (0, false))]]) encCl (encList encCl) :=
      (hg0.cons' (hg0.cons' (hg0.cons' (.const [])))).cons' (.const [])
    have hc2 : ComputableInPolyTime (fun c : Clause ℕ =>
        [[shiftLit (c.getD 0 (0, false)), shiftLit (c.getD 1 (0, false)),
          shiftLit (c.getD 1 (0, false))]]) encCl (encList encCl) :=
      (hg0.cons' (hg1.cons' (hg1.cons' (.const [])))).cons' (.const [])
    have hc3 : ComputableInPolyTime (fun c : Clause ℕ =>
        [[shiftLit (c.getD 0 (0, false)), shiftLit (c.getD 1 (0, false)),
          shiftLit (c.getD 2 (0, false))]]) encCl (encList encCl) :=
      (hg0.cons' (hg1.cons' (hg2.cons' (.const [])))).cons' (.const [])
    have hcomb := h0.ite (.const [[(0, true), (0, true), (0, true)],
      [(0, false), (0, false), (0, false)]]) (h1.ite hc1 (h2.ite hc2 hc3))
    have heq : (fun c : Clause ℕ =>
        if decide (c.length = 0) then [[(0, true), (0, true), (0, true)],
          [(0, false), (0, false), (0, false)]]
        else if decide (c.length = 1) then
          [[shiftLit (c.getD 0 (0, false)), shiftLit (c.getD 0 (0, false)),
            shiftLit (c.getD 0 (0, false))]]
        else if decide (c.length = 2) then
          [[shiftLit (c.getD 0 (0, false)), shiftLit (c.getD 1 (0, false)),
            shiftLit (c.getD 1 (0, false))]]
        else [[shiftLit (c.getD 0 (0, false)), shiftLit (c.getD 1 (0, false)),
          shiftLit (c.getD 2 (0, false))]]) = padClause := by
      funext c
      rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, _⟩⟩⟩ <;> simp [padClause]
    rwa [heq] at hcomb
  have hcast : ComputableInPolyTime (fun φ : CNF ℕ => φ) encCNF (encList encCl) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hfm : ComputableInPolyTime (fun φ : CNF ℕ => φ.flatMap padClause)
      (encList encCl) (encList encCl) := by
    have hstep : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => padClause p.2)
        (encPair (encList encCl) encCl) (encList encCl) := by
      simpa only [Function.comp_def] using hpad.comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.flatMapWith
      (encIn := encList encCl) (encP := encList encCl) (encA := encCl) (encB := encCl)
      hstep .id' .id'
  have hout : ComputableInPolyTime (fun φ : CNF ℕ => φ) (encList encCl) encCNF :=
    ComputableInPolyTime.of_eq fun _ => rfl
  unfold padToExactThreeSAT
  simpa only [Function.comp_def] using hout.comp (hfm.comp hcast)


end Papers.arxiv_2304_02781
