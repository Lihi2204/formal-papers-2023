module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiang Huang and Qing Xiang, "Construction
   of storage codes of rate approaching one on triangle-free graphs", arXiv:2301.01668v1,
   https://arxiv.org/abs/2301.01668v1. Original paper copyright (c) 2023 Hexiang Huang and Qing
   Xiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied. See
   Papers/arxiv-2301.01668/README.md.
-/

public import Papers.arxiv_2301_01668.PolySupport

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Rate-7/8 Storage Code Family on Triangle-Free Cayley Graphs (`arxiv-2301.01668`)

Formalizes the rate-$7/8$ storage-code construction in Section 2 (`\label{constrution}`) of Hexiang
Huang and Qing Xiang, *Construction of storage codes of rate approaching one on triangle-free
graphs* (`arXiv:2301.01668`), together with the repaired algebraic ideal inclusion and a formal
counterexample to the literal `x_{3k} + 1` misprint at `k ≥ 2`.

## Main declarations

* `Papers.«arxiv-2301.01668».ParityPolyRing.rateSevenEighthsPoly`,
  `Papers.«arxiv-2301.01668».rateSevenEighthsSet`: the polynomial $f_k \in P_{3k+3}$ and its
  nonzero support $S_k \subseteq \mathbb{F}_2^{3k+3}$.
* `Papers.«arxiv-2301.01668».zero_notMem_rateSevenEighthsSet`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.polyOfSubset_rateSevenEighthsSet`,
  `Papers.«arxiv-2301.01668».linearIndependent_three_rateSevenEighthsSet`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_rateSevenEighths`,
  `Papers.«arxiv-2301.01668».isStorageCode_rateSevenEighths`,
  `Papers.«arxiv-2301.01668».checkedByRateSevenEighthsEquivAnnIdeal`:
  triangle-freeness, storage-code property, and annihilator isomorphism for $\mathscr{C}_k$.
* `Papers.«arxiv-2301.01668».ParityPolyRing.rateSevenEighthsIdeal`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.rateSevenEighths_ideal_inclusion`,
  `Papers.«arxiv-2301.01668».rateSevenEighths_rate_bounds`,
  `Papers.«arxiv-2301.01668».tendsto_codeRate_rateSevenEighths`:
  repaired ideal inclusion, explicit bounds $\frac{7}{8}(1 - 2^{-k})^3 \le R(\mathscr{C}_k) \le
  \frac{7}{8}$, and limit $R(\mathscr{C}_k) \to 7/8$.
* `Papers.«arxiv-2301.01668».ParityPolyRing.rateSevenEighthsLiteralIdeal`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.rateSevenEighths_literalIdeal_not_le_of_two_le`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.rateSevenEighths_literalIdeal_not_le_two`:
  counterexamples for $k = 2$ and all $k \ge 2$ to the literal `x_{3k} + 1` inclusion.
* `Papers.«arxiv-2301.01668».rateSevenEighths_k1_witness`: concrete $k = 1$ intended-domain
  witness in $P_6$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.01668`):
* Section 2 (`\label{constrution}`, lines 305–342): `rateSevenEighthsPoly`,
  `cliqueFree_three_rateSevenEighths`, `rateSevenEighths_ideal_inclusion`,
  `rateSevenEighths_rate_bounds`, `tendsto_codeRate_rateSevenEighths`.

-/

@[expose] public section

namespace Papers.arxiv_2301_01668

open scoped Topology
open Filter
open SimpleGraph (addCayley)

private def r78TopCoord (k : ℕ) (a : Fin 3) : Fin (3 * k + 3) :=
  ⟨3 * k + a.1, by omega⟩

private lemma r78TopCoord_injective (k : ℕ) : Function.Injective (r78TopCoord k) := by
  intro a b h
  have hv := congrArg (Fin.val (n := 3 * k + 3)) h
  dsimp only [r78TopCoord] at hv
  exact Fin.ext (by omega)

private def r78BotCoord (k : ℕ) (a : Fin 3) (j : Fin k) : Fin (3 * k + 3) :=
  ⟨a.1 * k + j.1, by
    have ha : a.1 + 1 ≤ 3 := a.isLt
    have hm : a.1 * k + k ≤ 3 * k := by
      simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k ha
    have hj := j.isLt
    omega⟩

private lemma r78BotCoord_injective (k : ℕ) :
    Function.Injective (fun p : Fin 3 × Fin k ↦ r78BotCoord k p.1 p.2) := by
  rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
  have hv := congrArg (Fin.val (n := 3 * k + 3)) h
  dsimp only [r78BotCoord] at hv
  have hj1 := j₁.isLt
  have hj2 := j₂.isLt
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hm : a₁.1 * k + k ≤ a₂.1 * k := by
        simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hlt
      omega
    · have hm : a₂.1 * k + k ≤ a₁.1 * k := by
        simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hlt
      omega
  subst ha_eq
  have hj_eq : j₁.1 = j₂.1 := by omega
  exact Prod.ext rfl (Fin.ext hj_eq)

private lemma r78BotCoord_inj_j (k : ℕ) (a : Fin 3) :
    Function.Injective (r78BotCoord k a) := fun j₁ j₂ h ↦
  congrArg Prod.snd (@r78BotCoord_injective k (a, j₁) (a, j₂) h)

private def r78TopSet (k : ℕ) : Finset (Fin (3 * k + 3)) :=
  Finset.univ.image (r78TopCoord k)

private def r78Block (k : ℕ) (a : Fin 3) : Finset (Fin (3 * k + 3)) :=
  Finset.univ.image (r78BotCoord k a)

private lemma r78TopSet_card (k : ℕ) : (r78TopSet k).card = 3 := by
  rw [r78TopSet, Finset.card_image_of_injective _ (r78TopCoord_injective k), Finset.card_fin]

private lemma r78Block_card (k : ℕ) (a : Fin 3) : (r78Block k a).card = k := by
  rw [r78Block, Finset.card_image_of_injective _ (r78BotCoord_inj_j k a), Finset.card_fin]

private lemma r78_disj_top_block (k : ℕ) (a : Fin 3) : Disjoint (r78TopSet k) (r78Block k a) := by
  rw [Finset.disjoint_left]
  intro x hxT hxB
  rcases Finset.mem_image.mp hxT with ⟨b, _, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨j, _, hj⟩
  have hv := congrArg (Fin.val (n := 3 * k + 3)) hj
  dsimp only [r78TopCoord, r78BotCoord] at hv
  have ha : a.1 + 1 ≤ 3 := a.isLt
  have hm : a.1 * k + k ≤ 3 * k := by
    simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k ha
  have hjlt := j.isLt
  omega

private lemma r78_disj_block_block {k : ℕ} {a₁ a₂ : Fin 3} (hne : a₁ ≠ a₂) :
    Disjoint (r78Block k a₁) (r78Block k a₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hj⟩
  exact hne (congrArg Prod.fst (@r78BotCoord_injective k (a₁, j₁) (a₂, j₂) hj.symm))

private lemma r78_cov (k : ℕ) (x : Fin (3 * k + 3)) :
    x ∈ r78TopSet k ∨ ∃ a : Fin 3, x ∈ r78Block k a := by
  have hx := x.isLt
  rcases lt_or_ge x.1 (3 * k) with hlt | hge
  · have hkpos : 0 < k := by
      by_contra hk0
      have hk : k = 0 := by omega
      simp [hk] at hlt
    have ha : x.1 / k < 3 := Nat.div_lt_of_lt_mul (by omega)
    have hj : x.1 % k < k := Nat.mod_lt _ hkpos
    right
    refine ⟨⟨x.1 / k, ha⟩, Finset.mem_image.mpr ⟨⟨x.1 % k, hj⟩, Finset.mem_univ _, ?_⟩⟩
    ext; dsimp only [r78BotCoord]; rw [mul_comm (x.1 / k) k, Nat.div_add_mod]
  · left
    exact Finset.mem_image.mpr ⟨⟨x.1 - 3 * k, by omega⟩, Finset.mem_univ _,
      Fin.ext (by dsimp only [r78TopCoord]; omega)⟩

private def r78TopVec {k : ℕ} (v : Fin (3 * k + 3) → ZMod 2) : Fin 3 → ZMod 2 :=
  fun a ↦ v (r78TopCoord k a)

private def r78BotVec {k : ℕ} (v : Fin (3 * k + 3) → ZMod 2) (a : Fin 3) : Fin k → ZMod 2 :=
  fun j ↦ v (r78BotCoord k a j)

private def r78LongTop : Fin 3 → Fin 3 → ZMod 2
  | 0 => ![1, 1, 0]
  | 1 => ![1, 0, 1]
  | 2 => ![0, 1, 1]

private lemma r78LongTop_ne_zero (a : Fin 3) : r78LongTop a ≠ 0 := by
  fin_cases a <;> decide

private lemma r78LongTop_sum (a : Fin 3) : ∑ b : Fin 3, r78LongTop a b = 0 := by
  fin_cases a <;> decide

private lemma r78LongTop_injective : Function.Injective r78LongTop := by
  intro a b h
  fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma r78_mem_range_longTop (s : Fin 3 → ZMod 2) :
    (∃ a : Fin 3, r78LongTop a = s) ↔ s ≠ 0 ∧ ∑ b : Fin 3, s b = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨r78LongTop_ne_zero a, r78LongTop_sum a⟩
  · rintro ⟨hne, hsum⟩
    have ha0 := ParityPolyRing.zmod2_eq_zero_or_one (s 0)
    have ha1 := ParityPolyRing.zmod2_eq_zero_or_one (s 1)
    have ha2 := ParityPolyRing.zmod2_eq_zero_or_one (s 2)
    have hs_eq : s = ![s 0, s 1, s 2] := by
      ext i; fin_cases i <;> rfl
    rw [hs_eq] at hne hsum ⊢
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
    · exfalso; apply hne; rw [h0, h1, h2]; decide
    · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
    · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
    · refine ⟨2, ?_⟩; rw [h0, h1, h2]; rfl
    · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
    · refine ⟨1, ?_⟩; rw [h0, h1, h2]; rfl
    · refine ⟨0, ?_⟩; rw [h0, h1, h2]; rfl
    · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)

namespace ParityPolyRing

/-- Polynomial $f_k \in P_{3k+3}$ defining the rate-$7/8$ storage-code family (`0`-indexed
variables $0, \dots, 3k-1$ for $x_1, \dots, x_{3k}$ and $3k, 3k+1, 3k+2$ for
$x_{3k+1}, x_{3k+2}, x_{3k+3}$). -/
noncomputable def rateSevenEighthsPoly (k : ℕ) : ParityPolyRing (Fin (3 * k + 3)) :=
  (genX ⟨3 * k, by omega⟩ + 1) * (genX ⟨3 * k + 1, by omega⟩ + 1) *
      (genX ⟨3 * k + 2, by omega⟩ + 1) +
    genX ⟨3 * k, by omega⟩ * genX ⟨3 * k + 1, by omega⟩ *
      ∏ j : Fin k, (genX ⟨j.1, by omega⟩ + 1) +
    genX ⟨3 * k, by omega⟩ * genX ⟨3 * k + 2, by omega⟩ *
      ∏ j : Fin k, (genX ⟨k + j.1, by omega⟩ + 1) +
    genX ⟨3 * k + 1, by omega⟩ * genX ⟨3 * k + 2, by omega⟩ *
      ∏ j : Fin k, (genX ⟨2 * k + j.1, by omega⟩ + 1)

theorem rateSevenEighthsPoly_def (k : ℕ) :
    rateSevenEighthsPoly k =
      (genX ⟨3 * k, by omega⟩ + 1) * (genX ⟨3 * k + 1, by omega⟩ + 1) *
          (genX ⟨3 * k + 2, by omega⟩ + 1) +
        genX ⟨3 * k, by omega⟩ * genX ⟨3 * k + 1, by omega⟩ *
          ∏ j : Fin k, (genX ⟨j.1, by omega⟩ + 1) +
        genX ⟨3 * k, by omega⟩ * genX ⟨3 * k + 2, by omega⟩ *
          ∏ j : Fin k, (genX ⟨k + j.1, by omega⟩ + 1) +
        genX ⟨3 * k + 1, by omega⟩ * genX ⟨3 * k + 2, by omega⟩ *
          ∏ j : Fin k, (genX ⟨2 * k + j.1, by omega⟩ + 1) :=
  rfl

private def r78TopSupp (k : ℕ) (a : Fin 3) : Finset (Fin (3 * k + 3)) :=
  (Finset.univ.filter fun b : Fin 3 ↦ r78LongTop a b = 1).image (r78TopCoord k)

private lemma r78TopSupp_disj_block (k : ℕ) (a b : Fin 3) :
    Disjoint (r78TopSupp k a) (r78Block k b) :=
  (r78_disj_top_block k b).mono_left fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)

private lemma r78_poly_eq_shifted (k : ℕ) :
    rateSevenEighthsPoly k =
      shiftedMonom (r78TopSet k) +
        ∑ a : Fin 3, monom (r78TopSupp k a) * shiftedMonom (r78Block k a) := by
  have ht0 : (⟨3 * k, by omega⟩ : Fin (3 * k + 3)) = r78TopCoord k 0 :=
    Fin.ext (by simp [r78TopCoord])
  have ht1 : (⟨3 * k + 1, by omega⟩ : Fin (3 * k + 3)) = r78TopCoord k 1 :=
    Fin.ext (by simp [r78TopCoord])
  have ht2 : (⟨3 * k + 2, by omega⟩ : Fin (3 * k + 3)) = r78TopCoord k 2 :=
    Fin.ext (by simp [r78TopCoord])
  have hs : shiftedMonom (r78TopSet k) =
      (genX (r78TopCoord k 0) + 1) * (genX (r78TopCoord k 1) + 1) *
        (genX (r78TopCoord k 2) + 1) := by
    rw [shiftedMonom_def, r78TopSet,
      Finset.prod_image (fun a _ b _ h ↦ r78TopCoord_injective k h), Fin.prod_univ_three]
  have hm0 : monom (r78TopSupp k 0) = genX (r78TopCoord k 0) * genX (r78TopCoord k 1) := by
    rw [monom_def, r78TopSupp,
      Finset.prod_image (fun a _ b _ h ↦ r78TopCoord_injective k h), Finset.prod_filter,
      Fin.prod_univ_three]
    simp [r78LongTop]
  have hm1 : monom (r78TopSupp k 1) = genX (r78TopCoord k 0) * genX (r78TopCoord k 2) := by
    rw [monom_def, r78TopSupp,
      Finset.prod_image (fun a _ b _ h ↦ r78TopCoord_injective k h), Finset.prod_filter,
      Fin.prod_univ_three]
    simp [r78LongTop]
  have hm2 : monom (r78TopSupp k 2) = genX (r78TopCoord k 1) * genX (r78TopCoord k 2) := by
    rw [monom_def, r78TopSupp,
      Finset.prod_image (fun a _ b _ h ↦ r78TopCoord_injective k h), Finset.prod_filter,
      Fin.prod_univ_three]
    simp [r78LongTop]
  have hb_eq : ∀ a : Fin 3,
      (∏ j : Fin k, (genX (r78BotCoord k a j) + 1 : ParityPolyRing (Fin (3 * k + 3)))) =
        shiftedMonom (r78Block k a) := fun a ↦ by
    rw [shiftedMonom_def, r78Block]
    symm
    exact Finset.prod_image fun x _ y _ h ↦ r78BotCoord_inj_j k a h
  have hbot0 : (∏ j : Fin k, (genX (⟨j.1, by omega⟩ : Fin (3 * k + 3)) + 1)) =
      shiftedMonom (r78Block k 0) := by
    rw [← hb_eq 0]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (⟨j.1, by omega⟩ : Fin (3 * k + 3)) = r78BotCoord k 0 j :=
      Fin.ext (by dsimp only [r78BotCoord]; omega)
    rw [hj]
  have hbot1 : (∏ j : Fin k, (genX (⟨k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1)) =
      shiftedMonom (r78Block k 1) := by
    rw [← hb_eq 1]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (⟨k + j.1, by omega⟩ : Fin (3 * k + 3)) = r78BotCoord k 1 j :=
      Fin.ext (by dsimp only [r78BotCoord]; omega)
    rw [hj]
  have hbot2 : (∏ j : Fin k, (genX (⟨2 * k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1)) =
      shiftedMonom (r78Block k 2) := by
    rw [← hb_eq 2]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (⟨2 * k + j.1, by omega⟩ : Fin (3 * k + 3)) = r78BotCoord k 2 j :=
      Fin.ext (by dsimp only [r78BotCoord]; omega)
    rw [hj]
  rw [rateSevenEighthsPoly_def, ht0, ht1, ht2, ← hs, hbot0, hbot1, hbot2, ← hm0, ← hm1, ← hm2,
    Fin.sum_univ_three, ← add_assoc, ← add_assoc]

private lemma r78_cond_short (k : ℕ) (v : Fin (3 * k + 3) → ZMod 2) :
    (∀ x, v x = 1 → x ∈ r78TopSet k) ↔ ∀ a : Fin 3, r78BotVec v a = 0 := by
  constructor
  · intro hall a
    ext j
    by_contra hnz
    exact Finset.disjoint_left.mp (r78_disj_top_block k a)
      (hall _ (zmod2_eq_one_of_ne_zero hnz)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · intro hbot x hx1
    rcases r78_cov k x with hT | ⟨a, hB⟩
    · exact hT
    · rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      have h0 := congrFun (hbot a) j
      dsimp only [r78BotVec, Pi.zero_apply] at h0
      rw [h0] at hx1
      exact absurd hx1 zero_ne_one

private lemma r78_cond_long (k : ℕ) (a : Fin 3) (v : Fin (3 * k + 3) → ZMod 2) :
    ((∀ x ∈ r78TopSupp k a, v x = 1) ∧
      (∀ x ∉ r78TopSupp k a, v x = 1 → x ∈ r78Block k a)) ↔
      r78TopVec v = r78LongTop a ∧ ∀ a' ≠ a, r78BotVec v a' = 0 := by
  constructor
  · rintro ⟨hs, hrest⟩
    refine ⟨?_, fun a' hne ↦ ?_⟩
    · ext b
      rcases zmod2_eq_zero_or_one (r78LongTop a b) with hsb | hsb
      · by_contra hnz
        have hnot : r78TopCoord k b ∉ r78TopSupp k a := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨c, hc, hca⟩
          have hcb := r78TopCoord_injective k hca
          subst hcb
          have hc1 := (Finset.mem_filter.mp hc).2
          rw [hsb] at hc1
          exact zero_ne_one hc1
        have hnz' : v (r78TopCoord k b) ≠ 0 := by
          intro hz
          apply hnz
          change v (r78TopCoord k b) = r78LongTop a b
          rw [hz, hsb]
        exact Finset.disjoint_left.mp (r78_disj_top_block k a)
          (Finset.mem_image_of_mem _ (Finset.mem_univ b))
          (hrest _ hnot (zmod2_eq_one_of_ne_zero hnz'))
      · rw [hsb]
        exact hs _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb⟩, rfl⟩)
    · ext j
      by_contra hnz
      have hnot : r78BotCoord k a' j ∉ r78TopSupp k a := fun hm ↦
        Finset.disjoint_left.mp (r78TopSupp_disj_block k a a') hm
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact Finset.disjoint_left.mp (r78_disj_block_block hne)
        (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (hrest _ hnot (zmod2_eq_one_of_ne_zero hnz))
  · rintro ⟨htop, hbot⟩
    refine ⟨fun x hx ↦ ?_, fun x hnot hx1 ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      have htb : v (r78TopCoord k b) = r78LongTop a b := congrFun htop b
      rw [htb]
      exact (Finset.mem_filter.mp hb).2
    · rcases r78_cov k x with hT | ⟨a', ha'⟩
      · rcases Finset.mem_image.mp hT with ⟨b, _, rfl⟩
        have htb : r78LongTop a b = 1 := by rw [← congrFun htop b]; exact hx1
        exact absurd (Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩, rfl⟩) hnot
      · by_cases heq : a' = a
        · exact heq ▸ ha'
        · rcases Finset.mem_image.mp ha' with ⟨j, _, rfl⟩
          have hz := congrFun (hbot a' heq) j
          dsimp only [r78BotVec, Pi.zero_apply] at hz
          rw [hz] at hx1
          exact absurd hx1 zero_ne_one

private lemma r78_coeff_iff (k : ℕ) (v : Fin (3 * k + 3) → ZMod 2) :
    (wordSpaceEquiv (Fin (3 * k + 3))).symm (rateSevenEighthsPoly k) v = 1 ↔
      ((∀ a, r78BotVec v a = 0) ∧ (r78TopVec v = 0 ∨ ∑ b, r78TopVec v b = 1)) ∨
        ∃ a₀, r78BotVec v a₀ ≠ 0 ∧ (∀ a' ≠ a₀, r78BotVec v a' = 0) ∧
          r78TopVec v = r78LongTop a₀ := by
  rw [r78_poly_eq_shifted, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
    coeff_shiftedMonom_eq, ite_congr (propext (r78_cond_short k v)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hsum : (∑ a : Fin 3,
      (wordSpaceEquiv (Fin (3 * k + 3))).symm
        (monom (r78TopSupp k a) * shiftedMonom (r78Block k a)) v) =
      ∑ a : Fin 3,
        if r78TopVec v = r78LongTop a ∧ ∀ a' ≠ a, r78BotVec v a' = 0 then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coeff_shiftedMonom_mul_monom _ _ (r78TopSupp_disj_block k a a),
      ite_congr (propext (r78_cond_long k a v)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  rw [hsum]
  by_cases hbot0 : ∀ a, r78BotVec v a = 0
  · rw [ite_eq_left hbot0]
    have hbot_if : ∀ a, (r78TopVec v = r78LongTop a ∧ ∀ a' ≠ a, r78BotVec v a' = 0) ↔
        r78LongTop a = r78TopVec v := fun a ↦
      ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, fun a' _ ↦ hbot0 a'⟩⟩
    have hsum2 : (∑ a : Fin 3,
        if r78TopVec v = r78LongTop a ∧ ∀ a' ≠ a, r78BotVec v a' = 0 then (1 : ZMod 2) else 0) =
        if r78TopVec v ≠ 0 ∧ ∑ b, r78TopVec v b = 0 then 1 else 0 := by
      by_cases hmem : r78TopVec v ≠ 0 ∧ ∑ b, r78TopVec v b = 0
      · rw [ite_eq_left hmem]
        obtain ⟨a₀, ha₀⟩ := (r78_mem_range_longTop (r78TopVec v)).mpr hmem
        rw [Finset.sum_eq_single a₀]
        · rw [ite_eq_left ((hbot_if a₀).mpr ha₀)]
        · intro a _ hne
          exact ite_eq_right fun hc ↦
            hne (r78LongTop_injective (((hbot_if a).mp hc).trans ha₀.symm))
        · intro habs; exact absurd (Finset.mem_univ a₀) habs
      · rw [ite_eq_right hmem, Finset.sum_eq_zero]
        intro a _
        exact ite_eq_right fun hc ↦ hmem ((r78_mem_range_longTop _).mp ⟨a, (hbot_if a).mp hc⟩)
    rw [hsum2]
    rcases zmod2_eq_zero_or_one (∑ b, r78TopVec v b) with hw | hw
    · by_cases htz : r78TopVec v = 0
      · simp [hbot0, htz]
      · simp [hbot0, htz, hw, CharTwo.add_self_eq_zero]
    · simp [hbot0, hw]
  · rw [ite_eq_right hbot0, zero_add]
    have hex : ∃ a₀, r78BotVec v a₀ ≠ 0 := by push Not at hbot0; exact hbot0
    obtain ⟨a₀, ha₀⟩ := hex
    have hother : ∀ a ≠ a₀,
        (if r78TopVec v = r78LongTop a ∧ ∀ a' ≠ a, r78BotVec v a' = 0 then (1 : ZMod 2) else 0) =
          0 := fun a hne ↦ ite_eq_right fun h ↦ ha₀ (h.2 a₀ hne.symm)
    rw [Finset.sum_eq_single a₀ (fun a _ hne ↦ hother a hne)
      (fun habs ↦ absurd (Finset.mem_univ a₀) habs)]
    by_cases hcond : r78TopVec v = r78LongTop a₀ ∧ ∀ a' ≠ a₀, r78BotVec v a' = 0
    · rw [ite_eq_left hcond]
      simp only [true_iff]
      right
      exact ⟨a₀, ha₀, hcond.2, hcond.1⟩
    · rw [ite_eq_right hcond]
      simp only [zero_ne_one, false_iff, not_or, not_exists, not_and]
      refine ⟨fun h ↦ absurd h hbot0, fun a' ha' hrest htop ↦ ?_⟩
      by_cases heq : a' = a₀
      · subst heq; exact hcond ⟨htop, hrest⟩
      · exact ha₀ (hrest a₀ (Ne.symm heq))

/-- `0` lies in `polySupport (rateSevenEighthsPoly k)`. -/
theorem zero_mem_polySupport_rateSevenEighthsPoly (k : ℕ) :
    (0 : Fin (3 * k + 3) → ZMod 2) ∈ polySupport (rateSevenEighthsPoly k) := by
  rw [mem_polySupport_iff, r78_coeff_iff]
  left
  exact ⟨fun _ ↦ rfl, Or.inl rfl⟩

end ParityPolyRing

/-- The nonzero support set $S_k \subseteq \mathbb{F}_2^{3k+3}$ associated to
`rateSevenEighthsPoly k`. -/
noncomputable def rateSevenEighthsSet (k : ℕ) : Finset (Fin (3 * k + 3) → ZMod 2) :=
  ParityPolyRing.polySupport (ParityPolyRing.rateSevenEighthsPoly k) \ {0}

theorem rateSevenEighthsSet_def (k : ℕ) :
    rateSevenEighthsSet k =
      ParityPolyRing.polySupport (ParityPolyRing.rateSevenEighthsPoly k) \ {0} :=
  rfl

/-- `0` is not in `rateSevenEighthsSet k`. -/
theorem zero_notMem_rateSevenEighthsSet (k : ℕ) :
    (0 : Fin (3 * k + 3) → ZMod 2) ∉ rateSevenEighthsSet k := by
  simp [rateSevenEighthsSet_def]

/-- `polyOfSubset (insert 0 (rateSevenEighthsSet k)) = rateSevenEighthsPoly k`. -/
theorem ParityPolyRing.polyOfSubset_rateSevenEighthsSet (k : ℕ) :
    ParityPolyRing.polyOfSubset (insert 0 (rateSevenEighthsSet k)) =
      ParityPolyRing.rateSevenEighthsPoly k := by
  rw [rateSevenEighthsSet_def]
  exact ParityPolyRing.polyOfSubset_sdiff_zero_eq
    (ParityPolyRing.zero_mem_polySupport_rateSevenEighthsPoly k)

private lemma mem_rateSevenEighthsSet_iff (k : ℕ) (v : Fin (3 * k + 3) → ZMod 2) :
    v ∈ rateSevenEighthsSet k ↔
      ((∀ a, r78BotVec v a = 0) ∧ ∑ b, r78TopVec v b = 1) ∨
        ∃ a₀, r78BotVec v a₀ ≠ 0 ∧ (∀ a' ≠ a₀, r78BotVec v a' = 0) ∧
          r78TopVec v = r78LongTop a₀ := by
  rw [rateSevenEighthsSet_def, Finset.mem_sdiff, Finset.mem_singleton,
    ParityPolyRing.mem_polySupport_iff, ParityPolyRing.r78_coeff_iff]
  constructor
  · rintro ⟨(⟨hb, htop0 | hsum⟩ | hL), hv0⟩
    · exfalso; apply hv0
      ext x
      rcases r78_cov k x with hT | ⟨a, hB⟩
      · rcases Finset.mem_image.mp hT with ⟨b, _, rfl⟩
        exact congrFun htop0 b
      · rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
        exact congrFun (hb a) j
    · exact Or.inl ⟨hb, hsum⟩
    · exact Or.inr hL
  · rintro (⟨hb, hsum⟩ | ⟨a₀, hnz, hrest, htop⟩)
    · refine ⟨Or.inl ⟨hb, Or.inr hsum⟩, fun hv0 ↦ ?_⟩
      subst hv0; simp [r78TopVec] at hsum
    · refine ⟨Or.inr ⟨a₀, hnz, hrest, htop⟩, fun hv0 ↦ hnz ?_⟩
      subst hv0; rfl

private lemma r78TopVec_add {k : ℕ} (u v : Fin (3 * k + 3) → ZMod 2) :
    r78TopVec (u + v) = r78TopVec u + r78TopVec v := rfl

private lemma r78BotVec_add {k : ℕ} (u v : Fin (3 * k + 3) → ZMod 2) (a : Fin 3) :
    r78BotVec (u + v) a = r78BotVec u a + r78BotVec v a := rfl

private lemma r78_three_long_contradiction {k : ℕ} {w₁ w₂ w₃ : Fin (3 * k + 3) → ZMod 2}
    (hsum : w₁ + w₂ + w₃ = 0) {a₁ a₂ a₃ : Fin 3}
    (h1 : r78BotVec w₁ a₁ ≠ 0 ∧ (∀ a' ≠ a₁, r78BotVec w₁ a' = 0) ∧ r78TopVec w₁ = r78LongTop a₁)
    (h2 : r78BotVec w₂ a₂ ≠ 0 ∧ (∀ a' ≠ a₂, r78BotVec w₂ a' = 0) ∧ r78TopVec w₂ = r78LongTop a₂)
    (h3 : r78BotVec w₃ a₃ ≠ 0 ∧ (∀ a' ≠ a₃, r78BotVec w₃ a' = 0) ∧ r78TopVec w₃ = r78LongTop a₃) :
    False := by
  by_cases h12 : a₁ = a₂
  · by_cases h23 : a₂ = a₃
    · subst h12; subst h23
      have htop : r78TopVec w₁ + r78TopVec w₂ + r78TopVec w₃ = 0 := by
        rw [← r78TopVec_add, ← r78TopVec_add, hsum]; rfl
      have hself : r78LongTop a₁ + r78LongTop a₁ = 0 := by
        ext b; exact CharTwo.add_self_eq_zero _
      rw [h1.2.2, h2.2.2, h3.2.2, add_assoc, hself, add_zero] at htop
      exact r78LongTop_ne_zero a₁ htop
    · have hbot : r78BotVec w₁ a₃ + r78BotVec w₂ a₃ + r78BotVec w₃ a₃ = 0 := by
        rw [← r78BotVec_add, ← r78BotVec_add, hsum]; rfl
      rw [h1.2.1 a₃ (h12 ▸ Ne.symm h23), h2.2.1 a₃ (Ne.symm h23), zero_add, zero_add] at hbot
      exact h3.1 hbot
  · by_cases h13 : a₁ = a₃
    · have hbot : r78BotVec w₁ a₂ + r78BotVec w₂ a₂ + r78BotVec w₃ a₂ = 0 := by
        rw [← r78BotVec_add, ← r78BotVec_add, hsum]; rfl
      rw [h1.2.1 a₂ (Ne.symm h12), h3.2.1 a₂ (h13 ▸ Ne.symm h12), zero_add, add_zero] at hbot
      exact h2.1 hbot
    · have hbot : r78BotVec w₁ a₁ + r78BotVec w₂ a₁ + r78BotVec w₃ a₁ = 0 := by
        rw [← r78BotVec_add, ← r78BotVec_add, hsum]; rfl
      rw [h2.2.1 a₁ h12, h3.2.1 a₁ h13, add_zero, add_zero] at hbot
      exact h1.1 hbot

/-- No three vectors in `rateSevenEighthsSet k` sum to zero. -/
theorem rateSevenEighthsSet_sum_ne_zero (k : ℕ) :
    ∀ w₁ ∈ rateSevenEighthsSet k, ∀ w₂ ∈ rateSevenEighthsSet k, ∀ w₃ ∈ rateSevenEighthsSet k,
      w₁ + w₂ + w₃ ≠ 0 := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  have h1 := (mem_rateSevenEighthsSet_iff k w₁).mp hw₁
  have h2 := (mem_rateSevenEighthsSet_iff k w₂).mp hw₂
  have h3 := (mem_rateSevenEighthsSet_iff k w₃).mp hw₃
  have htop_sum : (∑ b, r78TopVec w₁ b) + (∑ b, r78TopVec w₂ b) + (∑ b, r78TopVec w₃ b) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ ↦ congrFun (congrArg r78TopVec hsum) b
  have hparity : ∀ w : Fin (3 * k + 3) → ZMod 2,
      (∃ a₀, r78BotVec w a₀ ≠ 0 ∧ (∀ a' ≠ a₀, r78BotVec w a' = 0) ∧
        r78TopVec w = r78LongTop a₀) → ∑ b, r78TopVec w b = 0 := by
    rintro w ⟨a₀, _, _, htop⟩
    rw [htop]
    exact r78LongTop_sum a₀
  have htwo_short_one_long : ∀ {u v w : Fin (3 * k + 3) → ZMod 2},
      ((∀ a, r78BotVec u a = 0) ∧ ∑ b, r78TopVec u b = 1) →
      ((∀ a, r78BotVec v a = 0) ∧ ∑ b, r78TopVec v b = 1) →
      (∃ a₀, r78BotVec w a₀ ≠ 0 ∧ (∀ a' ≠ a₀, r78BotVec w a' = 0) ∧ r78TopVec w = r78LongTop a₀) →
      u + v + w = 0 → False := by
    rintro u v w ⟨hu, _⟩ ⟨hv, _⟩ ⟨a₀, hw, _⟩ huvw
    have hbot : r78BotVec u a₀ + r78BotVec v a₀ + r78BotVec w a₀ = 0 := by
      rw [← r78BotVec_add, ← r78BotVec_add, huvw]; rfl
    rw [hu a₀, hv a₀, zero_add, zero_add] at hbot
    exact hw hbot
  rcases h1 with ⟨hb1, hs1⟩ | hL1 <;> rcases h2 with ⟨hb2, hs2⟩ | hL2 <;>
    rcases h3 with ⟨hb3, hs3⟩ | hL3
  · rw [hs1, hs2, hs3] at htop_sum; exact absurd htop_sum (by decide)
  · exact htwo_short_one_long ⟨hb1, hs1⟩ ⟨hb2, hs2⟩ hL3 hsum
  · exact htwo_short_one_long ⟨hb1, hs1⟩ ⟨hb3, hs3⟩ hL2 (by rw [← hsum]; abel)
  · rw [hs1, hparity w₂ hL2, hparity w₃ hL3] at htop_sum; exact absurd htop_sum (by decide)
  · exact htwo_short_one_long ⟨hb2, hs2⟩ ⟨hb3, hs3⟩ hL1 (by rw [← hsum]; abel)
  · rw [hparity w₁ hL1, hs2, hparity w₃ hL3] at htop_sum; exact absurd htop_sum (by decide)
  · rw [hparity w₁ hL1, hparity w₂ hL2, hs3] at htop_sum; exact absurd htop_sum (by decide)
  · obtain ⟨a₁, hL1'⟩ := hL1; obtain ⟨a₂, hL2'⟩ := hL2; obtain ⟨a₃, hL3'⟩ := hL3
    exact r78_three_long_contradiction hsum hL1' hL2' hL3'

/-- Any three distinct vectors in `rateSevenEighthsSet k` are linearly independent over `ZMod 2`.
-/
theorem linearIndependent_three_rateSevenEighthsSet (k : ℕ)
    {w₁ w₂ w₃ : Fin (3 * k + 3) → ZMod 2}
    (hw₁ : w₁ ∈ rateSevenEighthsSet k) (hw₂ : w₂ ∈ rateSevenEighthsSet k)
    (hw₃ : w₃ ∈ rateSevenEighthsSet k) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
    LinearIndependent (ZMod 2) ![w₁, w₂, w₃] :=
  linearIndependent_three_of_sum_ne_zero (zero_notMem_rateSevenEighthsSet k)
    (rateSevenEighthsSet_sum_ne_zero k) hw₁ hw₂ hw₃ h12 h13 h23

/-- The Cayley graph `SimpleGraph.addCayley (rateSevenEighthsSet k)` is triangle-free. -/
theorem cliqueFree_three_rateSevenEighths (k : ℕ) :
    (addCayley (rateSevenEighthsSet k : Set (Fin (3 * k + 3) → ZMod 2))).CliqueFree 3 :=
  cliqueFree_three_addCayley_of_linearIndep (zero_notMem_rateSevenEighthsSet k)
    fun _ _ _ hw₁ hw₂ hw₃ h12 h13 h23 ↦
      linearIndependent_three_rateSevenEighthsSet k hw₁ hw₂ hw₃ h12 h13 h23

/-- The code checked by `cosetParityMatrix (addCayley (rateSevenEighthsSet k))` is a binary
storage code on `addCayley (rateSevenEighthsSet k)`. -/
theorem isStorageCode_rateSevenEighths (k : ℕ) :
    IsStorageCode (addCayley (rateSevenEighthsSet k : Set (Fin (3 * k + 3) → ZMod 2)))
      ((cosetParityMatrix (addCayley (rateSevenEighthsSet k :
        Set (Fin (3 * k + 3) → ZMod 2)))).checkedBy : Set ((Fin (3 * k + 3) → ZMod 2) → ZMod 2)) :=
  isStorageCode_checkedBy_cosetParityMatrix _

/-- Linear equivalence between the rate-7/8 Cayley-graph storage code and
`annIdeal (rateSevenEighthsPoly k)`. -/
noncomputable def checkedByRateSevenEighthsEquivAnnIdeal (k : ℕ) :
    (cosetParityMatrix
      (addCayley (rateSevenEighthsSet k : Set (Fin (3 * k + 3) → ZMod 2)))).checkedBy ≃ₗ[ZMod 2]
      (ParityPolyRing.annIdeal (ParityPolyRing.rateSevenEighthsPoly k) :
        Ideal (ParityPolyRing (Fin (3 * k + 3)))) :=
  checkedByAddCayleyEquivAnnIdeal (zero_notMem_rateSevenEighthsSet k)
    (ParityPolyRing.polyOfSubset_rateSevenEighthsSet k)

namespace ParityPolyRing

/-- Repaired lower-bound ideal
`(⟨x_{3k+1}+1⟩ + ⟨x_{3k+2}+1⟩ + ⟨x_{3k+3}+1⟩) * ∏_{a=0}^2 ∑_{j=1}^k ⟨x_{ak+j}+1⟩`
in `P_{3k+3}` (correcting the literal `x_{3k} + 1` misprint in `main.tex` line 334). -/
noncomputable def rateSevenEighthsIdeal (k : ℕ) : Ideal (ParityPolyRing (Fin (3 * k + 3))) :=
  (Ideal.span {genX ⟨3 * k, by omega⟩ + 1} + Ideal.span {genX ⟨3 * k + 1, by omega⟩ + 1} +
      Ideal.span {genX ⟨3 * k + 2, by omega⟩ + 1}) *
    (∑ j : Fin k, Ideal.span {genX ⟨j.1, by omega⟩ + 1}) *
    (∑ j : Fin k, Ideal.span {genX ⟨k + j.1, by omega⟩ + 1}) *
    (∑ j : Fin k, Ideal.span {genX ⟨2 * k + j.1, by omega⟩ + 1})

theorem rateSevenEighthsIdeal_def (k : ℕ) :
    rateSevenEighthsIdeal k =
      (Ideal.span {genX ⟨3 * k, by omega⟩ + 1} + Ideal.span {genX ⟨3 * k + 1, by omega⟩ + 1} +
          Ideal.span {genX ⟨3 * k + 2, by omega⟩ + 1}) *
        (∑ j : Fin k, Ideal.span {genX ⟨j.1, by omega⟩ + 1}) *
        (∑ j : Fin k, Ideal.span {genX ⟨k + j.1, by omega⟩ + 1}) *
        (∑ j : Fin k, Ideal.span {genX ⟨2 * k + j.1, by omega⟩ + 1}) :=
  rfl

private def r78Vars (k : ℕ) : Option (Fin 3) → Finset (Fin (3 * k + 3))
  | none => r78TopSet k
  | some a => r78Block k a

private lemma r78Vars_pairwise_disjoint (k : ℕ) :
    ((Finset.univ : Finset (Option (Fin 3))) : Set (Option (Fin 3))).Pairwise
      (Function.onFun Disjoint (r78Vars k)) := by
  intro a _ b _ hab
  rcases a with _ | i <;> rcases b with _ | j
  · exact absurd rfl hab
  · exact r78_disj_top_block k j
  · exact (r78_disj_top_block k i).symm
  · exact r78_disj_block_block fun hij ↦ hab (congrArg some hij)

private lemma r78_ideal_eq_prod (k : ℕ) :
    rateSevenEighthsIdeal k =
      ∏ o : Option (Fin 3), ∑ j ∈ r78Vars k o, Ideal.span {genX j + 1} := by
  have ht0 : (⟨3 * k, by omega⟩ : Fin (3 * k + 3)) = r78TopCoord k 0 :=
    Fin.ext (by simp [r78TopCoord])
  have ht1 : (⟨3 * k + 1, by omega⟩ : Fin (3 * k + 3)) = r78TopCoord k 1 :=
    Fin.ext (by simp [r78TopCoord])
  have ht2 : (⟨3 * k + 2, by omega⟩ : Fin (3 * k + 3)) = r78TopCoord k 2 :=
    Fin.ext (by simp [r78TopCoord])
  have hT : Ideal.span {genX (r78TopCoord k 0) + 1} + Ideal.span {genX (r78TopCoord k 1) + 1} +
      Ideal.span {genX (r78TopCoord k 2) + 1} =
      ∑ j ∈ r78TopSet k, Ideal.span {genX j + 1} := by
    change Ideal.span {genX (r78TopCoord k 0) + 1} + Ideal.span {genX (r78TopCoord k 1) + 1} +
        Ideal.span {genX (r78TopCoord k 2) + 1} =
      ∑ j ∈ Finset.univ.image (r78TopCoord k), Ideal.span {genX j + 1}
    rw [← sum_span_genX_add_one_image (r78TopCoord k), Fin.sum_univ_three]
  have hblk : ∀ a : Fin 3, (∑ j : Fin k, Ideal.span {genX (r78BotCoord k a j) + 1}) =
      ∑ j ∈ r78Block k a, Ideal.span {genX j + 1} := fun a ↦
    sum_span_genX_add_one_image (r78BotCoord k a)
  have h0 : (∑ j : Fin k, Ideal.span {genX (⟨j.1, by omega⟩ : Fin (3 * k + 3)) + 1}) =
      ∑ j ∈ r78Block k 0, Ideal.span {genX j + 1} := by
    rw [← hblk 0]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (⟨j.1, by omega⟩ : Fin (3 * k + 3)) = r78BotCoord k 0 j :=
      Fin.ext (by dsimp only [r78BotCoord]; omega)
    rw [hj]
  have h1 : (∑ j : Fin k, Ideal.span {genX (⟨k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1}) =
      ∑ j ∈ r78Block k 1, Ideal.span {genX j + 1} := by
    rw [← hblk 1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (⟨k + j.1, by omega⟩ : Fin (3 * k + 3)) = r78BotCoord k 1 j :=
      Fin.ext (by dsimp only [r78BotCoord]; omega)
    rw [hj]
  have h2 : (∑ j : Fin k, Ideal.span {genX (⟨2 * k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1}) =
      ∑ j ∈ r78Block k 2, Ideal.span {genX j + 1} := by
    rw [← hblk 2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (⟨2 * k + j.1, by omega⟩ : Fin (3 * k + 3)) = r78BotCoord k 2 j :=
      Fin.ext (by dsimp only [r78BotCoord]; omega)
    rw [hj]
  rw [rateSevenEighthsIdeal_def, ht0, ht1, ht2, hT, h0, h1, h2, Fintype.prod_option,
    Fin.prod_univ_three]
  dsimp only [r78Vars]
  ring

private lemma genX_add_one_mul_shiftedMonom {ι : Type*}
    {i : ι} {s : Finset ι} (hi : i ∈ s) :
    (genX i + 1) * shiftedMonom s = 0 := by
  classical
  rw [shiftedMonom_def, ← Finset.mul_prod_erase s _ hi, ← mul_assoc, ← sq, genX_add_one_sq,
    zero_mul]

/-- Repaired Theorem `constrution` ideal inclusion:
`rateSevenEighthsIdeal k ≤ annIdeal (rateSevenEighthsPoly k)`. -/
theorem rateSevenEighths_ideal_inclusion (k : ℕ) :
    rateSevenEighthsIdeal k ≤ annIdeal (rateSevenEighthsPoly k) := by
  rw [r78_ideal_eq_prod]
  refine prod_sum_span_le_annIdeal Finset.univ (r78Vars k) (rateSevenEighthsPoly k) fun g hg ↦ ?_
  have hT : g none ∈ r78TopSet k := hg none (Finset.mem_univ _)
  have hB : ∀ a : Fin 3, g (some a) ∈ r78Block k a := fun a ↦ hg (some a) (Finset.mem_univ _)
  rw [Fintype.prod_option, Fin.prod_univ_three, r78_poly_eq_shifted, mul_add]
  have hs : (genX (g none) + 1) * ((genX (g (some 0)) + 1) *
      (genX (g (some 1)) + 1) * (genX (g (some 2)) + 1)) *
      shiftedMonom (r78TopSet k) = 0 := by
    calc _ = ((genX (g none) + 1) * shiftedMonom (r78TopSet k)) *
          ((genX (g (some 0)) + 1) * (genX (g (some 1)) + 1) * (genX (g (some 2)) + 1)) := by
            ring
      _ = 0 := by rw [genX_add_one_mul_shiftedMonom hT, zero_mul]
  have hlong : (genX (g none) + 1) * ((genX (g (some 0)) + 1) *
      (genX (g (some 1)) + 1) * (genX (g (some 2)) + 1)) *
      (∑ a : Fin 3, monom (r78TopSupp k a) * shiftedMonom (r78Block k a)) = 0 := by
    rw [Finset.mul_sum, Fin.sum_univ_three]
    have hp0 : (genX (g none) + 1) * ((genX (g (some 0)) + 1) *
        (genX (g (some 1)) + 1) * (genX (g (some 2)) + 1)) *
        (monom (r78TopSupp k 0) * shiftedMonom (r78Block k 0)) = 0 := by
      calc _ = ((genX (g (some 0)) + 1) * shiftedMonom (r78Block k 0)) *
            ((genX (g none) + 1) * (genX (g (some 1)) + 1) * (genX (g (some 2)) + 1) *
              monom (r78TopSupp k 0)) := by ring
        _ = 0 := by rw [genX_add_one_mul_shiftedMonom (hB 0), zero_mul]
    have hp1 : (genX (g none) + 1) * ((genX (g (some 0)) + 1) *
        (genX (g (some 1)) + 1) * (genX (g (some 2)) + 1)) *
        (monom (r78TopSupp k 1) * shiftedMonom (r78Block k 1)) = 0 := by
      calc _ = ((genX (g (some 1)) + 1) * shiftedMonom (r78Block k 1)) *
            ((genX (g none) + 1) * (genX (g (some 0)) + 1) * (genX (g (some 2)) + 1) *
              monom (r78TopSupp k 1)) := by ring
        _ = 0 := by rw [genX_add_one_mul_shiftedMonom (hB 1), zero_mul]
    have hp2 : (genX (g none) + 1) * ((genX (g (some 0)) + 1) *
        (genX (g (some 1)) + 1) * (genX (g (some 2)) + 1)) *
        (monom (r78TopSupp k 2) * shiftedMonom (r78Block k 2)) = 0 := by
      calc _ = ((genX (g (some 2)) + 1) * shiftedMonom (r78Block k 2)) *
            ((genX (g none) + 1) * (genX (g (some 0)) + 1) * (genX (g (some 1)) + 1) *
              monom (r78TopSupp k 2)) := by ring
        _ = 0 := by rw [genX_add_one_mul_shiftedMonom (hB 2), zero_mul]
    rw [hp0, hp1, hp2, add_zero, add_zero]
  rw [hs, hlong, zero_add]

/-- Ideal rate of `rateSevenEighthsIdeal k` equals `(7 / 8) * (1 - 1 / 2 ^ k) ^ 3`. -/
theorem idealRate_rateSevenEighthsIdeal (k : ℕ) :
    idealRate (rateSevenEighthsIdeal k) = (7 / 8 : ℝ) * (1 - 1 / (2 : ℝ) ^ k) ^ 3 := by
  have hfin : Finite (Fin (3 * k + 3)) := inferInstance
  rw [r78_ideal_eq_prod, idealRate_prod_sum_span_genX_add_one_eq Finset.univ (r78Vars k)
    (r78Vars_pairwise_disjoint k), Fintype.prod_option, Fin.prod_univ_three]
  dsimp only [r78Vars]
  rw [r78TopSet_card, r78Block_card, r78Block_card, r78Block_card]
  norm_num
  ring

end ParityPolyRing

/-- Theorem `constrution` (rate bounds): for every `k`,
`(7 / 8) * (1 - 2 ^ (-k)) ^ 3 ≤ R(C_k) ≤ 7 / 8`. -/
theorem rateSevenEighths_rate_bounds (k : ℕ) :
    (7 / 8 : ℝ) * (1 - 1 / (2 : ℝ) ^ k) ^ 3 ≤
      codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (rateSevenEighthsSet k : Set (Fin (3 * k + 3) → ZMod 2)))).checkedBy ∧
    codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (rateSevenEighthsSet k : Set (Fin (3 * k + 3) → ZMod 2)))).checkedBy ≤
      7 / 8 := by
  rw [codeRate_checkedBy_addCayley_eq_idealRate_annIdeal (zero_notMem_rateSevenEighthsSet k)
    (ParityPolyRing.polyOfSubset_rateSevenEighthsSet k)]
  constructor
  · rw [← ParityPolyRing.idealRate_rateSevenEighthsIdeal k]
    exact ParityPolyRing.idealRate_mono (ParityPolyRing.rateSevenEighths_ideal_inclusion k)
  · rw [← ParityPolyRing.polyOfSubset_rateSevenEighthsSet k]
    let T : Finset (Fin (3 * k + 3)) := r78TopSet k
    have hT_card : T.card = 3 := r78TopSet_card k
    let topAll : Fin (3 * k + 3) → ZMod 2 := fun i ↦ if i ∈ T then 1 else 0
    have hfilt : ((insert 0 (rateSevenEighthsSet k)).filter fun w ↦ ∀ i ∈ T, w i = 1) =
        {topAll} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hw, hwT⟩
        · have h0 := hwT (r78TopCoord k 0) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          simp at h0
        · have htop_all : ∀ b : Fin 3, w (r78TopCoord k b) = 1 := fun b ↦
            hwT (r78TopCoord k b) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rcases (mem_rateSevenEighthsSet_iff k w).mp hw with ⟨hb, _⟩ | ⟨a₀, _, _, htop⟩
          · ext i
            rcases r78_cov k i with hiT | ⟨a, hiB⟩
            · simp only [T, topAll, hiT, ite_true]
              rcases Finset.mem_image.mp hiT with ⟨b, _, rfl⟩
              exact htop_all b
            · have hinT : i ∉ T := Finset.disjoint_right.mp (r78_disj_top_block k a) hiB
              dsimp only [topAll]
              rw [ite_eq_right hinT]
              rcases Finset.mem_image.mp hiB with ⟨j, _, rfl⟩
              exact congrFun (hb a) j
          · exfalso
            have hs : ∑ b : Fin 3, r78LongTop a₀ b = 1 := by
              rw [← htop]
              simp only [r78TopVec, htop_all]
              decide
            exact one_ne_zero (hs.symm.trans (r78LongTop_sum a₀))
      · rintro rfl
        refine ⟨Or.inr ((mem_rateSevenEighthsSet_iff k topAll).mpr (Or.inl ⟨fun a ↦ ?_, ?_⟩)),
          fun i hi ↦ by simp [topAll, hi]⟩
        · ext j
          have hinT : r78BotCoord k a j ∉ T :=
            Finset.disjoint_right.mp (r78_disj_top_block k a)
              (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          simp [r78BotVec, topAll, hinT]
        · have hall : ∀ b : Fin 3, topAll (r78TopCoord k b) = 1 := fun b ↦ by
            simp [topAll, T, r78TopSet]
          simp only [r78TopVec, hall]
          decide
    have hodd :
        Odd (((insert 0 (rateSevenEighthsSet k)).filter fun w ↦ ∀ i ∈ T, w i = 1).card) := by
      rw [hfilt, Finset.card_singleton]; exact odd_one
    have hle := ParityPolyRing.codeRate_annIdeal_le_of_odd_inter (insert 0 (rateSevenEighthsSet k))
      T hodd
    rw [← ParityPolyRing.idealRate_def, hT_card] at hle
    linarith

/-- Theorem `constrution` (asymptotic rate): `R(C_k) → 7 / 8` as `k → ∞`. -/
theorem tendsto_codeRate_rateSevenEighths :
    Tendsto
      (fun k ↦ codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (rateSevenEighthsSet k : Set (Fin (3 * k + 3) → ZMod 2)))).checkedBy)
      atTop (𝓝 (7 / 8 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k ↦ (7 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ^ 3)
    (h := fun _ ↦ (7 / 8 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hhalf : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow : Tendsto (fun k : ℕ ↦ (1 - (1 / 2 : ℝ) ^ k) ^ 3) atTop (𝓝 (((1 : ℝ) - 0) ^ 3)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hhalf).pow 3
    have hmul : Tendsto (fun k : ℕ ↦ (7 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ^ 3) atTop
        (𝓝 ((7 / 8 : ℝ) * ((1 : ℝ) - 0) ^ 3)) := hpow.const_mul (7 / 8 : ℝ)
    simpa only [sub_zero, one_pow, mul_one] using hmul
  · filter_upwards with k
    simpa [one_div] using (rateSevenEighths_rate_bounds k).1
  · filter_upwards with k
    exact (rateSevenEighths_rate_bounds k).2

section ErratumLiteralIdeal

namespace ParityPolyRing

/-- Literal RHS ideal displayed in `main.tex` line 334, where the
first summand uses `x_{3k} + 1` (`⟨3 * k - 1, _⟩`) instead of `x_{3k+1} + 1` (`⟨3 * k, _⟩`). -/
noncomputable def rateSevenEighthsLiteralIdeal (k : ℕ) :
    Ideal (ParityPolyRing (Fin (3 * k + 3))) :=
  (Ideal.span {genX ⟨3 * k - 1, by omega⟩ + 1} + Ideal.span {genX ⟨3 * k + 1, by omega⟩ + 1} +
      Ideal.span {genX ⟨3 * k + 2, by omega⟩ + 1}) *
    (∑ j : Fin k, Ideal.span {genX ⟨j.1, by omega⟩ + 1}) *
    (∑ j : Fin k, Ideal.span {genX ⟨k + j.1, by omega⟩ + 1}) *
    (∑ j : Fin k, Ideal.span {genX ⟨2 * k + j.1, by omega⟩ + 1})

theorem rateSevenEighthsLiteralIdeal_def (k : ℕ) :
    rateSevenEighthsLiteralIdeal k =
      (Ideal.span {genX ⟨3 * k - 1, by omega⟩ + 1} + Ideal.span {genX ⟨3 * k + 1, by omega⟩ + 1} +
          Ideal.span {genX ⟨3 * k + 2, by omega⟩ + 1}) *
        (∑ j : Fin k, Ideal.span {genX ⟨j.1, by omega⟩ + 1}) *
        (∑ j : Fin k, Ideal.span {genX ⟨k + j.1, by omega⟩ + 1}) *
        (∑ j : Fin k, Ideal.span {genX ⟨2 * k + j.1, by omega⟩ + 1}) :=
  rfl

private lemma mem_sum_span_of_index {k : ℕ} (f : Fin k → Fin (3 * k + 3)) (j : Fin k) :
    genX (f j) + 1 ∈ ∑ i : Fin k, Ideal.span {genX (f i) + 1} :=
  (Finset.single_le_sum (f := fun i : Fin k ↦ Ideal.span {genX (f i) + 1}) (fun _ _ ↦ bot_le)
    (Finset.mem_univ j)) (Ideal.subset_span rfl)

/-- Erratum counterexample for all `k ≥ 2`: the literal lower-bound ideal from line 334 of
`main.tex` fails to lie in `annIdeal (rateSevenEighthsPoly k)`, witnessed by
`g = (x_{3k} + 1)(x_1 + 1)(x_{k+1} + 1)(x_{2k+1} + 1)`. -/
theorem rateSevenEighths_literalIdeal_not_le_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ (rateSevenEighthsLiteralIdeal k ≤ annIdeal (rateSevenEighthsPoly k)) := by
  intro hle
  let iL : Fin (3 * k + 3) := ⟨3 * k - 1, by omega⟩
  let j0 : Fin k := ⟨0, by omega⟩
  let i0 : Fin (3 * k + 3) := r78BotCoord k 0 j0
  let i1 : Fin (3 * k + 3) := r78BotCoord k 1 j0
  let i2 : Fin (3 * k + 3) := r78BotCoord k 2 j0
  let g : ParityPolyRing (Fin (3 * k + 3)) :=
    (genX iL + 1) * (genX i0 + 1) * (genX i1 + 1) * (genX i2 + 1)
  have hg_mem : g ∈ rateSevenEighthsLiteralIdeal k := by
    rw [rateSevenEighthsLiteralIdeal_def]
    have hL : genX iL + 1 ∈ Ideal.span {genX (⟨3 * k - 1, by omega⟩ : Fin (3 * k + 3)) + 1} +
        Ideal.span {genX (⟨3 * k + 1, by omega⟩ : Fin (3 * k + 3)) + 1} +
        Ideal.span {genX (⟨3 * k + 2, by omega⟩ : Fin (3 * k + 3)) + 1} :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span rfl))
    have h0 : genX i0 + 1 ∈
        ∑ j : Fin k, Ideal.span {genX (⟨j.1, by omega⟩ : Fin (3 * k + 3)) + 1} := by
      have hm := mem_sum_span_of_index (r78BotCoord k 0) j0
      have hsum : (∑ j : Fin k, Ideal.span {genX (r78BotCoord k 0 j) + 1}) =
          ∑ j : Fin k, Ideal.span {genX (⟨j.1, by omega⟩ : Fin (3 * k + 3)) + 1} :=
        Finset.sum_congr rfl fun j _ ↦ by
          have : r78BotCoord k 0 j = ⟨j.1, by omega⟩ := Fin.ext (by dsimp only [r78BotCoord]; omega)
          rw [this]
      rwa [← hsum]
    have h1 : genX i1 + 1 ∈
        ∑ j : Fin k, Ideal.span {genX (⟨k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1} := by
      have hm := mem_sum_span_of_index (r78BotCoord k 1) j0
      have hsum : (∑ j : Fin k, Ideal.span {genX (r78BotCoord k 1 j) + 1}) =
          ∑ j : Fin k, Ideal.span {genX (⟨k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1} :=
        Finset.sum_congr rfl fun j _ ↦ by
          have : r78BotCoord k 1 j = ⟨k + j.1, by omega⟩ :=
            Fin.ext (by dsimp only [r78BotCoord]; omega)
          rw [this]
      rwa [← hsum]
    have h2 : genX i2 + 1 ∈
        ∑ j : Fin k, Ideal.span {genX (⟨2 * k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1} := by
      have hm := mem_sum_span_of_index (r78BotCoord k 2) j0
      have hsum : (∑ j : Fin k, Ideal.span {genX (r78BotCoord k 2 j) + 1}) =
          ∑ j : Fin k, Ideal.span {genX (⟨2 * k + j.1, by omega⟩ : Fin (3 * k + 3)) + 1} :=
        Finset.sum_congr rfl fun j _ ↦ by
          have : r78BotCoord k 2 j = ⟨2 * k + j.1, by omega⟩ :=
            Fin.ext (by dsimp only [r78BotCoord]; omega)
          rw [this]
      rwa [← hsum]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul hL h0) h1) h2
  have hg_ann : g * rateSevenEighthsPoly k = 0 := (mem_annIdeal_iff _ _).mp (hle hg_mem)
  have hi0_mem : i0 ∈ r78Block k 0 := Finset.mem_image_of_mem _ (Finset.mem_univ j0)
  have hi1_mem : i1 ∈ r78Block k 1 := Finset.mem_image_of_mem _ (Finset.mem_univ j0)
  have hi2_mem : i2 ∈ r78Block k 2 := Finset.mem_image_of_mem _ (Finset.mem_univ j0)
  have hk0 : (genX i0 + 1) * shiftedMonom (r78Block k 0) = 0 :=
    genX_add_one_mul_shiftedMonom hi0_mem
  have hk1 : (genX i1 + 1) * shiftedMonom (r78Block k 1) = 0 :=
    genX_add_one_mul_shiftedMonom hi1_mem
  have hk2 : (genX i2 + 1) * shiftedMonom (r78Block k 2) = 0 :=
    genX_add_one_mul_shiftedMonom hi2_mem
  have hlong : g * (∑ a : Fin 3, monom (r78TopSupp k a) * shiftedMonom (r78Block k a)) = 0 := by
    rw [Finset.mul_sum, Fin.sum_univ_three]
    have hp0 : g * (monom (r78TopSupp k 0) * shiftedMonom (r78Block k 0)) = 0 := by
      calc _ = ((genX i0 + 1) * shiftedMonom (r78Block k 0)) *
            ((genX iL + 1) * (genX i1 + 1) * (genX i2 + 1) * monom (r78TopSupp k 0)) := by
              dsimp only [g]; ring
        _ = 0 := by rw [hk0, zero_mul]
    have hp1 : g * (monom (r78TopSupp k 1) * shiftedMonom (r78Block k 1)) = 0 := by
      calc _ = ((genX i1 + 1) * shiftedMonom (r78Block k 1)) *
            ((genX iL + 1) * (genX i0 + 1) * (genX i2 + 1) * monom (r78TopSupp k 1)) := by
              dsimp only [g]; ring
        _ = 0 := by rw [hk1, zero_mul]
    have hp2 : g * (monom (r78TopSupp k 2) * shiftedMonom (r78Block k 2)) = 0 := by
      calc _ = ((genX i2 + 1) * shiftedMonom (r78Block k 2)) *
            ((genX iL + 1) * (genX i0 + 1) * (genX i1 + 1) * monom (r78TopSupp k 2)) := by
              dsimp only [g]; ring
        _ = 0 := by rw [hk2, zero_mul]
    rw [hp0, hp1, hp2, add_zero, add_zero]
  rw [r78_poly_eq_shifted, mul_add, hlong, add_zero] at hg_ann
  let S_g : Finset (Fin (3 * k + 3)) := {iL, i0, i1, i2}
  have h0_val : i0.1 = 0 := by simp [i0, r78BotCoord, j0]
  have h1_val : i1.1 = k := by simp [i1, r78BotCoord, j0]
  have h2_val : i2.1 = 2 * k := by simp [i2, r78BotCoord, j0]
  have hL_val : iL.1 = 3 * k - 1 := rfl
  have hne_01 : i0 ≠ i1 := Fin.val_ne_iff.mp (by omega)
  have hne_02 : i0 ≠ i2 := Fin.val_ne_iff.mp (by omega)
  have hne_12 : i1 ≠ i2 := Fin.val_ne_iff.mp (by omega)
  have hne_L0 : iL ≠ i0 := Fin.val_ne_iff.mp (by omega)
  have hne_L1 : iL ≠ i1 := Fin.val_ne_iff.mp (by omega)
  have hne_L2 : iL ≠ i2 := Fin.val_ne_iff.mp (by omega)
  have hg_eq : g = shiftedMonom S_g := by
    rw [shiftedMonom_def]
    simp only [S_g]
    rw [Finset.prod_insert (by simp [hne_L0, hne_L1, hne_L2]),
      Finset.prod_insert (by simp [hne_01, hne_02]), Finset.prod_pair hne_12]
    dsimp only [g]; ring
  have hdisj : Disjoint S_g (r78TopSet k) := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    rcases Finset.mem_image.mp hxt with ⟨b, _, rfl⟩
    simp only [S_g, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with heq | heq | heq | heq
    · have hv := congrArg (Fin.val (n := 3 * k + 3)) heq
      dsimp only [r78TopCoord] at hv; omega
    · have hv := congrArg (Fin.val (n := 3 * k + 3)) heq
      dsimp only [r78TopCoord] at hv; omega
    · have hv := congrArg (Fin.val (n := 3 * k + 3)) heq
      dsimp only [r78TopCoord] at hv; omega
    · have hv := congrArg (Fin.val (n := 3 * k + 3)) heq
      dsimp only [r78TopCoord] at hv; omega
  rw [hg_eq, shiftedMonom_mul_shiftedMonom, ite_eq_left hdisj] at hg_ann
  exact shiftedMonom_ne_zero (S_g ∪ r78TopSet k) hg_ann

/-- Concrete `k = 2` erratum witness in `P_9`: the literal ideal from `main.tex` line 334 is not
contained in `annIdeal (rateSevenEighthsPoly 2)`. -/
theorem rateSevenEighths_literalIdeal_not_le_two :
    ¬ (rateSevenEighthsLiteralIdeal 2 ≤ annIdeal (rateSevenEighthsPoly 2)) :=
  rateSevenEighths_literalIdeal_not_le_of_two_le (by decide)

end ParityPolyRing

end ErratumLiteralIdeal

section Witnesses

/-- Concrete `k = 1` intended-domain witness in `P_6`: `rateSevenEighthsSet 1` defines a storage
code on a triangle-free Cayley graph of `F₂^6` with rate in `[7/64, 7/8]`. -/
theorem rateSevenEighths_k1_witness :
    (addCayley (rateSevenEighthsSet 1 : Set (Fin 6 → ZMod 2))).CliqueFree 3 ∧
      IsStorageCode (addCayley (rateSevenEighthsSet 1 : Set (Fin 6 → ZMod 2)))
        ((cosetParityMatrix (addCayley (rateSevenEighthsSet 1 :
          Set (Fin 6 → ZMod 2)))).checkedBy : Set ((Fin 6 → ZMod 2) → ZMod 2)) ∧
      (7 / 64 : ℝ) ≤ codeRate (ZMod 2)
        (cosetParityMatrix (addCayley (rateSevenEighthsSet 1 :
          Set (Fin 6 → ZMod 2)))).checkedBy ∧
      codeRate (ZMod 2)
        (cosetParityMatrix (addCayley (rateSevenEighthsSet 1 :
          Set (Fin 6 → ZMod 2)))).checkedBy ≤ 7 / 8 := by
  have hb := rateSevenEighths_rate_bounds 1
  rw [show (7 / 8 : ℝ) * (1 - 1 / (2 : ℝ) ^ 1) ^ 3 = 7 / 64 by norm_num] at hb
  exact ⟨cliqueFree_three_rateSevenEighths 1, isStorageCode_rateSevenEighths 1, hb.1, hb.2⟩

end Witnesses

end Papers.arxiv_2301_01668
