module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11476.FoxEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fox's Single-Triple Relative Entropy Increment Lemma

Proves Fox's single-triple relative entropy increment lemma (`fox_single_triple_increment`)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): if three
nonempty finite parts `(X, Y, Z)` have pairwise densities `d_XY, d_YZ, d_ZX ≥ γ > 0` and triangle
density at most `2^(-30) * d_XY * d_YZ * d_ZX`, then there exist partitions of `X, Y, Z` into at
most `2^(⌈16 / γ²⌉ + 1)` parts each whose total relative entropy drop is at least `2^(-45)`.
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Real
open scoped BigOperators

/-! ### Fox's Single-Triple Relative Entropy Increment Lemma -/

section SingleTriple

/-- Exponential-decay helper: `(1 - t)^s ≤ exp(-s * t)` for `t ≤ 1`. -/
private theorem one_sub_pow_le_exp_neg_mul {t : ℝ} (ht1 : t ≤ 1) (s : ℕ) :
    (1 - t) ^ s ≤ Real.exp (-(s : ℝ) * t) := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t); linarith
  calc (1 - t) ^ s ≤ (Real.exp (-t)) ^ s := pow_le_pow_left₀ (by linarith) h1 s
    _ = Real.exp (-(s : ℝ) * t) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Bernoulli-type lower bound: `1 - (1 - p)^r ≥ r * p / 2` whenever `0 ≤ p ≤ 1` and
`r * p ≤ 1`. -/
private theorem one_sub_one_sub_pow_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {r : ℕ}
    (hrp : (r : ℝ) * p ≤ 1) :
    (r : ℝ) * p / 2 ≤ 1 - (1 - p) ^ r := by
  have h1 := one_sub_pow_le_exp_neg_mul hp1 r
  have hexp_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp (-u) ≤ 1 - u / 2 := by
    intro u hu0 hu1
    have hpoly : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have := Real.sum_le_exp_of_nonneg hu0 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one] at this
      linarith
    have hprod : 1 ≤ (1 - u / 2) * Real.exp u := by
      have h2 : 1 ≤ (1 - u / 2) * (1 + u + u ^ 2 / 2) := by
        have : (1 - u / 2) * (1 + u + u ^ 2 / 2) - 1 = u / 2 * (1 - u ^ 2 / 2) := by ring
        nlinarith [sq_nonneg u]
      exact h2.trans (mul_le_mul_of_nonneg_left hpoly (by linarith))
    have hpos : 0 < Real.exp u := Real.exp_pos u
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' hpos]
    linarith
  have h2 := hexp_le ((r : ℝ) * p) (by positivity) hrp
  have h3 : (1 - p) ^ r ≤ 1 - (r : ℝ) * p / 2 := by
    have heq : -(r : ℝ) * p = -((r : ℝ) * p) := by ring
    rw [heq] at h1
    exact h1.trans h2
  linarith

/-- Fiberwise edge count over `univ ×ˢ S` equals the sum of left-neighborhood sizes. -/
private theorem card_univ_prod_filter_eq_sum {A B : Type*} [Fintype A]
    (E : A → B → Prop) [DecidableRel E] (S : Finset B) :
    ((((Finset.univ : Finset A) ×ˢ S).filter fun p => E p.1 p.2).card : ℝ) =
      ∑ b ∈ S, (((Finset.univ : Finset A).filter fun a => E a b).card : ℝ) := by
  classical
  have hnat : (((Finset.univ : Finset A) ×ˢ S).filter fun p => E p.1 p.2).card =
      ∑ b ∈ S, ((Finset.univ : Finset A).filter fun a => E a b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := S) fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).2]
    refine Finset.sum_congr rfl fun b hb => ?_
    refine Finset.card_bij (fun p _ => p.1)
      (fun p hp => by
        simp only [mem_filter, mem_product, mem_univ, true_and] at hp
        exact mem_filter.mpr ⟨mem_univ _, hp.2 ▸ hp.1.2⟩)
      (fun p₁ hp₁ p₂ hp₂ h1 => by
        have h2 := (mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm
        exact Prod.ext h1 h2)
      (fun a ha => ⟨(a, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, hb⟩,
        (mem_filter.mp ha).2⟩, rfl⟩, rfl⟩)
  exact_mod_cast hnat

/-- Fiberwise edge count over `S ×ˢ univ` equals the sum of right-neighborhood sizes. -/
private theorem card_prod_univ_filter_eq_sum {A B : Type*} [Fintype B]
    (E : A → B → Prop) [DecidableRel E] (S : Finset A) :
    (((S ×ˢ (Finset.univ : Finset B)).filter fun p => E p.1 p.2).card : ℝ) =
      ∑ a ∈ S, (((Finset.univ : Finset B).filter fun b => E a b).card : ℝ) := by
  classical
  have hnat : ((S ×ˢ (Finset.univ : Finset B)).filter fun p => E p.1 p.2).card =
      ∑ a ∈ S, ((Finset.univ : Finset B).filter fun b => E a b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).1]
    refine Finset.sum_congr rfl fun a ha => ?_
    refine Finset.card_bij (fun p _ => p.2)
      (fun p hp => by
        simp only [mem_filter, mem_product, mem_univ] at hp
        exact mem_filter.mpr ⟨mem_univ _, hp.2 ▸ hp.1.2⟩)
      (fun p₁ hp₁ p₂ hp₂ h2 => by
        have h1 := (mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm
        exact Prod.ext h1 h2)
      (fun b hb => ⟨(a, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_univ _⟩,
        (mem_filter.mp hb).2⟩, rfl⟩, rfl⟩)
  exact_mod_cast hnat

/-- Summing a function of a single coordinate `r` over all `s`-tuples `Fin s → α` multiplies the
sum over `α` by `|α|^s / |α|` (for nonempty `α`). -/
private theorem sum_pi_eval_eq {α : Type*} [Fintype α] [Nonempty α] (s : ℕ) (r : Fin s)
    (f : α → ℝ) :
    ∑ v : Fin s → α, f (v r) =
      ((Fintype.card (Fin s → α) : ℝ) / (Fintype.card α : ℝ)) * ∑ a : α, f a := by
  classical
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin s → α => v r)
    (t := (Finset.univ : Finset α)) fun _ _ => mem_univ _]
  have hfib : ∀ a : α,
      ((Finset.univ.filter fun v : Fin s → α => v r = a).card : ℝ) =
        (Fintype.card (Fin s → α) : ℝ) / (Fintype.card α : ℝ) := fun a => by
    have hcard : (Finset.univ.filter fun v : Fin s → α => v r = a).card * Fintype.card α =
        Fintype.card (Fin s → α) := by
      have heq := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin s → α)))
        (t := Finset.univ) (f := fun v => v r) fun _ _ => mem_univ _
      have hconst : ∀ a' : α,
          (Finset.univ.filter fun v : Fin s → α => v r = a').card =
          (Finset.univ.filter fun v : Fin s → α => v r = a).card := fun a' =>
        Finset.card_bij (fun v _ => Function.update v r a)
          (fun v _ => mem_filter.mpr ⟨mem_univ _, by simp⟩)
          (fun v₁ h₁ v₂ h₂ hEq => funext fun j => by
            by_cases hj : j = r
            · subst hj; exact (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
            · have := congrFun hEq j; simpa [Function.update, hj] using this)
          (fun v hv => ⟨Function.update v r a', mem_filter.mpr ⟨mem_univ _, by simp⟩, by
            ext j; by_cases hj : j = r
            · subst hj; simpa [Function.update] using (mem_filter.mp hv).2.symm
            · simp [Function.update, hj]⟩)
      rw [Finset.sum_congr rfl fun a' _ => hconst a', Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm] at heq
      simpa [Finset.card_univ] using heq.symm
    have hR : ((Finset.univ.filter fun v : Fin s → α => v r = a).card : ℝ) *
        (Fintype.card α : ℝ) = (Fintype.card (Fin s → α) : ℝ) := by exact_mod_cast hcard
    exact (eq_div_iff hα_pos.ne').mpr hR
  calc ∑ a : α, ∑ v ∈ Finset.univ.filter (fun v : Fin s → α => v r = a), f (v r)
      = ∑ a : α, ((Finset.univ.filter fun v : Fin s → α => v r = a).card : ℝ) * f a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2],
          Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card (Fin s → α) : ℝ) / (Fintype.card α : ℝ)) * ∑ a : α, f a := by
        simp_rw [hfib, ← Finset.mul_sum]

/-- Target relative-entropy-increment partition property for Fox's single-triple lemma. -/
private def HasFoxIncrement {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (EXY : X → Y → Prop) (EYZ : Y → Z → Prop) (EZX : Z → X → Prop)
    [DecidableRel EXY] [DecidableRel EYZ] [DecidableRel EZX] (γ : ℝ) : Prop :=
  let K := 2 ^ (Nat.ceil (16 / γ ^ 2) + 1)
  ∃ (pX : X → Fin K) (pY : Y → Fin K) (pZ : Z → Fin K),
    (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
      bipEntropyDrop EXY pX pY / bipDensity EXY Finset.univ Finset.univ +
      bipEntropyDrop EYZ pY pZ / bipDensity EYZ Finset.univ Finset.univ +
      bipEntropyDrop EZX pZ pX / bipDensity EZX Finset.univ Finset.univ

private theorem fox_triple_pos {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (EXY : X → Y → Prop) (EYZ : Y → Z → Prop) (EZX : Z → X → Prop)
    [DecidableRel EXY] [DecidableRel EYZ] [DecidableRel EZX]
    {γ : ℝ} (hγ : 0 < γ)
    (hdXY : γ ≤ bipDensity EXY Finset.univ Finset.univ)
    (hdYZ : γ ≤ bipDensity EYZ Finset.univ Finset.univ)
    (hdZX : γ ≤ bipDensity EZX Finset.univ Finset.univ) :
    0 < bipDensity EXY Finset.univ Finset.univ ∧
      0 < bipDensity EYZ Finset.univ Finset.univ ∧
      0 < bipDensity EZX Finset.univ Finset.univ ∧
      (0 : ℝ) < Fintype.card X ∧ (0 : ℝ) < Fintype.card Y ∧ (0 : ℝ) < Fintype.card Z :=
  ⟨lt_of_lt_of_le hγ hdXY, lt_of_lt_of_le hγ hdYZ, lt_of_lt_of_le hγ hdZX,
    by exact_mod_cast Fintype.card_pos (α := X),
    by exact_mod_cast Fintype.card_pos (α := Y),
    by exact_mod_cast Fintype.card_pos (α := Z)⟩

/-- Case A of Fox's single-triple increment lemma: when at least `|X| |Z| / 2^22` pairs `(x, z)`
have `q(x, z) ≥ dXY * dYZ / 8`, sampling `s = ⌈16 / (dXY * dYZ)⌉` vertices from `Yg` yields a Venn
partition on `(Z, X)` with relative entropy drop at least `2^(-45)`. -/
private theorem fox_case_a_increment {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (EXY : X → Y → Prop) (EYZ : Y → Z → Prop) (EZX : Z → X → Prop)
    [DecidableRel EXY] [DecidableRel EYZ] [DecidableRel EZX]
    {γ : ℝ} (hγ : 0 < γ)
    (hdXY : γ ≤ bipDensity EXY Finset.univ Finset.univ)
    (hdYZ : γ ≤ bipDensity EYZ Finset.univ Finset.univ)
    (hdZX : γ ≤ bipDensity EZX Finset.univ Finset.univ)
    (htri : (((Finset.univ : Finset (X × Y × Z)).filter fun t =>
        EXY t.1 t.2.1 ∧ EYZ t.2.1 t.2.2 ∧ EZX t.2.2 t.1).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) ≤
      (1 / (2 : ℝ) ^ (30 : ℕ)) *
        bipDensity EXY Finset.univ Finset.univ *
        bipDensity EYZ Finset.univ Finset.univ *
        bipDensity EZX Finset.univ Finset.univ)
    (Yg : Finset Y) (hYg_card : (Fintype.card Y : ℝ) / 2 ≤ (Yg.card : ℝ))
    (hCaseA : ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) / (2 : ℝ) ^ (22 : ℕ) ≤
      (((Finset.univ : Finset (X × Z)).filter fun p =>
        bipDensity EXY Finset.univ Finset.univ * bipDensity EYZ Finset.univ Finset.univ / 8 ≤
          ((Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card : ℝ) / (Yg.card : ℝ)).card : ℝ)) :
    HasFoxIncrement EXY EYZ EZX γ := by
  classical
  unfold HasFoxIncrement
  dsimp only
  obtain ⟨hdXY_pos, hdYZ_pos, hdZX_pos, hXpos, hYpos, hZpos⟩ :=
    fox_triple_pos EXY EYZ EZX hγ hdXY hdYZ hdZX
  set K := 2 ^ (Nat.ceil (16 / γ ^ 2) + 1)
  set dXY := bipDensity EXY Finset.univ Finset.univ
  set dYZ := bipDensity EYZ Finset.univ Finset.univ
  set dZX := bipDensity EZX Finset.univ Finset.univ
  have hdXY_le1 : dXY ≤ 1 := bipDensity_le_one EXY _ _
  have hdYZ_le1 : dYZ ≤ 1 := bipDensity_le_one EYZ _ _
  have hKpos : 0 < K := Nat.pow_pos Nat.two_pos
  have hYg_pos : (0 : ℝ) < (Yg.card : ℝ) := lt_of_lt_of_le (by positivity) hYg_card
  have hYg_ne : Yg.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYg_pos)
  have hEZX_card : (bipEdgeCount EZX Finset.univ Finset.univ : ℝ) =
      dZX * ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ)) := by
    simpa [dZX, Finset.card_univ] using
      bipEdgeCount_eq_bipDensity_mul EZX
        (A := (Finset.univ : Finset Z)) (B := (Finset.univ : Finset X))
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
  let q (x : X) (z : Z) : ℝ :=
    ((Yg.filter fun y => EXY x y ∧ EYZ y z).card : ℝ) / (Yg.card : ℝ)
  have hq0 : ∀ x z, 0 ≤ q x z := fun _ _ => by positivity
  have hq1 : ∀ x z, q x z ≤ 1 := fun x z => by
    rw [div_le_one hYg_pos]; exact_mod_cast Finset.card_filter_le _ _
  let τ : ℝ := dXY * dYZ / 8
  have hτ_pos : 0 < τ := by positivity
  have hτ_le1 : τ ≤ 1 := by
    have hprod : dXY * dYZ ≤ 1 * 1 := mul_le_mul hdXY_le1 hdYZ_le1 hdYZ_pos.le (by norm_num)
    change dXY * dYZ / 8 ≤ 1
    linarith only [hprod]
  let S : Finset (X × Z) := Finset.univ.filter fun p => τ ≤ q p.1 p.2
  let s : ℕ := Nat.ceil (16 / (dXY * dYZ))
  have hs_le : s ≤ Nat.ceil (16 / γ ^ 2) + 1 := by
    have h1 : 16 / (dXY * dYZ) ≤ 16 / γ ^ 2 := by
      rw [sq]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hγ hγ)
        (mul_le_mul hdXY hdYZ hγ.le hdXY_pos.le)
    exact (Nat.ceil_mono h1).trans (Nat.le_succ _)
  have h2s_le : 2 ^ s ≤ K := Nat.pow_le_pow_right Nat.two_pos hs_le
  have hs_ge : 2 ≤ (s : ℝ) * τ := by
    have h1 : 16 / (dXY * dYZ) ≤ (s : ℝ) := Nat.le_ceil _
    have h2 : (16 / (dXY * dYZ)) * τ = 2 := by
      simp only [τ]; field_simp [hdXY_pos.ne', hdYZ_pos.ne']; ring
    calc (2 : ℝ) = (16 / (dXY * dYZ)) * τ := h2.symm
      _ ≤ (s : ℝ) * τ := mul_le_mul_of_nonneg_right h1 hτ_pos.le
  have hs_ub : (s : ℝ) ≤ 17 / (dXY * dYZ) := by
    have hlt : (s : ℝ) < 16 / (dXY * dYZ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hprod1 : dXY * dYZ ≤ 1 := by
      simpa using mul_le_mul hdXY_le1 hdYZ_le1 hdYZ_pos.le (by norm_num : (0 : ℝ) ≤ 1)
    have hge1 : 1 ≤ 1 / (dXY * dYZ) := by
      rw [one_le_div (mul_pos hdXY_pos hdYZ_pos)]; exact hprod1
    have hadd : 16 / (dXY * dYZ) + 1 / (dXY * dYZ) = 17 / (dXY * dYZ) := by ring
    linarith only [hlt, hge1, hadd]
  let eVec : (Fin s → Bool) ≃ Fin (2 ^ s) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_bool])
  let vecToFin (v : Fin s → Bool) : Fin K := Fin.castLE h2s_le (eVec v)
  have hvec_inj : Function.Injective vecToFin :=
    (Fin.castLE_injective h2s_le).comp eVec.injective
  let U (ys : Fin s → {y // y ∈ Yg}) : Finset (Z × X) :=
    Finset.univ.filter fun p => ∃ r : Fin s, EXY p.2 (ys r).1 ∧ EYZ (ys r).1 p.1
  let Ntup : ℝ := (Fintype.card (Fin s → {y // y ∈ Yg}) : ℝ)
  have hNtup_eq : Ntup = (Yg.card : ℝ) ^ s := by
    simp [Ntup, Fintype.card_coe]
  have hNtup_pos : 0 < Ntup := by rw [hNtup_eq]; positivity
  -- 1. Lower bound on average area `∑_ys |U ys| / (Ntup * |Z| * |X|) ≥ 3 / 2^24`.
  have havg_α : (3 / (2 : ℝ) ^ (24 : ℕ)) *
        (Ntup * ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ))) ≤
      ∑ ys : Fin s → {y // y ∈ Yg}, ((U ys).card : ℝ) := by
    have hswap : ∑ ys : Fin s → {y // y ∈ Yg}, ((U ys).card : ℝ) =
        ∑ p : Z × X, ((Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
          ∃ r : Fin s, EXY p.2 (ys r).1 ∧ EYZ (ys r).1 p.1).card : ℝ) := by
      have hnat : ∑ ys : Fin s → {y // y ∈ Yg}, (U ys).card =
          ∑ p : Z × X, (Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
            ∃ r : Fin s, EXY p.2 (ys r).1 ∧ EYZ (ys r).1 p.1).card := by
        simp_rw [U, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      exact_mod_cast hnat
    rw [hswap]
    have hpt : ∀ p : Z × X,
        ((Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
          ∃ r : Fin s, EXY p.2 (ys r).1 ∧ EYZ (ys r).1 p.1).card : ℝ) =
        Ntup * (1 - (1 - q p.2 p.1) ^ s) := by
      intro ⟨z, x⟩
      let badY : Finset {y // y ∈ Yg} := Finset.univ.filter fun y => ¬ (EXY x y.1 ∧ EYZ y.1 z)
      have hcompl : (Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
          ∃ r : Fin s, EXY x (ys r).1 ∧ EYZ (ys r).1 z).card +
          (Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
            ∀ r : Fin s, ¬ (EXY x (ys r).1 ∧ EYZ (ys r).1 z)).card =
          Fintype.card (Fin s → {y // y ∈ Yg}) := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin s → {y // y ∈ Yg})))
          (fun ys => ∃ r : Fin s, EXY x (ys r).1 ∧ EYZ (ys r).1 z)
        simpa only [Finset.card_univ, not_exists] using this
      have hbad_card : (Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
          ∀ r : Fin s, ¬ (EXY x (ys r).1 ∧ EYZ (ys r).1 z)).card = badY.card ^ s := by
        have hEq : (Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
            ∀ r : Fin s, ¬ (EXY x (ys r).1 ∧ EYZ (ys r).1 z)) =
            Fintype.piFinset fun _ : Fin s => badY := by
          ext ys; simp [Fintype.mem_piFinset, badY]
        rw [hEq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hbadY_card : (badY.card : ℝ) = (Yg.card : ℝ) * (1 - q x z) := by
        have hadd : (Yg.filter fun y => EXY x y ∧ EYZ y z).card + badY.card = Yg.card := by
          have h1 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset {y // y ∈ Yg}))
            (fun y => EXY x y.1 ∧ EYZ y.1 z)
          have h2 : (Finset.univ.filter fun y : {y // y ∈ Yg} => EXY x y.1 ∧ EYZ y.1 z).card =
              (Yg.filter fun y => EXY x y ∧ EYZ y z).card := by
            refine Finset.card_bij (fun y _ => y.1)
              (fun y hy => mem_filter.mpr ⟨y.2, (mem_filter.mp hy).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun y hy => ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _,
                (mem_filter.mp hy).2⟩, rfl⟩)
          rw [h2, Finset.card_univ, Fintype.card_coe] at h1
          exact h1
        have haddR : ((Yg.filter fun y => EXY x y ∧ EYZ y z).card : ℝ) + (badY.card : ℝ) =
            (Yg.card : ℝ) := by exact_mod_cast hadd
        simp only [q]
        field_simp [hYg_pos.ne']; linarith only [haddR]
      have hcomplR : ((Finset.univ.filter fun ys : Fin s → {y // y ∈ Yg} =>
          ∃ r : Fin s, EXY x (ys r).1 ∧ EYZ (ys r).1 z).card : ℝ) + (badY.card : ℝ) ^ s = Ntup := by
        have : _ + badY.card ^ s = Fintype.card (Fin s → {y // y ∈ Yg}) := hbad_card ▸ hcompl
        dsimp only [Ntup]
        exact_mod_cast this
      rw [hbadY_card, mul_pow, ← hNtup_eq] at hcomplR
      linarith only [hcomplR]
    simp_rw [hpt]
    have hS_swap : (S.card : ℝ) =
        ((Finset.univ.filter fun p : Z × X => τ ≤ q p.2 p.1).card : ℝ) := by
      congr 1
      exact Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        (fun ⟨z, x⟩ hp => ⟨(x, z), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
    let S' : Finset (Z × X) := Finset.univ.filter fun p => τ ≤ q p.2 p.1
    have h34 : ∀ p ∈ S', (3 / 4 : ℝ) ≤ 1 - (1 - q p.2 p.1) ^ s := by
      intro p hp
      have hqge : τ ≤ q p.2 p.1 := (mem_filter.mp hp).2
      have hpow : (1 - q p.2 p.1) ^ s ≤ (1 - τ) ^ s :=
        pow_le_pow_left₀ (by linarith only [hq1 p.2 p.1]) (by linarith only [hqge]) s
      have hexp := (one_sub_pow_le_exp_neg_mul hτ_le1 s).trans
        (Real.exp_le_exp.mpr (show -(s : ℝ) * τ ≤ -2 by linarith only [hs_ge]))
      have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
        have he : (2.71 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]; nlinarith only [he]
      linarith only [hpow, hexp, hexp2]
    calc (3 / (2 : ℝ) ^ (24 : ℕ)) * (Ntup * ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ)))
        ≤ Ntup * ((3 / 4 : ℝ) * (S'.card : ℝ)) := by
          rw [← hS_swap]
          have hsc : (3 / (2 : ℝ) ^ (24 : ℕ)) * ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ)) ≤
              (3 / 4 : ℝ) * (S.card : ℝ) := by linarith only [hCaseA]
          nlinarith only [hNtup_pos, hsc]
      _ = ∑ _p ∈ S', Ntup * (3 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ S', Ntup * (1 - (1 - q p.2 p.1) ^ s) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h34 p hp) hNtup_pos.le
      _ ≤ ∑ p : Z × X, Ntup * (1 - (1 - q p.2 p.1) ^ s) :=
          Finset.sum_le_univ_sum_of_nonneg fun p =>
            mul_nonneg hNtup_pos.le (sub_nonneg.mpr (pow_le_one₀ (by linarith only [hq1 p.2 p.1])
              (by linarith only [hq0 p.2 p.1])))
  -- 2. Upper bound on average edges `∑_ys |EZX ∩ U ys| / (Ntup * |EZX|) ≤ 1 / 2^24`.
  have havg_β : ∑ ys : Fin s → {y // y ∈ Yg},
      (((U ys).filter fun p => EZX p.1 p.2).card : ℝ) ≤
      (1 / (2 : ℝ) ^ (24 : ℕ)) * (Ntup * (bipEdgeCount EZX Finset.univ Finset.univ : ℝ)) := by
    let triAt (y : Y) : ℕ :=
      ((Finset.univ : Finset (Z × X)).filter fun p => EXY p.2 y ∧ EYZ y p.1 ∧ EZX p.1 p.2).card
    have hU_le : ∀ ys : Fin s → {y // y ∈ Yg},
        (((U ys).filter fun p => EZX p.1 p.2).card : ℝ) ≤ ∑ r : Fin s, (triAt (ys r).1 : ℝ) := by
      intro ys
      have hnat : ((U ys).filter fun p => EZX p.1 p.2).card ≤ ∑ r : Fin s, triAt (ys r).1 := by
        have hsub : (U ys).filter (fun p => EZX p.1 p.2) ⊆
            (Finset.univ : Finset (Fin s)).biUnion fun r =>
              (Finset.univ : Finset (Z × X)).filter fun p =>
                EXY p.2 (ys r).1 ∧ EYZ (ys r).1 p.1 ∧ EZX p.1 p.2 := by
          intro p hp
          rw [mem_filter, mem_filter] at hp
          obtain ⟨r, hr⟩ := hp.1.2
          exact mem_biUnion.mpr ⟨r, mem_univ r, mem_filter.mpr ⟨mem_univ _, hr.1, hr.2, hp.2⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hsum_tri : (∑ y : Y, (triAt y : ℝ)) ≤
        ((1 / (2 : ℝ) ^ (30 : ℕ)) * dXY * dYZ * dZX) *
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) := by
      have hnat : ∑ y : Y, triAt y =
          ((Finset.univ : Finset (X × Y × Z)).filter fun t =>
            EXY t.1 t.2.1 ∧ EYZ t.2.1 t.2.2 ∧ EZX t.2.2 t.1).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun t : X × Y × Z => t.2.1)
          (t := Finset.univ) fun _ _ => mem_univ _]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.card_bij (fun p _ => (p.2, y, p.1))
          (fun p hp => by simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp, trivial⟩)
          (fun ⟨z₁, x₁⟩ _ ⟨z₂, x₂⟩ _ h => by
            simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 h.1)
          (fun ⟨x, y', z⟩ hp => by
            simp only [mem_filter, mem_univ, true_and] at hp
            exact ⟨(z, x), mem_filter.mpr ⟨mem_univ _, hp.2 ▸ hp.1⟩,
              Prod.ext rfl (Prod.ext hp.2.symm rfl)⟩)
      rw [← Nat.cast_sum, hnat]
      exact (div_le_iff₀ (by positivity)).mp htri
    have hcoord_sum : ∀ r : Fin s,
        ∑ ys : Fin s → {y // y ∈ Yg}, (triAt (ys r).1 : ℝ) =
          (Ntup / (Yg.card : ℝ)) * ∑ y ∈ Yg, (triAt y : ℝ) := fun r => by
      have : Nonempty {y // y ∈ Yg} := ⟨⟨hYg_ne.choose, hYg_ne.choose_spec⟩⟩
      rw [sum_pi_eval_eq s r (fun y : {y // y ∈ Yg} => (triAt y.1 : ℝ)), Fintype.card_coe]
      congr 1; exact Finset.sum_coe_sort Yg (fun y => (triAt y : ℝ))
    calc ∑ ys : Fin s → {y // y ∈ Yg}, (((U ys).filter fun p => EZX p.1 p.2).card : ℝ)
        ≤ ∑ ys : Fin s → {y // y ∈ Yg}, ∑ r : Fin s, (triAt (ys r).1 : ℝ) :=
          Finset.sum_le_sum fun ys _ => hU_le ys
      _ = ∑ r : Fin s, ∑ ys : Fin s → {y // y ∈ Yg}, (triAt (ys r).1 : ℝ) := Finset.sum_comm
      _ = (s : ℝ) * ((Ntup / (Yg.card : ℝ)) * ∑ y ∈ Yg, (triAt y : ℝ)) := by
          simp_rw [hcoord_sum]; simp [nsmul_eq_mul]
      _ ≤ (17 / (dXY * dYZ)) * ((Ntup / ((Fintype.card Y : ℝ) / 2)) *
            (((1 / (2 : ℝ) ^ (30 : ℕ)) * dXY * dYZ * dZX) *
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)))) := by
          have h1 : ∑ y ∈ Yg, (triAt y : ℝ) ≤ ∑ y : Y, (triAt y : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
          have h2 : Ntup / (Yg.card : ℝ) ≤ Ntup / ((Fintype.card Y : ℝ) / 2) :=
            div_le_div_of_nonneg_left hNtup_pos.le (by positivity) hYg_card
          have h3 : (Ntup / (Yg.card : ℝ)) * ∑ y ∈ Yg, (triAt y : ℝ) ≤
              (Ntup / ((Fintype.card Y : ℝ) / 2)) *
                (((1 / (2 : ℝ) ^ (30 : ℕ)) * dXY * dYZ * dZX) *
                  ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (Fintype.card Z : ℝ))) :=
            mul_le_mul h2 (h1.trans hsum_tri) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
              (by positivity)
          exact mul_le_mul hs_ub h3
            (mul_nonneg (div_nonneg hNtup_pos.le hYg_pos.le)
              (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
            (div_nonneg (by norm_num) (mul_pos hdXY_pos hdYZ_pos).le)
      _ = (34 / (2 : ℝ) ^ (30 : ℕ)) * (Ntup * (bipEdgeCount EZX Finset.univ Finset.univ : ℝ)) := by
          rw [hEZX_card]; field_simp [hdXY_pos.ne', hdYZ_pos.ne', hYpos.ne']; ring
      _ ≤ (1 / (2 : ℝ) ^ (24 : ℕ)) * (Ntup * (bipEdgeCount EZX Finset.univ Finset.univ : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hNtup_pos.le (Nat.cast_nonneg _))
  -- 3. Averaging picks `ys` with `α(U ys) - β(U ys) ≥ 1 / 2^23`.
  have hEZX_pos : (0 : ℝ) < (bipEdgeCount EZX Finset.univ Finset.univ : ℝ) := by
    rw [hEZX_card]; positivity
  have hdiff_sum :
      (1 / (2 : ℝ) ^ (23 : ℕ)) * Ntup ≤
        ∑ ys : Fin s → {y // y ∈ Yg},
          (((U ys).card : ℝ) / ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ)) -
            (((U ys).filter fun p => EZX p.1 p.2).card : ℝ) /
              (bipEdgeCount EZX Finset.univ Finset.univ : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have h1 : (3 / (2 : ℝ) ^ (24 : ℕ)) * Ntup ≤
        (∑ ys : Fin s → {y // y ∈ Yg}, ((U ys).card : ℝ)) /
          ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hZpos hXpos)]; linarith only [havg_α]
    have h2 : (∑ ys : Fin s → {y // y ∈ Yg},
          (((U ys).filter fun p => EZX p.1 p.2).card : ℝ)) /
          (bipEdgeCount EZX Finset.univ Finset.univ : ℝ) ≤
        (1 / (2 : ℝ) ^ (24 : ℕ)) * Ntup := by
      rw [div_le_iff₀ hEZX_pos]; linarith only [havg_β]
    have hnum : (3 / (2 : ℝ) ^ (24 : ℕ)) - (1 / (2 : ℝ) ^ (24 : ℕ)) = (1 / (2 : ℝ) ^ (23 : ℕ)) := by
      norm_num
    nlinarith only [h1, h2, hnum]
  have huniv_ne : (Finset.univ : Finset (Fin s → {y // y ∈ Yg})).Nonempty :=
    ⟨fun _ => ⟨hYg_ne.choose, hYg_ne.choose_spec⟩, mem_univ _⟩
  have hex : ∃ ys : Fin s → {y // y ∈ Yg},
      (1 / (2 : ℝ) ^ (23 : ℕ)) ≤
        ((U ys).card : ℝ) / ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ)) -
          (((U ys).filter fun p => EZX p.1 p.2).card : ℝ) /
            (bipEdgeCount EZX Finset.univ Finset.univ : ℝ) := by
    by_contra hall; push Not at hall
    have hlt : ∑ ys : Fin s → {y // y ∈ Yg},
        (((U ys).card : ℝ) / ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ)) -
          (((U ys).filter fun p => EZX p.1 p.2).card : ℝ) /
            (bipEdgeCount EZX Finset.univ Finset.univ : ℝ)) <
        ∑ _ys : Fin s → {y // y ∈ Yg}, (1 / (2 : ℝ) ^ (23 : ℕ)) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun ys _ => hall ys
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    have hEqN : (Fintype.card (Fin s → {y // y ∈ Yg}) : ℝ) * (1 / (2 : ℝ) ^ (23 : ℕ)) =
        (1 / (2 : ℝ) ^ (23 : ℕ)) * Ntup := by simp only [Ntup]; ring
    linarith only [hlt, hEqN, hdiff_sum]
  obtain ⟨ys, hys⟩ := hex
  let pX : X → Fin K := fun x => vecToFin fun r => decide (EXY x (ys r).1)
  let pY : Y → Fin K := fun _ => ⟨0, hKpos⟩
  let pZ : Z → Fin K := fun z => vecToFin fun r => decide (EYZ (ys r).1 z)
  refine ⟨pX, pY, pZ, ?_⟩
  have hdrop := bipEntropyDrop_ge_two_mul_sq_of_cellUnion EZX pZ pX (U ys)
    (fun z₁ z₂ x₁ x₂ hz hx => by
      have hvx := hvec_inj hx
      have hvz := hvec_inj hz
      simp only [U, mem_filter, mem_univ, true_and]
      exact exists_congr fun r => by
        rw [← decide_eq_decide.mp (congrFun hvx r),
          ← decide_eq_decide.mp (congrFun hvz r)]) hdZX_pos
  have h3 : (1 / (2 : ℝ) ^ (45 : ℕ)) ≤ bipEntropyDrop EZX pZ pX / dZX := by
    rw [le_div_iff₀ hdZX_pos]
    have hsq : (1 / (2 : ℝ) ^ (46 : ℕ)) ≤
        ((((U ys).filter fun p => EZX p.1 p.2).card : ℝ) /
            (bipEdgeCount EZX Finset.univ Finset.univ : ℝ) -
          ((U ys).card : ℝ) / ((Fintype.card Z : ℝ) * (Fintype.card X : ℝ))) ^ 2 := by
      have h1 : (1 / (2 : ℝ) ^ (23 : ℕ)) ^ 2 = 1 / (2 : ℝ) ^ (46 : ℕ) := by norm_num
      nlinarith only [hys, h1]
    have hnum : 2 * (1 / (2 : ℝ) ^ (46 : ℕ)) = 1 / (2 : ℝ) ^ (45 : ℕ) := by norm_num
    nlinarith only [hdrop, hsq, hnum, hdZX_pos]
  have h1' : 0 ≤ bipEntropyDrop EXY pX pY / dXY :=
    div_nonneg (bipEntropyDrop_nonneg _ _ _) hdXY_pos.le
  have h2' : 0 ≤ bipEntropyDrop EYZ pY pZ / dYZ :=
    div_nonneg (bipEntropyDrop_nonneg _ _ _) hdYZ_pos.le
  linarith only [h1', h2', h3]

/-- Case B of Fox's single-triple increment lemma: when `|S| < |X| |Z| / 2^22`, sampling
`r = max 1 ⌊1 / (16 * dYZ)⌋` vertices from `Z` and forming the Venn union
`W = ⋃_j (S_{z_j} × N_{Yg}(z_j))` in `X × Y` yields relative entropy drop at least `2^(-45)`. -/
private theorem fox_case_b_increment {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (EXY : X → Y → Prop) (EYZ : Y → Z → Prop) (EZX : Z → X → Prop)
    [DecidableRel EXY] [DecidableRel EYZ] [DecidableRel EZX]
    {γ : ℝ} (hγ : 0 < γ)
    (hdXY : γ ≤ bipDensity EXY Finset.univ Finset.univ)
    (hdYZ : γ ≤ bipDensity EYZ Finset.univ Finset.univ)
    (hdZX : γ ≤ bipDensity EZX Finset.univ Finset.univ)
    (Yg : Finset Y) (hYg_card : (Fintype.card Y : ℝ) / 2 ≤ (Yg.card : ℝ))
    (hYg_bounds : ∀ y ∈ Yg,
      (((Finset.univ : Finset X).filter fun x => EXY x y).card : ℝ) ≤
        16 * bipDensity EXY Finset.univ Finset.univ * (Fintype.card X : ℝ) ∧
      (((Finset.univ : Finset Z).filter fun z => EYZ y z).card : ℝ) ≤
        16 * bipDensity EYZ Finset.univ Finset.univ * (Fintype.card Z : ℝ))
    (Zhigh : Finset Z)
    (hZhigh_def : Zhigh = Finset.univ.filter fun z =>
      2048 * bipDensity EYZ Finset.univ Finset.univ * (Fintype.card Y : ℝ) <
        (((Finset.univ : Finset Y).filter fun y => EYZ y z).card : ℝ))
    (h5 : ((((Finset.univ : Finset Y) ×ˢ Zhigh).filter fun p => EYZ p.1 p.2).card : ℝ) /
        (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) < 1 / (512 : ℝ))
    (hsum_q :
        (bipDensity EXY Finset.univ Finset.univ * bipDensity EYZ Finset.univ Finset.univ / 4) *
        ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) ≤
      ∑ p : X × Z, ((Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card : ℝ) / (Yg.card : ℝ))
    (hCaseB : (((Finset.univ : Finset (X × Z)).filter fun p =>
        bipDensity EXY Finset.univ Finset.univ * bipDensity EYZ Finset.univ Finset.univ / 8 ≤
          ((Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card : ℝ) / (Yg.card : ℝ)).card : ℝ) <
      ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) / (2 : ℝ) ^ (22 : ℕ)) :
    HasFoxIncrement EXY EYZ EZX γ := by
  classical
  unfold HasFoxIncrement
  dsimp only
  obtain ⟨hdXY_pos, hdYZ_pos, hdZX_pos, hXpos, hYpos, hZpos⟩ :=
    fox_triple_pos EXY EYZ EZX hγ hdXY hdYZ hdZX
  set K := 2 ^ (Nat.ceil (16 / γ ^ 2) + 1)
  set dXY := bipDensity EXY Finset.univ Finset.univ
  set dYZ := bipDensity EYZ Finset.univ Finset.univ
  set dZX := bipDensity EZX Finset.univ Finset.univ
  have hdYZ_le1 : dYZ ≤ 1 := bipDensity_le_one EYZ _ _
  have hKpos : 0 < K := Nat.pow_pos Nat.two_pos
  have hYg_pos : (0 : ℝ) < (Yg.card : ℝ) := lt_of_lt_of_le (by positivity) hYg_card
  have hEXY_card : (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) =
      dXY * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    simpa [dXY, Finset.card_univ] using
      bipEdgeCount_eq_bipDensity_mul EXY
        (A := (Finset.univ : Finset X)) (B := (Finset.univ : Finset Y))
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
  have hEYZ_card : (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) =
      dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) := by
    simpa [dYZ, Finset.card_univ] using
      bipEdgeCount_eq_bipDensity_mul EYZ
        (A := (Finset.univ : Finset Y)) (B := (Finset.univ : Finset Z))
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
  let NX (y : Y) : Finset X := Finset.univ.filter fun x => EXY x y
  let NZ (y : Y) : Finset Z := Finset.univ.filter fun z => EYZ y z
  let NY (z : Z) : Finset Y := Finset.univ.filter fun y => EYZ y z
  let q (x : X) (z : Z) : ℝ :=
    ((Yg.filter fun y => EXY x y ∧ EYZ y z).card : ℝ) / (Yg.card : ℝ)
  let τ : ℝ := dXY * dYZ / 8
  let S : Finset (X × Z) := Finset.univ.filter fun p => τ ≤ q p.1 p.2
  have hsum_S : (dXY * dYZ / 8) * ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) ≤
      ∑ p ∈ S, q p.1 p.2 := by
    have hnotS : ∑ p ∈ Sᶜ, q p.1 p.2 ≤ τ * ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) := by
      calc ∑ p ∈ Sᶜ, q p.1 p.2
          ≤ ∑ _p ∈ Sᶜ, τ := Finset.sum_le_sum fun p hp => by
              simp only [S, mem_compl, mem_filter, mem_univ, true_and, not_le] at hp; exact hp.le
        _ = (Sᶜ.card : ℝ) * τ := by simp [nsmul_eq_mul]
        _ ≤ ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) * τ := by
              gcongr
              have : Sᶜ.card ≤ Fintype.card X * Fintype.card Z := by
                simpa [Fintype.card_prod] using Finset.card_le_univ Sᶜ
              exact_mod_cast this
        _ = τ * ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) := by ring
    have htot := Finset.sum_add_sum_compl S (fun p : X × Z => q p.1 p.2)
    simp only [τ] at hnotS
    linarith only [htot, hnotS, hsum_q]
  let Zg : Finset Z := Finset.univ \ Zhigh
  let Sz (z : Z) : Finset X := Finset.univ.filter fun x => (x, z) ∈ S
  let NYg (z : Z) : Finset Y := Yg.filter fun y => EYZ y z
  let Rz (z : Z) : Finset (X × Y) := if z ∈ Zg then Sz z ×ˢ NYg z else ∅
  have hsum_edges_all :
      (1 / (16 : ℝ)) * dYZ * (Fintype.card Z : ℝ) *
          (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) ≤
        ∑ z : Z, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) := by
    have heq_q : ∑ z : Z, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) =
        (Yg.card : ℝ) * ∑ p ∈ S, q p.1 p.2 := by
      simp only [q, ← Finset.sum_div, mul_div_cancel₀ _ hYg_pos.ne']
      have hnat : ∑ z : Z, ((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card =
          ∑ p ∈ S, (Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        calc ∑ z : Z, ∑ p ∈ Sz z ×ˢ NYg z, (if EXY p.1 p.2 then 1 else 0)
            = ∑ z : Z, ∑ x : X, ∑ y ∈ Yg,
                if (x, z) ∈ S ∧ EYZ y z ∧ EXY x y then 1 else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_product]
              simp only [Sz, NYg, Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h1 : (x, z) ∈ S
              · simp only [h1, ↓reduceIte, true_and]
                refine Finset.sum_congr rfl fun y _ => ?_
                by_cases h2 : EYZ y z <;> by_cases h3 : EXY x y <;> simp [h2, h3]
              · simp [h1]
          _ = ∑ p : X × Z, if p ∈ S then ∑ y ∈ Yg,
                (if EXY p.1 y ∧ EYZ y p.2 then 1 else 0) else 0 := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
              by_cases h1 : (x, z) ∈ S
              · simp [h1, and_comm]
              · simp [h1]
          _ = ∑ p ∈ S, ∑ y ∈ Yg, (if EXY p.1 y ∧ EYZ y p.2 then 1 else 0) := by
              rw [← Finset.sum_filter]; congr 1; ext p; simp
      exact_mod_cast hnat
    rw [heq_q, hEXY_card]
    have h1 := mul_le_mul hYg_card hsum_S (by positivity) (by positivity)
    linarith only [h1]
  have hsum_edges_high :
      ∑ z ∈ Zhigh, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) ≤
        (1 / (32 : ℝ)) * dYZ * (Fintype.card Z : ℝ) *
          (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) := by
    have hperZ : ∀ z : Z,
        (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) ≤
          (16 * dXY * (Fintype.card X : ℝ)) * ((NY z).card : ℝ) := by
      intro z
      have hnat : ((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card ≤
          ∑ y ∈ NYg z, (NX y).card := by
        have hsub : (Sz z ×ˢ NYg z).filter (fun p => EXY p.1 p.2) ⊆
            ((Finset.univ : Finset X) ×ˢ NYg z).filter fun p => EXY p.1 p.2 := fun p hp => by
          rw [mem_filter, mem_product] at hp ⊢
          exact ⟨⟨mem_univ _, hp.1.2⟩, hp.2⟩
        have h1 := Finset.card_le_card hsub
        have h2 : ((((Finset.univ : Finset X) ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) =
            ∑ y ∈ NYg z, ((NX y).card : ℝ) := card_univ_prod_filter_eq_sum EXY (NYg z)
        have h2' : (((Finset.univ : Finset X) ×ˢ NYg z).filter fun p => EXY p.1 p.2).card =
            ∑ y ∈ NYg z, (NX y).card := by exact_mod_cast h2
        omega
      calc (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ)
          ≤ ∑ y ∈ NYg z, ((NX y).card : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ _y ∈ NYg z, (16 * dXY * (Fintype.card X : ℝ)) :=
            Finset.sum_le_sum fun y hy => (hYg_bounds y (mem_filter.mp hy).1).1
        _ = ((NYg z).card : ℝ) * (16 * dXY * (Fintype.card X : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ ((NY z).card : ℝ) * (16 * dXY * (Fintype.card X : ℝ)) := by
            gcongr
            exact fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
        _ = (16 * dXY * (Fintype.card X : ℝ)) * ((NY z).card : ℝ) := by ring
    have hEYZ_high : ∑ z ∈ Zhigh, ((NY z).card : ℝ) ≤
        (1 / (512 : ℝ)) * (dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ))) := by
      rw [← card_univ_prod_filter_eq_sum EYZ Zhigh, ← hEYZ_card]
      exact (div_le_iff₀ (by rw [hEYZ_card]; positivity)).mp h5.le
    calc ∑ z ∈ Zhigh, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ)
        ≤ ∑ z ∈ Zhigh, (16 * dXY * (Fintype.card X : ℝ)) * ((NY z).card : ℝ) :=
          Finset.sum_le_sum fun z _ => hperZ z
      _ = (16 * dXY * (Fintype.card X : ℝ)) * ∑ z ∈ Zhigh, ((NY z).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (16 * dXY * (Fintype.card X : ℝ)) *
            ((1 / (512 : ℝ)) * (dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)))) :=
          mul_le_mul_of_nonneg_left hEYZ_high (by positivity)
      _ = (1 / (32 : ℝ)) * dYZ * (Fintype.card Z : ℝ) *
            (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) := by
          rw [hEXY_card]; ring
  have hsum_edges_Zg :
      (1 / (32 : ℝ)) * dYZ * (Fintype.card Z : ℝ) *
          (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) ≤
        ∑ z : Z, (((Rz z).filter fun p => EXY p.1 p.2).card : ℝ) := by
    have hsplit : ∑ z : Z, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) =
        (∑ z ∈ Zg, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ)) +
        (∑ z ∈ Zhigh, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ)) := by
      have hu : Zg ∪ Zhigh = Finset.univ := by simp [Zg]
      have hd : Disjoint Zg Zhigh := Finset.sdiff_disjoint
      rw [← Finset.sum_union hd, hu]
    have hRz_sum : ∑ z : Z, (((Rz z).filter fun p => EXY p.1 p.2).card : ℝ) =
        ∑ z ∈ Zg, (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) := by
      have h1 : ∀ z : Z, (((Rz z).filter fun p => EXY p.1 p.2).card : ℝ) =
          if z ∈ Zg then (((Sz z ×ˢ NYg z).filter fun p => EXY p.1 p.2).card : ℝ) else 0 := by
        intro z; simp only [Rz]; split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter]; congr 1; ext z; simp
    linarith only [hsplit, hRz_sum, hsum_edges_all, hsum_edges_high]
  have hsum_area_Zg :
      ∑ z : Z, ((Rz z).card : ℝ) ≤
        (dYZ / (2 : ℝ) ^ (11 : ℕ)) * (Fintype.card Z : ℝ) *
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hRz_le : ∀ z : Z, ((Rz z).card : ℝ) ≤
        ((Sz z).card : ℝ) * (2048 * dYZ * (Fintype.card Y : ℝ)) := by
      intro z
      simp only [Rz]
      split_ifs with hz
      · rw [Finset.card_product, Nat.cast_mul]
        have hz_not : z ∉ Zhigh := (mem_sdiff.mp hz).2
        have hNYle : ((NY z).card : ℝ) ≤ 2048 * dYZ * (Fintype.card Y : ℝ) := by
          rw [hZhigh_def] at hz_not
          simp only [mem_filter, mem_univ, true_and, not_lt] at hz_not
          exact hz_not
        have hNYgle : ((NYg z).card : ℝ) ≤ ((NY z).card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun y hy =>
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
        exact mul_le_mul_of_nonneg_left (hNYgle.trans hNYle) (Nat.cast_nonneg _)
      · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hsum_Sz : ∑ z : Z, ((Sz z).card : ℝ) = (S.card : ℝ) := by
      have hnat : ∑ z : Z, (Sz z).card = S.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
          fun _ _ => mem_univ _]
        refine Finset.sum_congr rfl fun z _ => ?_
        refine Finset.card_bij (fun x _ => (x, z))
          (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.injEq .. ▸ h).1)
          (fun ⟨x, z'⟩ hp => by
            rw [mem_filter] at hp
            exact ⟨x, mem_filter.mpr ⟨mem_univ _, hp.2 ▸ hp.1⟩, Prod.ext rfl hp.2.symm⟩)
      exact_mod_cast hnat
    calc ∑ z : Z, ((Rz z).card : ℝ)
        ≤ ∑ z : Z, ((Sz z).card : ℝ) * (2048 * dYZ * (Fintype.card Y : ℝ)) :=
          Finset.sum_le_sum fun z _ => hRz_le z
      _ = (S.card : ℝ) * (2048 * dYZ * (Fintype.card Y : ℝ)) := by
          rw [← Finset.sum_mul, hsum_Sz]
      _ ≤ (((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) / (2 : ℝ) ^ (22 : ℕ)) *
            (2048 * dYZ * (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_right hCaseB.le (by positivity)
      _ = (dYZ / (2 : ℝ) ^ (11 : ℕ)) * (Fintype.card Z : ℝ) *
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
  let r : ℕ := max 1 (Nat.floor (1 / (16 * dYZ)))
  have hr_pos : 1 ≤ r := le_max_left _ _
  have hr_le : r ≤ Nat.ceil (16 / γ ^ 2) + 1 := by
    have h1 : (Nat.floor (1 / (16 * dYZ)) : ℝ) ≤ 1 / (16 * dYZ) := Nat.floor_le (by positivity)
    have h2 : 1 / (16 * dYZ) ≤ 16 / γ ^ 2 := by
      have hγ1 : γ ≤ 1 := hdYZ.trans hdYZ_le1
      have h3 : γ ^ 2 ≤ 16 * dYZ := by nlinarith only [hγ, hγ1, hdYZ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h3, hdYZ_pos]
    have h3 : Nat.floor (1 / (16 * dYZ)) ≤ Nat.ceil (16 / γ ^ 2) := by
      have hR : (Nat.floor (1 / (16 * dYZ)) : ℝ) ≤ (Nat.ceil (16 / γ ^ 2) : ℝ) :=
        h1.trans (h2.trans (Nat.le_ceil _))
      exact_mod_cast hR
    omega
  have h2r_le : 2 ^ r ≤ K := Nat.pow_le_pow_right Nat.two_pos hr_le
  let W (zs : Fin r → Z) : Finset (X × Y) :=
    (Finset.univ : Finset (Fin r)).biUnion fun j => Rz (zs j)
  let Ntup : ℝ := (Fintype.card (Fin r → Z) : ℝ)
  have hNtup_eq : Ntup = (Fintype.card Z : ℝ) ^ r := by simp [Ntup]
  have hNtup_pos : 0 < Ntup := by rw [hNtup_eq]; positivity
  have hEXY_pos : (0 : ℝ) < (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) := by
    rw [hEXY_card]; positivity
  -- 1. Upper bound on sum of areas of `W zs`.
  have havg_αW : ∑ zs : Fin r → Z, ((W zs).card : ℝ) ≤
      (r : ℝ) * (dYZ / (2 : ℝ) ^ (11 : ℕ)) *
        (Ntup * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
    have hW_le : ∀ zs : Fin r → Z, ((W zs).card : ℝ) ≤ ∑ j : Fin r, ((Rz (zs j)).card : ℝ) :=
      fun zs => by exact_mod_cast Finset.card_biUnion_le
    have hcoord : ∀ j : Fin r, ∑ zs : Fin r → Z, ((Rz (zs j)).card : ℝ) =
        (Ntup / (Fintype.card Z : ℝ)) * ∑ z : Z, ((Rz z).card : ℝ) := fun j =>
      sum_pi_eval_eq r j (fun z => ((Rz z).card : ℝ))
    calc ∑ zs : Fin r → Z, ((W zs).card : ℝ)
        ≤ ∑ zs : Fin r → Z, ∑ j : Fin r, ((Rz (zs j)).card : ℝ) :=
          Finset.sum_le_sum fun zs _ => hW_le zs
      _ = ∑ j : Fin r, ∑ zs : Fin r → Z, ((Rz (zs j)).card : ℝ) := Finset.sum_comm
      _ = ∑ _j : Fin r, (Ntup / (Fintype.card Z : ℝ)) * ∑ z : Z, ((Rz z).card : ℝ) :=
          Finset.sum_congr rfl fun j _ => hcoord j
      _ = (r : ℝ) * ((Ntup / (Fintype.card Z : ℝ)) * ∑ z : Z, ((Rz z).card : ℝ)) := by
          simp [nsmul_eq_mul]
      _ ≤ (r : ℝ) * ((Ntup / (Fintype.card Z : ℝ)) *
            ((dYZ / (2 : ℝ) ^ (11 : ℕ)) * (Fintype.card Z : ℝ) *
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_area_Zg (by positivity)) (by positivity)
      _ = (r : ℝ) * (dYZ / (2 : ℝ) ^ (11 : ℕ)) *
            (Ntup * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
          field_simp [hZpos.ne']
  -- 2. Exact identity & lower bound on sum of `EXY`-edges captured by `W zs`.
  let EXYset : Finset (X × Y) := Finset.univ.filter fun p => EXY p.1 p.2
  have hEXYset_card : (EXYset.card : ℝ) = (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) := by
    exact_mod_cast (bipEdgeCount_univ_eq_card_filter EXY).symm
  let pe (e : X × Y) : ℝ :=
    ((Finset.univ.filter fun z : Z => e ∈ Rz z).card : ℝ) / (Fintype.card Z : ℝ)
  have hpe_nonneg : ∀ e, 0 ≤ pe e := fun e => by positivity
  have hpe_le1 : ∀ e, pe e ≤ 1 := fun e => by
    rw [div_le_one hZpos]
    exact_mod_cast Finset.card_le_univ _
  have hpe_le_16dYZ : ∀ e, pe e ≤ 16 * dYZ := fun ⟨x, y⟩ => by
    by_cases hy : y ∈ Yg
    · have hsub : (Finset.univ.filter fun z : Z => (x, y) ∈ Rz z) ⊆ NZ y := fun z hz => by
        rw [mem_filter] at hz
        have hmem := hz.2
        simp only [Rz] at hmem
        split_ifs at hmem with hzg
        · rw [mem_product] at hmem
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmem.2).2⟩
        · exact absurd hmem (notMem_empty _)
      have hle : ((Finset.univ.filter fun z : Z => (x, y) ∈ Rz z).card : ℝ) ≤
          ((NZ y).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      rw [div_le_iff₀ hZpos]
      exact hle.trans (hYg_bounds y hy).2
    · have hempty : (Finset.univ.filter fun z : Z => (x, y) ∈ Rz z) = ∅ := by
        ext z
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Rz]
        split_ifs with hzg
        · rw [mem_product]; rintro ⟨_, hy2⟩; exact hy (mem_filter.mp hy2).1
        · exact notMem_empty _
      simp only [pe, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hsum_pe : (1 / (32 : ℝ)) * dYZ * (EXYset.card : ℝ) ≤ ∑ e ∈ EXYset, pe e := by
    have hswap : ∑ e ∈ EXYset, ((Finset.univ.filter fun z : Z => e ∈ Rz z).card : ℝ) =
        ∑ z : Z, (((Rz z).filter fun p => EXY p.1 p.2).card : ℝ) := by
      have hnat : ∑ e ∈ EXYset, (Finset.univ.filter fun z : Z => e ∈ Rz z).card =
          ∑ z : Z, ((Rz z).filter fun p => EXY p.1 p.2).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have h1 : ∀ p : X × Y,
            (if p ∈ EXYset then if p ∈ Rz z then 1 else 0 else 0) =
            (if p ∈ Rz z then if EXY p.1 p.2 then 1 else 0 else 0) := fun p => by
          simp only [EXYset, mem_filter, mem_univ, true_and]
          by_cases h1 : EXY p.1 p.2 <;> by_cases h2 : p ∈ Rz z <;> simp [h1, h2]
        calc ∑ p ∈ EXYset, (if p ∈ Rz z then 1 else 0)
            = ∑ p ∈ (Finset.univ : Finset (X × Y)).filter (· ∈ EXYset),
                (if p ∈ Rz z then 1 else 0) := by congr 1; ext p; simp
          _ = ∑ p : X × Y, if p ∈ EXYset then (if p ∈ Rz z then 1 else 0) else 0 :=
                Finset.sum_filter _ _
          _ = ∑ p : X × Y, if p ∈ Rz z then (if EXY p.1 p.2 then 1 else 0) else 0 :=
                Finset.sum_congr rfl fun p _ => h1 p
          _ = ∑ p ∈ (Finset.univ : Finset (X × Y)).filter (· ∈ Rz z),
                (if EXY p.1 p.2 then 1 else 0) := (Finset.sum_filter _ _).symm
          _ = ∑ p ∈ Rz z, (if EXY p.1 p.2 then 1 else 0) := by congr 1; ext p; simp
      exact_mod_cast hnat
    simp only [pe, ← Finset.sum_div, hswap]
    rw [le_div_iff₀ hZpos, hEXYset_card]
    linarith only [hsum_edges_Zg]
  have hsum_edges_W :
      ∑ zs : Fin r → Z, (((W zs).filter fun p => EXY p.1 p.2).card : ℝ) =
        Ntup * ∑ e ∈ EXYset, (1 - (1 - pe e) ^ r) := by
    have hswap : ∑ zs : Fin r → Z, (((W zs).filter fun p => EXY p.1 p.2).card : ℝ) =
        ∑ e ∈ EXYset, ((Finset.univ.filter fun zs : Fin r → Z => e ∈ W zs).card : ℝ) := by
      have hnat : ∑ zs : Fin r → Z, ((W zs).filter fun p => EXY p.1 p.2).card =
          ∑ e ∈ EXYset, (Finset.univ.filter fun zs : Fin r → Z => e ∈ W zs).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun zs _ => ?_
        have h1 : ∀ p : X × Y,
            (if p ∈ W zs then if EXY p.1 p.2 then 1 else 0 else 0) =
            (if p ∈ EXYset then if p ∈ W zs then 1 else 0 else 0) := fun p => by
          simp only [EXYset, mem_filter, mem_univ, true_and]
          by_cases h1 : EXY p.1 p.2 <;> by_cases h2 : p ∈ W zs <;> simp [h1, h2]
        calc ∑ p ∈ W zs, (if EXY p.1 p.2 then 1 else 0)
            = ∑ p ∈ (Finset.univ : Finset (X × Y)).filter (· ∈ W zs),
                (if EXY p.1 p.2 then 1 else 0) := by congr 1; ext p; simp
          _ = ∑ p : X × Y, if p ∈ W zs then (if EXY p.1 p.2 then 1 else 0) else 0 :=
                Finset.sum_filter _ _
          _ = ∑ p : X × Y, if p ∈ EXYset then (if p ∈ W zs then 1 else 0) else 0 :=
                Finset.sum_congr rfl fun p _ => h1 p
          _ = ∑ p ∈ (Finset.univ : Finset (X × Y)).filter (· ∈ EXYset),
                (if p ∈ W zs then 1 else 0) := (Finset.sum_filter _ _).symm
          _ = ∑ p ∈ EXYset, (if p ∈ W zs then 1 else 0) := by congr 1; ext p; simp
      exact_mod_cast hnat
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    let Bad : Finset Z := Finset.univ.filter fun z => e ∉ Rz z
    have hbad_card : (Bad.card : ℝ) = (Fintype.card Z : ℝ) * (1 - pe e) := by
      have hsumc : Bad.card + (Finset.univ.filter fun z => e ∈ Rz z).card = Fintype.card Z := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Z))
          (fun z => e ∈ Rz z)
        simpa [Bad, Finset.card_univ, add_comm] using this
      have hsumR : (Bad.card : ℝ) + ((Finset.univ.filter fun z => e ∈ Rz z).card : ℝ) =
          (Fintype.card Z : ℝ) := by exact_mod_cast hsumc
      simp only [pe]
      field_simp [hZpos.ne']
      linarith only [hsumR]
    have hcompl_card : (Finset.univ.filter fun zs : Fin r → Z => e ∉ W zs).card =
        Bad.card ^ r := by
      have hbij : (Finset.univ.filter fun zs : Fin r → Z => e ∉ W zs).card =
          Fintype.card (Fin r → {z : Z // z ∈ Bad}) := by
        refine Finset.card_bij
          (fun zs hzs j => ⟨zs j, by
            have hnot : e ∉ W zs := (mem_filter.mp hzs).2
            refine mem_filter.mpr ⟨mem_univ _, fun hmem => hnot ?_⟩
            exact mem_biUnion.mpr ⟨j, mem_univ j, hmem⟩⟩)
          (fun _ _ => mem_univ _)
          (fun zs₁ _ zs₂ _ hEq => funext fun j => congrArg Subtype.val (congrFun hEq j))
          (fun f _ => ⟨fun j => (f j).1, mem_filter.mpr ⟨mem_univ _, fun hmem => by
            rw [mem_biUnion] at hmem
            obtain ⟨j, -, hj⟩ := hmem
            exact (mem_filter.mp (f j).2).2 hj⟩, by ext j; rfl⟩)
      rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have htot : (Finset.univ.filter fun zs : Fin r → Z => e ∈ W zs).card +
        (Finset.univ.filter fun zs : Fin r → Z => e ∉ W zs).card = Fintype.card (Fin r → Z) := by
      simpa [Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → Z)))
          (fun zs => e ∈ W zs)
    have htotR : ((Finset.univ.filter fun zs : Fin r → Z => e ∈ W zs).card : ℝ) +
        (Bad.card : ℝ) ^ r = Ntup := by
      have htotR' : ((Finset.univ.filter fun zs : Fin r → Z => e ∈ W zs).card : ℝ) +
          ((Finset.univ.filter fun zs : Fin r → Z => e ∉ W zs).card : ℝ) = Ntup := by
        dsimp only [Ntup]
        exact_mod_cast htot
      rwa [hcompl_card, Nat.cast_pow] at htotR'
    have hpow : (Bad.card : ℝ) ^ r = Ntup * (1 - pe e) ^ r := by
      rw [hbad_card, mul_pow, hNtup_eq]
    linarith only [htotR, hpow]
  -- 3. Combine upper bound on `α_W` and lower bound on `β_W`.
  let αW (zs : Fin r → Z) : ℝ :=
    ((W zs).card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
  let βW (zs : Fin r → Z) : ℝ :=
    (((W zs).filter fun p => EXY p.1 p.2).card : ℝ) /
      (bipEdgeCount EXY Finset.univ Finset.univ : ℝ)
  have hsum_αW : ∑ zs : Fin r → Z, αW zs ≤ (r : ℝ) * (dYZ / (2 : ℝ) ^ (11 : ℕ)) * Ntup := by
    simp only [αW, ← Finset.sum_div]
    rw [div_le_iff₀ (mul_pos hXpos hYpos)]
    linarith only [havg_αW]
  have hsum_diff : Ntup * (1 / (4096 : ℝ)) ≤ ∑ zs : Fin r → Z, (βW zs - αW zs) := by
    rw [Finset.sum_sub_distrib]
    have hβ_eq : ∑ zs : Fin r → Z, βW zs =
        (Ntup / (EXYset.card : ℝ)) * ∑ e ∈ EXYset, (1 - (1 - pe e) ^ r) := by
      simp only [βW, ← Finset.sum_div, hsum_edges_W, hEXYset_card, div_mul_eq_mul_div]
    rw [hβ_eq]
    have hEXY_pos' : (0 : ℝ) < (EXYset.card : ℝ) := hEXYset_card ▸ hEXY_pos
    by_cases h16 : 16 * dYZ ≤ 1
    · have hfl : 1 ≤ Nat.floor (1 / (16 * dYZ)) :=
        Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; exact h16)
      have hr_eq : r = Nat.floor (1 / (16 * dYZ)) := max_eq_right hfl
      have hr_le_inv : (r : ℝ) ≤ 1 / (16 * dYZ) := hr_eq ▸ Nat.floor_le (by positivity)
      have hr_gt_half : 1 / (32 * dYZ) ≤ (r : ℝ) := by
        have hlt : 1 / (16 * dYZ) < (r : ℝ) + 1 := hr_eq ▸ Nat.lt_floor_add_one _
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
        have h1 : 1 / (16 * dYZ) < 2 * (r : ℝ) := by linarith only [hlt, hr1]
        have h2 : 1 / (32 * dYZ) = (1 / (16 * dYZ)) / 2 := by ring
        linarith only [h1, h2]
      have hrdYZ_le : (r : ℝ) * dYZ ≤ 1 / 16 := by
        have h1 : (r : ℝ) * (16 * dYZ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr_le_inv
        linarith only [h1]
      have hrdYZ_ge : 1 / 32 ≤ (r : ℝ) * dYZ := by
        have h1 : 1 ≤ (r : ℝ) * (32 * dYZ) := (div_le_iff₀ (by positivity)).mp hr_gt_half
        linarith only [h1]
      have hterm_ge : ∀ e ∈ EXYset, (r : ℝ) * pe e / 2 ≤ 1 - (1 - pe e) ^ r := fun e _ => by
        refine one_sub_one_sub_pow_ge (hpe_nonneg e) (hpe_le1 e) ?_
        have h1 : (r : ℝ) * pe e ≤ (r : ℝ) * (16 * dYZ) :=
          mul_le_mul_of_nonneg_left (hpe_le_16dYZ e) (Nat.cast_nonneg r)
        linarith only [h1, hrdYZ_le]
      have hsum_β_ge : Ntup * (1 / (2048 : ℝ)) ≤
          (Ntup / (EXYset.card : ℝ)) * ∑ e ∈ EXYset, (1 - (1 - pe e) ^ r) := by
        have h1 : ((r : ℝ) / 2) * ((1 / (32 : ℝ)) * dYZ * (EXYset.card : ℝ)) ≤
            ∑ e ∈ EXYset, (1 - (1 - pe e) ^ r) := by
          calc ((r : ℝ) / 2) * ((1 / (32 : ℝ)) * dYZ * (EXYset.card : ℝ))
              ≤ ((r : ℝ) / 2) * ∑ e ∈ EXYset, pe e :=
                mul_le_mul_of_nonneg_left hsum_pe (by positivity)
            _ = ∑ e ∈ EXYset, (r : ℝ) * pe e / 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
            _ ≤ ∑ e ∈ EXYset, (1 - (1 - pe e) ^ r) := Finset.sum_le_sum hterm_ge
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hNtup_pos.le hEXY_pos'.le)
        have h3 : (Ntup / (EXYset.card : ℝ)) *
              (((r : ℝ) / 2) * ((1 / (32 : ℝ)) * dYZ * (EXYset.card : ℝ))) =
            Ntup * ((r : ℝ) * dYZ / 64) := by
          field_simp [hEXY_pos'.ne']; ring
        rw [h3] at h2
        nlinarith only [h2, hrdYZ_ge, hNtup_pos]
      have hsum_α_le : (r : ℝ) * (dYZ / (2 : ℝ) ^ (11 : ℕ)) * Ntup ≤
          Ntup * (1 / (32768 : ℝ)) := by
        have hrew : (r : ℝ) * (dYZ / (2 : ℝ) ^ (11 : ℕ)) * Ntup =
            Ntup * (((r : ℝ) * dYZ) / 2048) := by ring
        rw [hrew]; nlinarith only [hrdYZ_le, hNtup_pos]
      linarith only [hsum_β_ge, hsum_αW, hsum_α_le, hNtup_pos]
    · push Not at h16
      have hfl : Nat.floor (1 / (16 * dYZ)) = 0 :=
        Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr h16)
      have hr_eq : r = 1 := by dsimp only [r]; rw [hfl]; rfl
      have hsum_β_ge : Ntup * (1 / (512 : ℝ)) ≤
          (Ntup / (EXYset.card : ℝ)) * ∑ e ∈ EXYset, (1 - (1 - pe e) ^ r) := by
        have h1 : ∑ e ∈ EXYset, (1 - (1 - pe e) ^ r) = ∑ e ∈ EXYset, pe e := by
          refine Finset.sum_congr rfl fun e _ => by rw [hr_eq, pow_one]; ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hsum_pe (div_nonneg hNtup_pos.le hEXY_pos'.le)
        have h3 : (Ntup / (EXYset.card : ℝ)) * ((1 / (32 : ℝ)) * dYZ * (EXYset.card : ℝ)) =
            Ntup * (dYZ / 32) := by
          field_simp [hEXY_pos'.ne']
        rw [h3] at h2
        nlinarith only [h2, h16, hNtup_pos]
      have hsum_α_le : (r : ℝ) * (dYZ / (2 : ℝ) ^ (11 : ℕ)) * Ntup ≤ Ntup * (1 / (2048 : ℝ)) := by
        rw [hr_eq, Nat.cast_one, one_mul]
        have hrew : dYZ / (2 : ℝ) ^ (11 : ℕ) * Ntup = Ntup * (dYZ / 2048) := by ring
        rw [hrew]; nlinarith only [hdYZ_le1, hNtup_pos]
      linarith only [hsum_β_ge, hsum_αW, hsum_α_le, hNtup_pos]
  -- Pick `zs₀` achieving `βW zs₀ - αW zs₀ ≥ 1 / 4096`.
  have hne_tup : (Finset.univ : Finset (Fin r → Z)).Nonempty :=
    ⟨fun _ => Classical.arbitrary Z, mem_univ _⟩
  have hsum_avg : ∑ _zs ∈ (Finset.univ : Finset (Fin r → Z)), (1 / (4096 : ℝ)) ≤
      ∑ zs ∈ (Finset.univ : Finset (Fin r → Z)), (βW zs - αW zs) := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Ntup] using hsum_diff
  obtain ⟨zs₀, -, hzs₀⟩ := Finset.exists_le_of_sum_le hne_tup hsum_avg
  -- 4. Build the Venn partition `(pX, pY)` of size `2^r ≤ K`.
  let Sz' (z : Z) : Finset X := if z ∈ Zg then Sz z else ∅
  have hRz_eq : ∀ z : Z, Rz z = Sz' z ×ˢ NYg z := fun z => by
    simp only [Rz, Sz']; split_ifs <;> simp
  let eBool : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_bool])
  let emb (v : Fin r → Bool) : Fin K := Fin.castLE h2r_le (eBool v)
  have hemb_inj : Function.Injective emb :=
    (Fin.castLE_injective h2r_le).comp eBool.injective
  let pX : X → Fin K := fun x => emb (fun j => decide (x ∈ Sz' (zs₀ j)))
  let pY : Y → Fin K := fun y => emb (fun j => decide (y ∈ NYg (zs₀ j)))
  let pZ : Z → Fin K := fun _ => ⟨0, hKpos⟩
  have hdrop := bipEntropyDrop_ge_two_mul_sq_of_cellUnion EXY pX pY (W zs₀)
    (fun x₁ x₂ y₁ y₂ hx hy => by
      have hvx := hemb_inj hx
      have hvy := hemb_inj hy
      simp only [W, mem_biUnion, mem_univ, true_and, hRz_eq, mem_product]
      exact exists_congr fun j => by
        rw [← decide_eq_decide.mp (congrFun hvx j),
          ← decide_eq_decide.mp (congrFun hvy j)]) hdXY_pos
  have hdrop_rel : (1 / (2 : ℝ) ^ (45 : ℕ)) ≤ bipEntropyDrop EXY pX pY / dXY := by
    rw [le_div_iff₀ hdXY_pos]
    have hsq : (1 / (4096 : ℝ)) ^ 2 ≤ (βW zs₀ - αW zs₀) ^ 2 := by nlinarith only [hzs₀]
    have h2 : 2 * dXY * (1 / (4096 : ℝ)) ^ 2 ≤ bipEntropyDrop EXY pX pY :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by simpa [αW, βW, dXY] using hdrop)
    have hconst : (1 / (2 : ℝ) ^ (45 : ℕ)) * dXY ≤ 2 * dXY * (1 / (4096 : ℝ)) ^ 2 := by
      nlinarith only [hdXY_pos]
    exact hconst.trans h2
  refine ⟨pX, pY, pZ, ?_⟩
  have hnonneg2 : 0 ≤ bipEntropyDrop EYZ pY pZ / dYZ :=
    div_nonneg (bipEntropyDrop_nonneg EYZ pY pZ) hdYZ_pos.le
  have hnonneg3 : 0 ≤ bipEntropyDrop EZX pZ pX / dZX :=
    div_nonneg (bipEntropyDrop_nonneg EZX pZ pX) hdZX_pos.le
  linarith only [hdrop_rel, hnonneg2, hnonneg3]

/-- **Fox's Single-Triple Relative Entropy Increment Lemma**:
Given nonempty finite sets `X, Y, Z` and relations `E_XY, E_YZ, E_ZX` with densities
`d_XY, d_YZ, d_ZX ≥ γ > 0` and triangle density `t_XYZ ≤ (1 / 2^30) * d_XY * d_YZ * d_ZX`, there
exist partitions `pX, pY, pZ` into at most `2^(⌈16 / γ²⌉ + 1)` parts each such that
`Δ(pX, pY) / d_XY + Δ(pY, pZ) / d_YZ + Δ(pZ, pX) / d_ZX ≥ 1 / 2^45`. -/
theorem fox_single_triple_increment {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (EXY : X → Y → Prop) (EYZ : Y → Z → Prop) (EZX : Z → X → Prop)
    [DecidableRel EXY] [DecidableRel EYZ] [DecidableRel EZX]
    {γ : ℝ} (hγ : 0 < γ)
    (hdXY : γ ≤ bipDensity EXY Finset.univ Finset.univ)
    (hdYZ : γ ≤ bipDensity EYZ Finset.univ Finset.univ)
    (hdZX : γ ≤ bipDensity EZX Finset.univ Finset.univ)
    (htri : (((Finset.univ : Finset (X × Y × Z)).filter fun t =>
        EXY t.1 t.2.1 ∧ EYZ t.2.1 t.2.2 ∧ EZX t.2.2 t.1).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) ≤
      (1 / (2 : ℝ) ^ (30 : ℕ)) *
        bipDensity EXY Finset.univ Finset.univ *
        bipDensity EYZ Finset.univ Finset.univ *
        bipDensity EZX Finset.univ Finset.univ) :
    let K := 2 ^ (Nat.ceil (16 / γ ^ 2) + 1)
    ∃ (pX : X → Fin K) (pY : Y → Fin K) (pZ : Z → Fin K),
      (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
        bipEntropyDrop EXY pX pY / bipDensity EXY Finset.univ Finset.univ +
        bipEntropyDrop EYZ pY pZ / bipDensity EYZ Finset.univ Finset.univ +
        bipEntropyDrop EZX pZ pX / bipDensity EZX Finset.univ Finset.univ := by
  classical
  dsimp only
  obtain ⟨hdXY_pos, hdYZ_pos, hdZX_pos, hXpos, hYpos, hZpos⟩ :=
    fox_triple_pos EXY EYZ EZX hγ hdXY hdYZ hdZX
  set dXY := bipDensity EXY Finset.univ Finset.univ
  set dYZ := bipDensity EYZ Finset.univ Finset.univ
  set dZX := bipDensity EZX Finset.univ Finset.univ
  set K := 2 ^ (Nat.ceil (16 / γ ^ 2) + 1)
  have hK2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ K := Nat.pow_le_pow_right Nat.two_pos (by omega)
    simpa using this
  have hKpos : 0 < K := by omega
  let binFin (b : Bool) : Fin K := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hbin_inj : Function.Injective binFin := by
    intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [binFin, Fin.ext_iff]
  have hEXY_card : (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) =
      dXY * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    simpa [dXY, Finset.card_univ] using
      bipEdgeCount_eq_bipDensity_mul EXY
        (A := (Finset.univ : Finset X)) (B := (Finset.univ : Finset Y))
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
  have hEYZ_card : (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) =
      dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) := by
    simpa [dYZ, Finset.card_univ] using
      bipEdgeCount_eq_bipDensity_mul EYZ
        (A := (Finset.univ : Finset Y)) (B := (Finset.univ : Finset Z))
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
        (by rw [Finset.card_univ]; exact Fintype.card_ne_zero)
  let NX (y : Y) : Finset X := Finset.univ.filter fun x => EXY x y
  let NZ (y : Y) : Finset Z := Finset.univ.filter fun z => EYZ y z
  let NY (z : Z) : Finset Y := Finset.univ.filter fun y => EYZ y z
  have hsum_NX : ∑ y : Y, ((NX y).card : ℝ) = (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) :=
    (card_univ_prod_filter_eq_sum EXY Finset.univ).symm
  have hsum_NZ : ∑ y : Y, ((NZ y).card : ℝ) = (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) :=
    (card_prod_univ_filter_eq_sum EYZ Finset.univ).symm
  have hsum_NY : ∑ z : Z, ((NY z).card : ℝ) = (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) :=
    (card_univ_prod_filter_eq_sum EYZ Finset.univ).symm
  have hsplit_Y_XY : ∀ (S : Finset Y),
      (1 / (16 : ℝ)) ≤ |((((Finset.univ : Finset X) ×ˢ S).filter fun p => EXY p.1 p.2).card : ℝ) /
          (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) -
        (S.card : ℝ) / (Fintype.card Y : ℝ)| →
      ∃ (pX : X → Fin K) (pY : Y → Fin K) (pZ : Z → Fin K),
        (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
          bipEntropyDrop EXY pX pY / dXY + bipEntropyDrop EYZ pY pZ / dYZ +
          bipEntropyDrop EZX pZ pX / dZX := by
    intro S hgap
    let pX : X → Fin K := fun _ => ⟨0, hKpos⟩
    let pY : Y → Fin K := fun y => binFin (decide (y ∈ S))
    let pZ : Z → Fin K := fun _ => ⟨0, hKpos⟩
    refine ⟨pX, pY, pZ, ?_⟩
    have hdrop := bipEntropyDrop_ge_two_mul_sq_of_cellUnion EXY pX pY (Finset.univ ×ˢ S)
      (fun x₁ x₂ y₁ y₂ _ hy => by
        have hiff : decide (y₁ ∈ S) = decide (y₂ ∈ S) := hbin_inj hy
        simp [mem_product, decide_eq_decide.mp hiff]) hdXY_pos
    have hα : (((Finset.univ : Finset X) ×ˢ S).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) =
        (S.card : ℝ) / (Fintype.card Y : ℝ) := by
      rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]; field_simp [hXpos.ne', hYpos.ne']
    rw [hα] at hdrop
    let Δ : ℝ :=
      ((((Finset.univ : Finset X) ×ˢ S).filter fun p => EXY p.1 p.2).card : ℝ) /
        (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) -
      (S.card : ℝ) / (Fintype.card Y : ℝ)
    have hsq : (1 / (256 : ℝ)) ≤ Δ ^ 2 := by
      have hgap' : (1 / (16 : ℝ)) ≤ |Δ| := hgap
      nlinarith only [hgap', sq_abs Δ]
    have h1 : (1 / (128 : ℝ)) ≤ bipEntropyDrop EXY pX pY / dXY := by
      rw [le_div_iff₀ hdXY_pos]
      change (1 / (128 : ℝ)) * dXY ≤ bipEntropyDrop EXY pX pY
      have hdrop' : 2 * dXY * Δ ^ 2 ≤ bipEntropyDrop EXY pX pY := hdrop
      nlinarith only [hdrop', hsq, hdXY_pos]
    have h2 : 0 ≤ bipEntropyDrop EYZ pY pZ / dYZ :=
      div_nonneg (bipEntropyDrop_nonneg _ _ _) hdYZ_pos.le
    have h3 : 0 ≤ bipEntropyDrop EZX pZ pX / dZX :=
      div_nonneg (bipEntropyDrop_nonneg _ _ _) hdZX_pos.le
    linarith only [h1, h2, h3, show (1 / (2 : ℝ) ^ (45 : ℕ)) ≤ 1 / 128 by norm_num]
  have hsplit_Y_YZ : ∀ (S : Finset Y),
      (1 / (16 : ℝ)) ≤ |(((S ×ˢ (Finset.univ : Finset Z)).filter fun p => EYZ p.1 p.2).card : ℝ) /
          (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) -
        (S.card : ℝ) / (Fintype.card Y : ℝ)| →
      ∃ (pX : X → Fin K) (pY : Y → Fin K) (pZ : Z → Fin K),
        (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
          bipEntropyDrop EXY pX pY / dXY + bipEntropyDrop EYZ pY pZ / dYZ +
          bipEntropyDrop EZX pZ pX / dZX := by
    intro S hgap
    let pX : X → Fin K := fun _ => ⟨0, hKpos⟩
    let pY : Y → Fin K := fun y => binFin (decide (y ∈ S))
    let pZ : Z → Fin K := fun _ => ⟨0, hKpos⟩
    refine ⟨pX, pY, pZ, ?_⟩
    have hdrop := bipEntropyDrop_ge_two_mul_sq_of_cellUnion EYZ pY pZ (S ×ˢ Finset.univ)
      (fun y₁ y₂ z₁ z₂ hy _ => by
        have hiff : decide (y₁ ∈ S) = decide (y₂ ∈ S) := hbin_inj hy
        simp [mem_product, decide_eq_decide.mp hiff]) hdYZ_pos
    have hα : ((S ×ˢ (Finset.univ : Finset Z)).card : ℝ) /
        ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) =
        (S.card : ℝ) / (Fintype.card Y : ℝ) := by
      rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]; field_simp [hYpos.ne', hZpos.ne']
    rw [hα] at hdrop
    let Δ : ℝ :=
      (((S ×ˢ (Finset.univ : Finset Z)).filter fun p => EYZ p.1 p.2).card : ℝ) /
        (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) -
      (S.card : ℝ) / (Fintype.card Y : ℝ)
    have hsq : (1 / (256 : ℝ)) ≤ Δ ^ 2 := by
      have hgap' : (1 / (16 : ℝ)) ≤ |Δ| := hgap
      nlinarith only [hgap', sq_abs Δ]
    have h2 : (1 / (128 : ℝ)) ≤ bipEntropyDrop EYZ pY pZ / dYZ := by
      rw [le_div_iff₀ hdYZ_pos]
      have hdrop' : 2 * dYZ * Δ ^ 2 ≤ bipEntropyDrop EYZ pY pZ := hdrop
      nlinarith only [hdrop', hsq, hdYZ_pos]
    have h1 : 0 ≤ bipEntropyDrop EXY pX pY / dXY :=
      div_nonneg (bipEntropyDrop_nonneg _ _ _) hdXY_pos.le
    have h3 : 0 ≤ bipEntropyDrop EZX pZ pX / dZX :=
      div_nonneg (bipEntropyDrop_nonneg _ _ _) hdZX_pos.le
    linarith only [h1, h2, h3, show (1 / (2 : ℝ) ^ (45 : ℕ)) ≤ 1 / 128 by norm_num]
  have hsplit_Z_YZ : ∀ (S : Finset Z),
      (1 / (1024 : ℝ)) ≤ |((((Finset.univ : Finset Y) ×ˢ S).filter fun p => EYZ p.1 p.2).card : ℝ) /
          (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) -
        (S.card : ℝ) / (Fintype.card Z : ℝ)| →
      ∃ (pX : X → Fin K) (pY : Y → Fin K) (pZ : Z → Fin K),
        (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
          bipEntropyDrop EXY pX pY / dXY + bipEntropyDrop EYZ pY pZ / dYZ +
          bipEntropyDrop EZX pZ pX / dZX := by
    intro S hgap
    let pX : X → Fin K := fun _ => ⟨0, hKpos⟩
    let pY : Y → Fin K := fun _ => ⟨0, hKpos⟩
    let pZ : Z → Fin K := fun z => binFin (decide (z ∈ S))
    refine ⟨pX, pY, pZ, ?_⟩
    have hdrop := bipEntropyDrop_ge_two_mul_sq_of_cellUnion EYZ pY pZ (Finset.univ ×ˢ S)
      (fun y₁ y₂ z₁ z₂ _ hz => by
        have hiff : decide (z₁ ∈ S) = decide (z₂ ∈ S) := hbin_inj hz
        simp [mem_product, decide_eq_decide.mp hiff]) hdYZ_pos
    have hα : (((Finset.univ : Finset Y) ×ˢ S).card : ℝ) /
        ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) =
        (S.card : ℝ) / (Fintype.card Z : ℝ) := by
      rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]; field_simp [hYpos.ne', hZpos.ne']
    rw [hα] at hdrop
    let Δ : ℝ :=
      ((((Finset.univ : Finset Y) ×ˢ S).filter fun p => EYZ p.1 p.2).card : ℝ) /
        (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) -
      (S.card : ℝ) / (Fintype.card Z : ℝ)
    have hsq : (1 / (1048576 : ℝ)) ≤ Δ ^ 2 := by
      have hgap' : (1 / (1024 : ℝ)) ≤ |Δ| := hgap
      nlinarith only [hgap', sq_abs Δ]
    have h2 : (1 / (524288 : ℝ)) ≤ bipEntropyDrop EYZ pY pZ / dYZ := by
      rw [le_div_iff₀ hdYZ_pos]
      have hdrop' : 2 * dYZ * Δ ^ 2 ≤ bipEntropyDrop EYZ pY pZ := hdrop
      nlinarith only [hdrop', hsq, hdYZ_pos]
    have h1 : 0 ≤ bipEntropyDrop EXY pX pY / dXY :=
      div_nonneg (bipEntropyDrop_nonneg _ _ _) hdXY_pos.le
    have h3 : 0 ≤ bipEntropyDrop EZX pZ pX / dZX :=
      div_nonneg (bipEntropyDrop_nonneg _ _ _) hdZX_pos.le
    linarith only [h1, h2, h3, show (1 / (2 : ℝ) ^ (45 : ℕ)) ≤ 1 / 524288 by norm_num]
  -- Step 1: 5 degree-regularity checks.
  let YlowX : Finset Y :=
    Finset.univ.filter fun y => ((NX y).card : ℝ) < (dXY / 2) * (Fintype.card X : ℝ)
  let YlowZ : Finset Y :=
    Finset.univ.filter fun y => ((NZ y).card : ℝ) < (dYZ / 2) * (Fintype.card Z : ℝ)
  let YhighX : Finset Y :=
    Finset.univ.filter fun y => 16 * dXY * (Fintype.card X : ℝ) < ((NX y).card : ℝ)
  let YhighZ : Finset Y :=
    Finset.univ.filter fun y => 16 * dYZ * (Fintype.card Z : ℝ) < ((NZ y).card : ℝ)
  let Zhigh : Finset Z :=
    Finset.univ.filter fun z => 2048 * dYZ * (Fintype.card Y : ℝ) < ((NY z).card : ℝ)
  by_cases h1 : (Fintype.card Y : ℝ) / 8 ≤ (YlowX.card : ℝ)
  · apply hsplit_Y_XY YlowX
    have hβ : ((((Finset.univ : Finset X) ×ˢ YlowX).filter fun p => EXY p.1 p.2).card : ℝ) /
        (bipEdgeCount EXY Finset.univ Finset.univ : ℝ) ≤
        ((YlowX.card : ℝ) / (Fintype.card Y : ℝ)) / 2 := by
      rw [card_univ_prod_filter_eq_sum EXY YlowX, hEXY_card, div_le_iff₀ (by positivity)]
      calc ∑ y ∈ YlowX, ((NX y).card : ℝ)
          ≤ ∑ _y ∈ YlowX, (dXY / 2) * (Fintype.card X : ℝ) :=
            Finset.sum_le_sum fun y hy => (mem_filter.mp hy).2.le
        _ = (YlowX.card : ℝ) * ((dXY / 2) * (Fintype.card X : ℝ)) := by simp [nsmul_eq_mul]
        _ = ((YlowX.card : ℝ) / (Fintype.card Y : ℝ)) / 2 *
              (dXY * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
            field_simp [hYpos.ne']
    have hα : (1 / (8 : ℝ)) ≤ (YlowX.card : ℝ) / (Fintype.card Y : ℝ) := by
      rw [le_div_iff₀ hYpos]; linarith only [h1]
    rw [abs_of_nonpos (by linarith only [hα, hβ])]; linarith only [hα, hβ]
  push Not at h1
  by_cases h2 : (Fintype.card Y : ℝ) / 8 ≤ (YlowZ.card : ℝ)
  · apply hsplit_Y_YZ YlowZ
    have hβ : (((YlowZ ×ˢ (Finset.univ : Finset Z)).filter fun p => EYZ p.1 p.2).card : ℝ) /
        (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ) ≤
        ((YlowZ.card : ℝ) / (Fintype.card Y : ℝ)) / 2 := by
      rw [card_prod_univ_filter_eq_sum EYZ YlowZ, hEYZ_card, div_le_iff₀ (by positivity)]
      calc ∑ y ∈ YlowZ, ((NZ y).card : ℝ)
          ≤ ∑ _y ∈ YlowZ, (dYZ / 2) * (Fintype.card Z : ℝ) :=
            Finset.sum_le_sum fun y hy => (mem_filter.mp hy).2.le
        _ = (YlowZ.card : ℝ) * ((dYZ / 2) * (Fintype.card Z : ℝ)) := by simp [nsmul_eq_mul]
        _ = ((YlowZ.card : ℝ) / (Fintype.card Y : ℝ)) / 2 *
              (dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ))) := by
            field_simp [hYpos.ne']
    have hα : (1 / (8 : ℝ)) ≤ (YlowZ.card : ℝ) / (Fintype.card Y : ℝ) := by
      rw [le_div_iff₀ hYpos]; linarith only [h2]
    rw [abs_of_nonpos (by linarith only [hα, hβ])]; linarith only [hα, hβ]
  push Not at h2
  have hYhighX_card : (YhighX.card : ℝ) ≤ (Fintype.card Y : ℝ) / 16 := by
    have hsum : (YhighX.card : ℝ) * (16 * dXY * (Fintype.card X : ℝ)) ≤
        dXY * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      calc (YhighX.card : ℝ) * (16 * dXY * (Fintype.card X : ℝ))
          = ∑ _y ∈ YhighX, 16 * dXY * (Fintype.card X : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ y ∈ YhighX, ((NX y).card : ℝ) := Finset.sum_le_sum fun y hy => (mem_filter.mp hy).2.le
        _ ≤ ∑ y : Y, ((NX y).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ = dXY * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by rw [hsum_NX, hEXY_card]
    have hpos : 0 < 16 * dXY * (Fintype.card X : ℝ) := by positivity
    nlinarith only [hsum, hpos]
  have hYhighZ_card : (YhighZ.card : ℝ) ≤ (Fintype.card Y : ℝ) / 16 := by
    have hsum : (YhighZ.card : ℝ) * (16 * dYZ * (Fintype.card Z : ℝ)) ≤
        dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) := by
      calc (YhighZ.card : ℝ) * (16 * dYZ * (Fintype.card Z : ℝ))
          = ∑ _y ∈ YhighZ, 16 * dYZ * (Fintype.card Z : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ y ∈ YhighZ, ((NZ y).card : ℝ) := Finset.sum_le_sum fun y hy => (mem_filter.mp hy).2.le
        _ ≤ ∑ y : Y, ((NZ y).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ = dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) := by rw [hsum_NZ, hEYZ_card]
    have hpos : 0 < dYZ * (Fintype.card Z : ℝ) := by positivity
    nlinarith only [hsum, hpos]
  have hZhigh_card : (Zhigh.card : ℝ) ≤ (Fintype.card Z : ℝ) / 2048 := by
    have hsum : (Zhigh.card : ℝ) * (2048 * dYZ * (Fintype.card Y : ℝ)) ≤
        dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) := by
      calc (Zhigh.card : ℝ) * (2048 * dYZ * (Fintype.card Y : ℝ))
          = ∑ _z ∈ Zhigh, 2048 * dYZ * (Fintype.card Y : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ z ∈ Zhigh, ((NY z).card : ℝ) := Finset.sum_le_sum fun z hz => (mem_filter.mp hz).2.le
        _ ≤ ∑ z : Z, ((NY z).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        _ = dYZ * ((Fintype.card Y : ℝ) * (Fintype.card Z : ℝ)) := by rw [hsum_NY, hEYZ_card]
    have hpos : 0 < dYZ * (Fintype.card Y : ℝ) := by positivity
    nlinarith only [hsum, hpos]
  by_cases h3 : (1 / (8 : ℝ)) ≤
      ((((Finset.univ : Finset X) ×ˢ YhighX).filter fun p => EXY p.1 p.2).card : ℝ) /
        (bipEdgeCount EXY Finset.univ Finset.univ : ℝ)
  · apply hsplit_Y_XY YhighX
    have hα : (YhighX.card : ℝ) / (Fintype.card Y : ℝ) ≤ 1 / 16 := by
      rw [div_le_iff₀ hYpos]; linarith only [hYhighX_card]
    rw [abs_of_nonneg (by linarith only [h3, hα])]; linarith only [h3, hα]
  push Not at h3
  by_cases h4 : (1 / (8 : ℝ)) ≤
      (((YhighZ ×ˢ (Finset.univ : Finset Z)).filter fun p => EYZ p.1 p.2).card : ℝ) /
        (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ)
  · apply hsplit_Y_YZ YhighZ
    have hα : (YhighZ.card : ℝ) / (Fintype.card Y : ℝ) ≤ 1 / 16 := by
      rw [div_le_iff₀ hYpos]; linarith only [hYhighZ_card]
    rw [abs_of_nonneg (by linarith only [h4, hα])]; linarith only [h4, hα]
  push Not at h4
  by_cases h5 : (1 / (512 : ℝ)) ≤
      ((((Finset.univ : Finset Y) ×ˢ Zhigh).filter fun p => EYZ p.1 p.2).card : ℝ) /
        (bipEdgeCount EYZ Finset.univ Finset.univ : ℝ)
  · apply hsplit_Z_YZ Zhigh
    have hα : (Zhigh.card : ℝ) / (Fintype.card Z : ℝ) ≤ 1 / 2048 := by
      rw [div_le_iff₀ hZpos]; linarith only [hZhigh_card]
    rw [abs_of_nonneg (by linarith only [h5, hα])]; linarith only [h5, hα]
  push Not at h5
  -- Step 2: Construct `Yg = Y \ (YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ)`, which has `|Yg| ≥ |Y| / 2`.
  let Yg : Finset Y := Finset.univ \ (YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ)
  have hYg_card : (Fintype.card Y : ℝ) / 2 ≤ (Yg.card : ℝ) := by
    have hbad : (YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ).card ≤
        YlowX.card + YlowZ.card + YhighX.card + YhighZ.card := by
      calc (YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ).card
          ≤ (YlowX ∪ YlowZ ∪ YhighX).card + YhighZ.card := Finset.card_union_le _ _
        _ ≤ (YlowX ∪ YlowZ).card + YhighX.card + YhighZ.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ YlowX.card + YlowZ.card + YhighX.card + YhighZ.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hsub : (Fintype.card Y : ℝ) ≤
        (Yg.card : ℝ) + ((YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ).card : ℝ) := by
      have : Fintype.card Y = Yg.card + (YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ).card := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset Y)
          (YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ)
        simpa [Yg] using this.symm
      exact_mod_cast this.le
    have hbadR : ((YlowX ∪ YlowZ ∪ YhighX ∪ YhighZ).card : ℝ) ≤
        (YlowX.card : ℝ) + (YlowZ.card : ℝ) + (YhighX.card : ℝ) + (YhighZ.card : ℝ) := by
      exact_mod_cast hbad
    linarith only [hsub, hbadR, h1, h2, hYhighX_card, hYhighZ_card]
  have hYg_pos : (0 : ℝ) < (Yg.card : ℝ) := lt_of_lt_of_le (by positivity) hYg_card
  have hYg_bounds : ∀ y ∈ Yg,
      (dXY / 2) * (Fintype.card X : ℝ) ≤ (NX y).card ∧
      ((NX y).card : ℝ) ≤ 16 * dXY * (Fintype.card X : ℝ) ∧
      (dYZ / 2) * (Fintype.card Z : ℝ) ≤ (NZ y).card ∧
      ((NZ y).card : ℝ) ≤ 16 * dYZ * (Fintype.card Z : ℝ) := by
    intro y hy
    have hnot := (mem_sdiff.mp hy).2
    have h1n : y ∉ YlowX := fun h => hnot (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have h2n : y ∉ YlowZ :=
      fun h => hnot (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have h3n : y ∉ YhighX := fun h => hnot (mem_union_left _ (mem_union_right _ h))
    have h4n : y ∉ YhighZ := fun h => hnot (mem_union_right _ h)
    refine ⟨not_lt.mp fun h => h1n (mem_filter.mpr ⟨mem_univ _, h⟩),
      not_lt.mp fun h => h3n (mem_filter.mpr ⟨mem_univ _, h⟩),
      not_lt.mp fun h => h2n (mem_filter.mpr ⟨mem_univ _, h⟩),
      not_lt.mp fun h => h4n (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  have hsum_q : (dXY * dYZ / 4) * ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) ≤
      ∑ p : X × Z, ((Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card : ℝ) / (Yg.card : ℝ) := by
    have hswap : ∑ p : X × Z, ((Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card : ℝ) =
        ∑ y ∈ Yg, ((NX y).card : ℝ) * ((NZ y).card : ℝ) := by
      have hnat : ∑ p : X × Z, (Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card =
          ∑ y ∈ Yg, (NX y).card * (NZ y).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Fintype.sum_prod_type]
        have h1' : ∀ x : X, (∑ z : Z, if EXY x y ∧ EYZ y z then 1 else 0) =
            (if EXY x y then 1 else 0) * (NZ y).card := fun x => by
          by_cases hx : EXY x y
          · simp only [hx, true_and, ↓reduceIte, one_mul, NZ, Finset.card_eq_sum_ones,
              Finset.sum_filter]
          · simp [hx]
        simp_rw [h1', ← Finset.sum_mul, NX, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact_mod_cast hnat
    calc (dXY * dYZ / 4) * ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ))
        = (∑ _y ∈ Yg, ((dXY / 2) * (Fintype.card X : ℝ)) * ((dYZ / 2) * (Fintype.card Z : ℝ))) /
            (Yg.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hYg_pos.ne']; ring
      _ ≤ (∑ y ∈ Yg, ((NX y).card : ℝ) * ((NZ y).card : ℝ)) / (Yg.card : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun y hy =>
              mul_le_mul (hYg_bounds y hy).1 (hYg_bounds y hy).2.2.1
                (mul_nonneg (div_nonneg hdYZ_pos.le (by norm_num)) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _))
            hYg_pos.le
      _ = ∑ p : X × Z, ((Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card : ℝ) / (Yg.card : ℝ) := by
          rw [← Finset.sum_div, hswap]
  by_cases hCaseA : ((Fintype.card X : ℝ) * (Fintype.card Z : ℝ)) / (2 : ℝ) ^ (22 : ℕ) ≤
      (((Finset.univ : Finset (X × Z)).filter fun p =>
        dXY * dYZ / 8 ≤
          ((Yg.filter fun y => EXY p.1 y ∧ EYZ y p.2).card : ℝ) / (Yg.card : ℝ)).card : ℝ)
  · exact fox_case_a_increment EXY EYZ EZX hγ hdXY hdYZ hdZX htri Yg hYg_card hCaseA
  · push Not at hCaseA
    exact fox_case_b_increment EXY EYZ EZX hγ hdXY hdYZ hdZX Yg hYg_card
      (fun y hy => ⟨(hYg_bounds y hy).2.1, (hYg_bounds y hy).2.2.2⟩)
      Zhigh rfl h5 hsum_q hCaseA

end SingleTriple

end Papers.arxiv_2302_11476
