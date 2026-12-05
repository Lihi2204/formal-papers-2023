module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangliang Kong, "Locally Repairable
   Convertible Codes With Optimal Access Costs", arXiv:2308.06802,
   https://arxiv.org/abs/2308.06802, DOI: https://doi.org/10.1109/tit.2024.3435346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06802.LRCMerge
public import Papers.arxiv_2308_06802.LRCMatrixExists
import Mathlib.FieldTheory.Finite.Basic

/-!
# Multiplicative-Coset Family of Optimal LRCCs and Concrete `ZMod 19` Instantiation

This module completes the locally repairable convertible code (LRCC) constructions of Section III
under standard Lean axioms by assembling the conversion-matrix existence theorem
(`LRCMatrixExists`) with the good-polynomial merge constructions (`LRCMerge`):

* Explicit multiplicative-coset family `lrcCosetConvertibleCode` over any finite field `F`
  satisfying `k * (r + 1) ∣ Fintype.card F - 1` and
  `k * (r + 1) * max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) + 1 ≤ Fintype.card F`, proving that it is an
  `((k + lI)(r + 1), k * r, r; (ζ * k + lF)(r + 1), ζ * (k * r), r)` optimal LRCC with write access
  cost `lF * (r + 1)`, read access cost `ζ * lF * r`, and optimal access cost
  (`lrcCosetConvertibleCode_isOptimalLRCC_and_costs` and
  `lrcCosetConvertibleCode_attains_accessCost_lower_bound`).
* Concrete `[9, 4, 2; 15, 8, 2]` optimal LRCC `lrcExampleConvertibleCode` over `ZMod 19` from
  Example 3.1, together with its parity evaluation formulas `lrcExampleMergeMap_eval_parity` and
  access-cost optimality (`lrcExampleConvertibleCode_isOptimalLRCC_and_costs`).

## Main declarations

* `Papers.arxiv_2308_06802.lrcCosetConvertibleCode`,
  `Papers.arxiv_2308_06802.lrcCosetConvertibleCode_isOptimalLRCC_and_costs`,
  `Papers.arxiv_2308_06802.lrcCosetConvertibleCode_attains_accessCost_lower_bound`:
  multiplicative-coset family of optimal LRCCs with optimal access costs.
* `Papers.arxiv_2308_06802.lrcExampleMergeMap`,
  `Papers.arxiv_2308_06802.lrcExampleMergeMap_eval_parity`,
  `Papers.arxiv_2308_06802.lrcExampleConvertibleCode`,
  `Papers.arxiv_2308_06802.lrcExampleConvertibleCode_isOptimalLRCC_and_costs`:
  Example 3.1 `[9, 4, 2; 15, 8, 2]` optimal LRCC over `ZMod 19` with write access cost `3` and read
  access cost `4`.

## Source correspondence

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  `arXiv:2308.06802` (`main.tex`):
  `\label{ex2}`, `\label{rmk1}`.

## Formalization Notes

* In Corollary 3.2 (`\label{coro3}`, `main.tex:1032`), the prose writes `n^F = (k + l^F)(r + 1)`
  instead of `n^F = (ζ * k + l^F)(r + 1)` and writes unindexed `l(r + 1)` / `ζ l r` for
  `l^F(r + 1)` / `ζ l^F r`; see `README.md#formalization-notes` and
  `erratum_section_3_zmod_19_counterexample` in `LRCMerge.lean`.
-/

public section

namespace Papers.arxiv_2308_06802

open Polynomial TauCeti InformationTheory
open scoped Matrix

/-! ### Multiplicative-coset family of optimal LRCCs over finite fields -/

section CosetLRCCFamily

private lemma pow_injOn_lt_orderOf_lrc {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (Nat.le_of_not_le hab)).symm
  have hsub : g ^ (b - a) = 1 :=
    mul_left_cancel (a := g ^ a) (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, h])
  have hzero := Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_iff_pow_eq_one.mpr hsub) (by omega)
  omega

private lemma coset_block_inj {F : Type*} [Field F] {d k r s₁ s₂ i₁ i₂ j₁ j₂ : ℕ} {g₀ : Fˣ}
    (hord : orderOf g₀ = d * (k * (r + 1))) (hs₁ : s₁ < d) (hs₂ : s₂ < d)
    (hi₁ : i₁ < k) (hi₂ : i₂ < k) (hj₁ : j₁ < r + 1) (hj₂ : j₂ < r + 1)
    (heq : ((g₀ ^ (s₁ + d * (i₁ + j₁ * k)) : Fˣ) : F) =
      ((g₀ ^ (s₂ + d * (i₂ + j₂ * k)) : Fˣ) : F)) :
    s₁ = s₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  have hd_pos : 0 < d := by omega
  have hk_pos : 0 < k := by omega
  have ht₁ : i₁ + j₁ * k < k * (r + 1) := by
    calc i₁ + j₁ * k < k + j₁ * k := Nat.add_lt_add_right hi₁ _
      _ = k * (j₁ + 1) := by ring
      _ ≤ k * (r + 1) := Nat.mul_le_mul_left k hj₁
  have ht₂ : i₂ + j₂ * k < k * (r + 1) := by
    calc i₂ + j₂ * k < k + j₂ * k := Nat.add_lt_add_right hi₂ _
      _ = k * (j₂ + 1) := by ring
      _ ≤ k * (r + 1) := Nat.mul_le_mul_left k hj₂
  have hlt₁ : s₁ + d * (i₁ + j₁ * k) < orderOf g₀ := by
    rw [hord]; calc s₁ + d * (i₁ + j₁ * k) < d + d * (i₁ + j₁ * k) := Nat.add_lt_add_right hs₁ _
      _ = d * (i₁ + j₁ * k + 1) := by ring
      _ ≤ d * (k * (r + 1)) := Nat.mul_le_mul_left d ht₁
  have hlt₂ : s₂ + d * (i₂ + j₂ * k) < orderOf g₀ := by
    rw [hord]; calc s₂ + d * (i₂ + j₂ * k) < d + d * (i₂ + j₂ * k) := Nat.add_lt_add_right hs₂ _
      _ = d * (i₂ + j₂ * k + 1) := by ring
      _ ≤ d * (k * (r + 1)) := Nat.mul_le_mul_left d ht₂
  have hexp := pow_injOn_lt_orderOf_lrc hlt₁ hlt₂ (Units.ext heq)
  have hs : s₁ = s₂ := by
    have hm := congrArg (· % d) hexp
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at hm
  subst hs
  have ht : i₁ + j₁ * k = i₂ + j₂ * k := Nat.mul_left_cancel hd_pos (Nat.add_left_cancel hexp)
  have hi : i₁ = i₂ := by
    have hm := congrArg (· % k) ht
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hm
  subst hi
  exact ⟨rfl, rfl, Nat.mul_right_cancel hk_pos (Nat.add_left_cancel ht)⟩

private lemma coset_pow_r_add_one_const {F : Type*} [Field F] {d k r : ℕ} {g₀ : Fˣ}
    (hord : orderOf g₀ = d * (k * (r + 1))) (s i j : ℕ) :
    (((g₀ ^ (s + d * (i + j * k)) : Fˣ) : F)) ^ (r + 1) =
      (((g₀ ^ (s + d * i) : Fˣ) : F)) ^ (r + 1) := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul]
  congr 1
  have hexp : (s + d * (i + j * k)) * (r + 1) =
      (s + d * i) * (r + 1) + (d * (k * (r + 1))) * j := by ring
  rw [hexp, pow_add, ← hord, pow_mul g₀ (orderOf g₀) j, pow_orderOf_eq_one, one_pow, mul_one]

private lemma div_lt_ceil_rat_div {lI k u : ℕ} (hk : 1 ≤ k) (hu : u < lI) :
    u / k < ⌈(lI : ℚ) / k⌉₊ := by
  have hk_q : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hle_q : (lI : ℚ) ≤ (⌈(lI : ℚ) / k⌉₊ : ℚ) * k :=
    (div_le_iff₀ hk_q).mp (Nat.le_ceil _)
  have hle : lI ≤ ⌈(lI : ℚ) / k⌉₊ * k := by exact_mod_cast hle_q
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hu (by simpa [Nat.mul_comm] using hle))

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def lrcCosetBundled {ζ r k lI lF : ℕ}
    (hζ : 2 ≤ ζ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hlF : lF ≤ min k lI)
    (hdvd : k * (r + 1) ∣ Fintype.card F - 1)
    (hcard : k * (r + 1) * max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) + 1 ≤ Fintype.card F) :
    { L : LinearMergeConvertibleCode F
        (Fin ((k + lI) * (r + 1))) (Fin ((ζ * k + lF) * (r + 1))) (k * r) ζ //
      L.IsOptimalLRCC r r ∧ L.writeAccessCost = lF * (r + 1) ∧
        L.readAccessCost = ζ * lF * r } := by
  let _ : NeZero ζ := ⟨by omega⟩
  have ⟨hlF_k, hlF_lI⟩ := le_min_iff.mp hlF
  let g₀ : Fˣ := (IsCyclic.exists_generator (α := Fˣ)).choose
  have hg₀_ord : orderOf g₀ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (IsCyclic.exists_generator (α := Fˣ)).choose_spec,
      Nat.card_units, Nat.card_eq_fintype_card]
  let m := k * (r + 1)
  have hm_pos : 1 ≤ m := Nat.mul_pos hk (by omega)
  let d := (Fintype.card F - 1) / m
  have hdm : d * m = Fintype.card F - 1 := Nat.div_mul_cancel hdvd
  have hord : orderOf g₀ = d * (k * (r + 1)) := hg₀_ord.trans hdm.symm
  let ζ₀ := max ζ (⌈(lI : ℚ) / k⌉₊ + 1)
  have hmax_eq : max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) = ζ₀ + 1 := by
    dsimp only [ζ₀]; omega
  have hd_ge : ζ₀ + 1 ≤ d := by
    have hmul : m * (ζ₀ + 1) ≤ m * d := by
      rw [Nat.mul_comm m d, hdm, ← hmax_eq]
      exact Nat.le_sub_one_of_lt hcard
    exact Nat.le_of_mul_le_mul_left hmul hm_pos
  have hs_lt_ζ₀ : ∀ s : Fin ζ, s.1 < ζ₀ := fun s ↦ lt_of_lt_of_le s.isLt (le_max_left _ _)
  have hs_lt_d : ∀ s : Fin ζ, s.1 < d := fun s ↦ lt_of_lt_of_le (hs_lt_ζ₀ s) (by omega)
  let g : F[X] := X ^ (r + 1)
  have hg : g.natDegree = r + 1 := Polynomial.natDegree_X_pow (r + 1)
  let a : Fin ζ → Fin k → Fin (r + 1) → F :=
    fun s i j ↦ ((g₀ ^ (s.1 + d * (i.1 + j.1 * k)) : Fˣ) : F)
  let c : Fin lF → Fin (r + 1) → F :=
    fun t j ↦ ((g₀ ^ (ζ₀ + d * (t.1 + j.1 * k)) : Fˣ) : F)
  let b : Fin (lI - lF) → Fin (r + 1) → F :=
    fun u j ↦ ((g₀ ^ ((1 + u.1 / k) + d * ((u.1 % k) + j.1 * k)) : Fˣ) : F)
  have hu_div_lt : ∀ u : Fin (lI - lF), 1 + u.1 / k < ζ₀ := fun u ↦ by
    have hlt := div_lt_ceil_rat_div hk (show u.1 < lI by omega)
    exact lt_of_lt_of_le (by omega) (le_max_right ζ (⌈(lI : ℚ) / k⌉₊ + 1))
  have ha : ∀ s i, Function.Injective (a s i) := fun s i j₁ j₂ h ↦ Fin.ext <|
    (coset_block_inj hord (hs_lt_d s) (hs_lt_d s) i.isLt i.isLt j₁.isLt j₂.isLt h).2.2
  have hc : ∀ t, Function.Injective (c t) := fun t j₁ j₂ h ↦ Fin.ext <|
    (coset_block_inj hord (by omega) (by omega) (lt_of_lt_of_le t.isLt hlF_k)
      (lt_of_lt_of_le t.isLt hlF_k) j₁.isLt j₂.isLt h).2.2
  have hb : ∀ u, Function.Injective (b u) := fun u j₁ j₂ h ↦ Fin.ext <|
    (coset_block_inj hord (lt_trans (hu_div_lt u) (by omega))
      (lt_trans (hu_div_lt u) (by omega)) (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)
      j₁.isLt j₂.isLt h).2.2
  have hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)) :=
    fun p₁ p₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hx₂
      obtain ⟨hs, hi, -⟩ := coset_block_inj hord (hs_lt_d p₂.1) (hs_lt_d p₁.1) p₂.2.isLt p₁.2.isLt
        j₂.isLt j₁.isLt heq
      exact hne (Prod.ext (Fin.ext hs.symm) (Fin.ext hi.symm))
  have hC : Pairwise fun t₁ t₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c t₁)) (Finset.univ.image (c t₂)) :=
    fun t₁ t₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hx₂
      obtain ⟨-, ht, -⟩ := coset_block_inj hord (by omega) (by omega)
        (lt_of_lt_of_le t₂.isLt hlF_k) (lt_of_lt_of_le t₁.isLt hlF_k) j₂.isLt j₁.isLt heq
      exact hne (Fin.ext ht.symm)
  have hB : Pairwise fun u₁ u₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b u₁)) (Finset.univ.image (b u₂)) :=
    fun u₁ u₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hx₂
      obtain ⟨hdiv, hmod, -⟩ := coset_block_inj hord (lt_trans (hu_div_lt u₂) (by omega))
        (lt_trans (hu_div_lt u₁) (by omega)) (Nat.mod_lt _ hk) (Nat.mod_lt _ hk)
        j₂.isLt j₁.isLt heq
      have hdiv' : u₁.1 / k = u₂.1 / k := by omega
      have hu_eq : u₁.1 = u₂.1 := by
        rw [← Nat.div_add_mod u₁.1 k, ← Nat.div_add_mod u₂.1 k, hdiv', hmod.symm]
      exact hne (Fin.ext hu_eq)
  have hAC : ∀ s i t, Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c t)) :=
    fun s i t ↦ Finset.disjoint_left.mpr fun _ hxA hxC ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hxC
      have hs := (coset_block_inj hord (by omega) (hs_lt_d s) (lt_of_lt_of_le t.isLt hlF_k)
        i.isLt j₂.isLt j₁.isLt heq).1
      have := hs_lt_ζ₀ s
      omega
  have hBA₀ : ∀ u i, Disjoint (Finset.univ.image (b u)) (Finset.univ.image (a 0 i)) :=
    fun u i ↦ Finset.disjoint_left.mpr fun _ hxB hxA ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hxA
      have hs := (coset_block_inj hord (hs_lt_d 0) (lt_trans (hu_div_lt u) (by omega))
        i.isLt (Nat.mod_lt _ hk) j₂.isLt j₁.isLt heq).1
      rw [Fin.val_zero, Nat.one_add] at hs
      exact Nat.succ_ne_zero _ hs.symm
  have hBC : ∀ u t, Disjoint (Finset.univ.image (b u)) (Finset.univ.image (c t)) :=
    fun u t ↦ Finset.disjoint_left.mpr fun _ hxB hxC ↦ by
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hxC
      have hs := (coset_block_inj hord (by omega) (lt_trans (hu_div_lt u) (by omega))
        (lt_of_lt_of_le t.isLt hlF_k) (Nat.mod_lt _ hk) j₂.isLt j₁.isLt heq).1
      have := hu_div_lt u
      omega
  have hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0) := fun s i j ↦ by
    simp only [g, a, Polynomial.eval_pow, Polynomial.eval_X, Fin.val_zero, zero_mul, add_zero]
    exact coset_pow_r_add_one_const hord s.1 i.1 j.1
  have hgc : ∀ t j, g.eval (c t j) = g.eval (c t 0) := fun t j ↦ by
    simp only [g, c, Polynomial.eval_pow, Polynomial.eval_X, Fin.val_zero, zero_mul, add_zero]
    exact coset_pow_r_add_one_const hord ζ₀ t.1 j.1
  have hgb : ∀ u j, g.eval (b u j) = g.eval (b u 0) := fun u j ↦ by
    simp only [g, b, Polynomial.eval_pow, Polynomial.eval_X, Fin.val_zero, zero_mul, add_zero]
    exact coset_pow_r_add_one_const hord (1 + u.1 / k) (u.1 % k) j.1
  have hT : ∀ s : Fin ζ, s ≠ 0 → ∃ T : Matrix (Fin r) (Fin r) F,
      IsUnit T ∧ ∀ i : Fin k, mdsVandermondeGen (a s i) r = T * mdsVandermondeGen (a 0 i) r :=
    fun s _ ↦ ⟨Matrix.diagonal fun t : Fin r ↦ ((g₀ : F) ^ s.1) ^ (t : ℕ),
      (Matrix.isUnit_iff_isUnit_det _).mpr (by
        rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
          pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero g₀))),
      fun i ↦ by
        ext t j
        rw [Matrix.diagonal_mul, mdsVandermondeGen_apply, mdsVandermondeGen_apply]
        have has : a s i j = (g₀ : F) ^ s.1 * a 0 i j := by simp [a, pow_add]
        rw [has, mul_pow]⟩
  have hT' : ∀ s : Fin ζ, s ≠ 0 → ∃ T' : Matrix (Fin lF) (Fin lF) F,
      IsUnit T' ∧ mdsVandermondeGen (lrcBlockVal g (a s)) lF =
        T' * mdsVandermondeGen (lrcBlockVal g (a 0)) lF :=
    fun s _ ↦ ⟨Matrix.diagonal fun t : Fin lF ↦ ((g₀ : F) ^ (s.1 * (r + 1))) ^ (t : ℕ),
      (Matrix.isUnit_iff_isUnit_det _).mpr (by
        rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
          pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero g₀))),
      by
        ext t i
        rw [Matrix.diagonal_mul, mdsVandermondeGen_apply, mdsVandermondeGen_apply]
        have hgs : lrcBlockVal g (a s) i =
            (g₀ : F) ^ (s.1 * (r + 1)) * lrcBlockVal g (a 0) i := by
          have has0 : a s i 0 = (g₀ : F) ^ s.1 * a 0 i 0 := by simp [a, pow_add]
          simp [g, lrcBlockVal_apply, has0, mul_pow, pow_mul]
        rw [hgs, mul_pow]⟩
  have hMex := exists_lrcConversionMatrix_family hlF_k hg ha hc hA hC hAC hga hgc hT hT'
  let M := hMex.choose
  have hM := hMex.choose_spec
  obtain ⟨hcardI, hcardF, hOpt, hw, hrd⟩ :=
    lrcConstructionIV_isOptimalLRCC_and_costs hζ hk hr hlF_lI hg ha hc hb hA hC hB hAC hBA₀ hBC
      hga hgc hgb M hM
  let eI := Fintype.equivOfCardEq ((Fintype.card_fin ((k + lI) * (r + 1))).trans hcardI.symm)
  let eF := Fintype.equivOfCardEq ((Fintype.card_fin ((ζ * k + lF) * (r + 1))).trans hcardF.symm)
  refine ⟨(lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM).reindex eI eF,
    ?_, ?_, ?_⟩
  · simpa using hOpt
  · simp
  · simp

/-- **Explicit multiplicative-coset `[(k + lI)(r + 1), k * r, r; (ζ * k + lF)(r + 1), ζ * k * r, r]`
locally repairable convertible code** over a finite field `F` whenever
`k * (r + 1) ∣ Fintype.card F - 1` and
`k * (r + 1) * max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) + 1 ≤ Fintype.card F`. -/
noncomputable def lrcCosetConvertibleCode {ζ r k lI lF : ℕ}
    (hζ : 2 ≤ ζ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hlF : lF ≤ min k lI)
    (hdvd : k * (r + 1) ∣ Fintype.card F - 1)
    (hcard : k * (r + 1) * max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) + 1 ≤ Fintype.card F) :
    LinearMergeConvertibleCode F
      (Fin ((k + lI) * (r + 1))) (Fin ((ζ * k + lF) * (r + 1))) (k * r) ζ :=
  (lrcCosetBundled hζ hr hk hlF hdvd hcard).1

/-- **Multiplicative-coset optimal LRCC family theorem**: for `2 ≤ ζ`, `1 ≤ r`, `1 ≤ k`,
`lF ≤ min k lI`, `k * (r + 1) ∣ Fintype.card F - 1`, and
`k * (r + 1) * max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) + 1 ≤ Fintype.card F`, `lrcCosetConvertibleCode`
is an `((k + lI)(r + 1), k * r, r; (ζ * k + lF)(r + 1), ζ * (k * r), r)` optimal LRCC over `F` with
write access cost `lF * (r + 1)`, read access cost `ζ * lF * r`, and optimal access cost. -/
theorem lrcCosetConvertibleCode_isOptimalLRCC_and_costs {ζ r k lI lF : ℕ}
    (hζ : 2 ≤ ζ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hlF : lF ≤ min k lI)
    (hdvd : k * (r + 1) ∣ Fintype.card F - 1)
    (hcard : k * (r + 1) * max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) + 1 ≤ Fintype.card F) :
    let L := lrcCosetConvertibleCode hζ hr hk hlF hdvd hcard
    L.IsOptimalLRCC r r ∧ L.writeAccessCost = lF * (r + 1) ∧
      L.readAccessCost = ζ * lF * r ∧
      L.toMergeConvertibleCode.HasOptimalLRCCAccessCost r r := by
  obtain ⟨hOpt, hw, hrd⟩ := (lrcCosetBundled hζ hr hk hlF hdvd hcard).2
  exact ⟨hOpt, hw, hrd,
    hOpt.hasOptimalLRCCAccessCost_of_costs_eq (by simp) (le_min_iff.mp hlF).1 hw hrd⟩

/-- **Attainment of the Section IV access-cost lower bound**: the multiplicative-coset optimal LRCC
`lrcCosetConvertibleCode` attains both the write access lower bound `n^F - ζ * k * (r + 1)` and the
piecewise read access lower bound of Corollary 4.1 with equality. -/
theorem lrcCosetConvertibleCode_attains_accessCost_lower_bound {ζ r k lI lF : ℕ}
    (hζ : 2 ≤ ζ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hlF : lF ≤ min k lI)
    (hdvd : k * (r + 1) ∣ Fintype.card F - 1)
    (hcard : k * (r + 1) * max (ζ + 1) (⌈(lI : ℚ) / k⌉₊ + 2) + 1 ≤ Fintype.card F) :
    let L := lrcCosetConvertibleCode hζ hr hk hlF hdvd hcard
    let nF := Fintype.card (Fin ((ζ * k + lF) * (r + 1)))
    L.writeAccessCost = nF - ζ * k * (r + 1) ∧
      L.readAccessCost =
        if (ζ + 1) * k ≤ nF / (r + 1) then ζ * (k * r)
        else ζ * (r * (nF / (r + 1)) - ζ * (k * r)) := by
  dsimp only
  have hlF_k : lF ≤ k := (le_min_iff.mp hlF).1
  obtain ⟨-, hw, hrd, -⟩ :=
    lrcCosetConvertibleCode_isOptimalLRCC_and_costs hζ hr hk hlF hdvd hcard
  have hnF : Fintype.card (Fin ((ζ * k + lF) * (r + 1))) = (ζ * k + lF) * (r + 1) :=
    Fintype.card_fin _
  have hdiv : ((ζ * k + lF) * (r + 1)) / (r + 1) = ζ * k + lF :=
    Nat.mul_div_cancel _ (by omega)
  rw [hw, hrd, hnF, hdiv]
  refine ⟨by rw [Nat.add_mul, Nat.add_sub_cancel_left], ?_⟩
  split_ifs with hcond
  · have hlk : lF = k := by
      have : ζ * k + k ≤ ζ * k + lF := by simpa [Nat.add_mul, one_mul] using hcond
      omega
    subst hlk; ring
  · have hsub : r * (ζ * k + lF) - ζ * (k * r) = lF * r := by
      calc r * (ζ * k + lF) - ζ * (k * r)
          = ζ * (k * r) + lF * r - ζ * (k * r) := by ring_nf
        _ = lF * r := Nat.add_sub_cancel_left _ _
    rw [hsub, Nat.mul_assoc]

end CosetLRCCFamily

/-! ### Concrete `[9, 4, 2; 15, 8, 2]` optimal LRCC over `ZMod 19` -/

section Example3_1Code

local instance instFactPrimeNineteenLRCFamily : Fact (Nat.Prime 19) := ⟨by decide⟩

private lemma lrcExample_hg : (X ^ 3 : (ZMod 19)[X]).natDegree = 2 + 1 :=
  Polynomial.natDegree_X_pow 3

private lemma lrcExample_ha :
    ∀ (s : Fin 2) (i : Fin 2), Function.Injective (![lrcExampleA, lrcExampleB] s i) := by
  rw [lrcExampleA_def, lrcExampleB_def]
  intro s i; fin_cases s <;> fin_cases i <;> decide

private lemma lrcExample_hc : ∀ i : Fin 1, Function.Injective (lrcExampleC i) := by
  rw [lrcExampleC_def]; intro i; fin_cases i; decide

private lemma lrcExample_hA :
    Pairwise fun p₁ p₂ : Fin 2 × Fin 2 ↦
      Disjoint (Finset.univ.image (![lrcExampleA, lrcExampleB] p₁.1 p₁.2))
        (Finset.univ.image (![lrcExampleA, lrcExampleB] p₂.1 p₂.2)) := by
  rw [lrcExampleA_def, lrcExampleB_def]
  rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ hne
  fin_cases s₁ <;> fin_cases i₁ <;> fin_cases s₂ <;> fin_cases i₂ <;>
    first | exact absurd rfl hne | decide

private lemma lrcExample_hC :
    Pairwise fun i₁ i₂ : Fin 1 ↦
      Disjoint (Finset.univ.image (lrcExampleC i₁)) (Finset.univ.image (lrcExampleC i₂)) := by
  intro i₁ i₂ hne; fin_cases i₁; fin_cases i₂; exact absurd rfl hne

private lemma lrcExample_hAC :
    ∀ (s : Fin 2) (i : Fin 2) (i' : Fin 1),
      Disjoint (Finset.univ.image (![lrcExampleA, lrcExampleB] s i))
        (Finset.univ.image (lrcExampleC i')) := by
  rw [lrcExampleA_def, lrcExampleB_def, lrcExampleC_def]
  intro s i i'; fin_cases s <;> fin_cases i <;> fin_cases i' <;> decide

private lemma lrcExample_hga :
    ∀ (s : Fin 2) (i : Fin 2) (j : Fin 3),
      (X ^ 3 : (ZMod 19)[X]).eval (![lrcExampleA, lrcExampleB] s i j) =
        (X ^ 3 : (ZMod 19)[X]).eval (![lrcExampleA, lrcExampleB] s i 0) := by
  rw [lrcExampleA_def, lrcExampleB_def]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  intro s i j; fin_cases s <;> fin_cases i <;> fin_cases j <;> decide

private lemma lrcExample_hgc :
    ∀ (i : Fin 1) (j : Fin 3),
      (X ^ 3 : (ZMod 19)[X]).eval (lrcExampleC i j) =
        (X ^ 3 : (ZMod 19)[X]).eval (lrcExampleC i 0) := by
  rw [lrcExampleC_def]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  intro i j; fin_cases i; fin_cases j <;> decide

private lemma lrcExample_hM :
    ∀ s : Fin 2, s ≠ 0 →
      IsLRCConversionMatrix (X ^ 3 : (ZMod 19)[X]) (![lrcExampleA, lrcExampleB] 0)
        (![lrcExampleA, lrcExampleB] s) lrcExampleC ((fun _ : Fin 2 ↦ lrcExampleMatrix) s) := by
  intro s hs; fin_cases s
  · exact (hs rfl).elim
  · exact isLRCConversionMatrix_lrcExample

/-- Polynomial merge linear map `T(f_1, f_2)` for the concrete `[9, 4, 2; 15, 8, 2]` LRCC over
`ZMod 19` in Example 3.1. -/
noncomputable def lrcExampleMergeMap :
    (Fin 2 → goodPolySubmodule (X ^ 3 : (ZMod 19)[X]) 2 2) →ₗ[ZMod 19]
      goodPolySubmodule (X ^ 3 : (ZMod 19)[X]) (2 * 2) 2 :=
  lrcPolyMergeMap lrcExample_hg lrcExample_ha lrcExample_hA lrcExample_hga
    (fun _ ↦ lrcExampleMatrix)

/-- Explicit parity evaluation formulas for the Example 3.1 merge map `lrcExampleMergeMap` at
`c_1 = 4` and `c_2 = 9` over `ZMod 19`:
* `T(f_1, f_2)(4) = 4 * f_1(4) + 10 * (15 * f_2(4) - 7 * f_2(9))`,
* `T(f_1, f_2)(9) = 4 * f_1(9) + 10 * (11 * f_2(4) - 3 * f_2(9))`. -/
theorem lrcExampleMergeMap_eval_parity
    (f : Fin 2 → goodPolySubmodule (X ^ 3 : (ZMod 19)[X]) 2 2) :
    (lrcExampleMergeMap f).1.eval 4 =
      4 * (f 0).1.eval 4 + 10 * (15 * (f 1).1.eval 4 - 7 * (f 1).1.eval 9) ∧
    (lrcExampleMergeMap f).1.eval 9 =
      4 * (f 0).1.eval 9 + 10 * (11 * (f 1).1.eval 4 - 3 * (f 1).1.eval 9) := by
  obtain ⟨-, hc₄, hc₉⟩ := eval_lrcPolyTransform_lrcExample (f 1)
  have hbv : ∀ s : Fin 2,
      lrcBlockVal (X ^ 3 : (ZMod 19)[X]) (![lrcExampleA, lrcExampleB] s) =
        fun t : Fin 2 ↦
          (![![![1, 7, 11], ![8, 18, 12]], ![![2, 14, 3], ![16, 17, 5]]] s t 0) ^ 3 :=
    fun s ↦ by ext t; rw [lrcBlockVal_apply, lrcExampleA_def, lrcExampleB_def]; simp
  have hg₀_4 : ((annihilatorPoly
      (lrcBlockUnion (X ^ 3 : (ZMod 19)[X]) ![lrcExampleA, lrcExampleB] \
        Finset.univ.image
          (lrcBlockVal (X ^ 3 : (ZMod 19)[X]) (![lrcExampleA, lrcExampleB] 0)))).comp
        (X ^ 3)).eval 4 = 4 := by
    simp only [Polynomial.eval_comp, eval_annihilatorPoly, lrcBlockUnion_def, mdsLocusUnion_def,
      hbv, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hg₁_4 : ((annihilatorPoly
      (lrcBlockUnion (X ^ 3 : (ZMod 19)[X]) ![lrcExampleA, lrcExampleB] \
        Finset.univ.image
          (lrcBlockVal (X ^ 3 : (ZMod 19)[X]) (![lrcExampleA, lrcExampleB] 1)))).comp
        (X ^ 3)).eval 4 = 10 := by
    simp only [Polynomial.eval_comp, eval_annihilatorPoly, lrcBlockUnion_def, mdsLocusUnion_def,
      hbv, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hg₀_9 : ((annihilatorPoly
      (lrcBlockUnion (X ^ 3 : (ZMod 19)[X]) ![lrcExampleA, lrcExampleB] \
        Finset.univ.image
          (lrcBlockVal (X ^ 3 : (ZMod 19)[X]) (![lrcExampleA, lrcExampleB] 0)))).comp
        (X ^ 3)).eval 9 = 4 := by
    simp only [Polynomial.eval_comp, eval_annihilatorPoly, lrcBlockUnion_def, mdsLocusUnion_def,
      hbv, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  have hg₁_9 : ((annihilatorPoly
      (lrcBlockUnion (X ^ 3 : (ZMod 19)[X]) ![lrcExampleA, lrcExampleB] \
        Finset.univ.image
          (lrcBlockVal (X ^ 3 : (ZMod 19)[X]) (![lrcExampleA, lrcExampleB] 1)))).comp
        (X ^ 3)).eval 9 = 10 := by
    simp only [Polynomial.eval_comp, eval_annihilatorPoly, lrcBlockUnion_def, mdsLocusUnion_def,
      hbv, Polynomial.eval_pow, Polynomial.eval_X]
    decide
  constructor
  · rw [lrcExampleMergeMap, lrcPolyMergeMap_def, Polynomial.eval_finsetSum, Fin.sum_univ_two,
      Polynomial.eval_mul, Polynomial.eval_mul]
    simp only [↓reduceIte, lrcPolyTransform_one, show (1 : Fin 2) ≠ 0 by decide]
    rw [hg₀_4, hg₁_4, hc₄]
  · rw [lrcExampleMergeMap, lrcPolyMergeMap_def, Polynomial.eval_finsetSum, Fin.sum_univ_two,
      Polynomial.eval_mul, Polynomial.eval_mul]
    simp only [↓reduceIte, lrcPolyTransform_one, show (1 : Fin 2) ≠ 0 by decide]
    rw [hg₀_9, hg₁_9, hc₉]

/-- Concrete `[9, 4, 2; 15, 8, 2]` linear locally repairable convertible code over `ZMod 19` built
from `lrcExampleA`, `lrcExampleB`, `lrcExampleC`, and `lrcExampleMatrix`. -/
noncomputable def lrcExampleConvertibleCode :
    LinearMergeConvertibleCode (ZMod 19) (Fin 9) (Fin 15) 4 2 :=
  (lrcConstructionIII lrcExample_hg lrcExample_ha lrcExample_hc lrcExample_hA lrcExample_hC
    lrcExample_hAC lrcExample_hga lrcExample_hgc (fun _ ↦ lrcExampleMatrix) lrcExample_hM).reindex
      (Fintype.equivOfCardEq (by decide))
      (Fintype.equivOfCardEq (by decide))

/-- `lrcExampleConvertibleCode` is a `[9, 4, 2; 15, 8, 2]` optimal LRCC over `ZMod 19` with write
access cost `3`, read access cost `4`, and optimal access cost. -/
theorem lrcExampleConvertibleCode_isOptimalLRCC_and_costs :
    lrcExampleConvertibleCode.IsOptimalLRCC 2 2 ∧
      lrcExampleConvertibleCode.writeAccessCost = 3 ∧
      lrcExampleConvertibleCode.readAccessCost = 4 ∧
      lrcExampleConvertibleCode.toMergeConvertibleCode.HasOptimalLRCCAccessCost 2 2 := by
  have ⟨hOpt, _, _⟩ :=
    lrcConstructionIII_isOptimalLRCC_and_costs (by omega : 2 ≤ 2) (by omega : 1 ≤ 2)
      (by omega : 1 ≤ 2) lrcExample_hg lrcExample_ha lrcExample_hc lrcExample_hA lrcExample_hC
      lrcExample_hAC lrcExample_hga lrcExample_hgc (fun _ ↦ lrcExampleMatrix) lrcExample_hM
  have hOpt' : lrcExampleConvertibleCode.IsOptimalLRCC 2 2 := by
    simpa [lrcExampleConvertibleCode] using hOpt
  have hw' : lrcExampleConvertibleCode.writeAccessCost = 1 * (2 + 1) := by
    simp [lrcExampleConvertibleCode]
  have hr' : lrcExampleConvertibleCode.readAccessCost = 2 * 1 * 2 := by
    simp [lrcExampleConvertibleCode]
  exact ⟨hOpt', hw', hr',
    hOpt'.hasOptimalLRCCAccessCost_of_costs_eq (k := 2) (lF := 1) (by decide) (by omega) hw' hr'⟩

end Example3_1Code

end Papers.arxiv_2308_06802
