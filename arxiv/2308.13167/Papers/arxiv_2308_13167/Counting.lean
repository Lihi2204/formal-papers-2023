module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Almost No Finite Subset of
   Integers Contains a $q^{th}$ Power Modulo Almost Every Prime", arXiv:2308.13167,
   https://arxiv.org/abs/2308.13167, DOI: https://doi.org/10.7169/facm/2122. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2308_13167.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Counting Bounds and Density Squeeze Lemmas

Combinatorial upper bounds on the number of elements and $k$-element subsets of
`[-N, N] ∩ ℤ` (`symmInterval N`) and `[N]^×` (`mulBox N`) containing perfect $q$-th powers or
satisfying multiplicative $q$-th power relations among subsets, together with the additive and
multiplicative subset-density zero squeeze lemmas, from Bhawesh Mishra, *"Almost No Finite Subset
of Integers Contains a $q^{th}$ Power Modulo Almost Every Prime"* (`arXiv:2308.13167v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_13167.card_filter_symmInterval_isPerfectPow_le`,
  `Papers.arxiv_2308_13167.card_filter_symmInterval_isPerfectPow_two_le`,
  `Papers.arxiv_2308_13167.card_filter_mulBox_isPerfectPow_le`,
  `Papers.arxiv_2308_13167.card_filter_mulBox_isPerfectPow_two_le`
- `Papers.arxiv_2308_13167.hasAdditiveDensity_isPerfectPow_zero`,
  `Papers.arxiv_2308_13167.hasMultiplicativeDensity_isPerfectPow_zero`
- `Papers.arxiv_2308_13167.exists_pos_card_powersetCard_symmInterval_isPerfectPow_le`,
  `Papers.arxiv_2308_13167.exists_pos_card_powersetCard_mulBox_isPerfectPow_le`
- `Papers.arxiv_2308_13167.hasAdditiveSubsetDensity_zero_of_bound`,
  `Papers.arxiv_2308_13167.hasMultiplicativeSubsetDensity_zero_of_bound`,
  `Papers.arxiv_2308_13167.hasAdditiveSubsetDensity_exists_isPerfectPow_zero`,
  `Papers.arxiv_2308_13167.hasMultiplicativeSubsetDensity_exists_isPerfectPow_zero`
- `Papers.arxiv_2308_13167.radQ_two_erase_eq_of_isSquare_prod`,
  `Papers.arxiv_2308_13167.card_symmInterval_noSquare_oddProdSquare_le_sum`,
  `Papers.arxiv_2308_13167.card_mulBox_noSquare_oddProdSquare_le_sum`,
  `Papers.arxiv_2308_13167.exists_pos_card_symmInterval_noSquare_oddProdSquare_le`,
  `Papers.arxiv_2308_13167.exists_pos_card_mulBox_noSquare_oddProdSquare_le`
- `Papers.arxiv_2308_13167.radQ_erase_eq_of_prod_eq_pow_mul_prod`,
  `Papers.arxiv_2308_13167.exists_pos_card_symmInterval_noPerfectPow_ratioPow_le`,
  `Papers.arxiv_2308_13167.exists_pos_card_mulBox_noPerfectPow_ratioPow_le`

## Source correspondence (`arXiv:2308.13167v1`, `Mishra_Density.tex`)

- Section 1.2 (lines 126–134): `card_filter_symmInterval_isPerfectPow_le`,
  `card_filter_mulBox_isPerfectPow_le`, `hasAdditiveDensity_isPerfectPow_zero`,
  `hasMultiplicativeDensity_isPerfectPow_zero`,
  `hasAdditiveSubsetDensity_exists_isPerfectPow_zero`, and
  `hasMultiplicativeSubsetDensity_exists_isPerfectPow_zero`.
- Section 2.1, Lemmas 2.4 and 2.5 (lines 195–224):
  `card_powersetCard_symmInterval_isPerfectPow_le_sum`,
  `exists_pos_card_powersetCard_symmInterval_isPerfectPow_le`,
  `exists_powersetCard_symmInterval_isPerfectPow_zero_one_lt`, and
  `exists_pos_card_powersetCard_mulBox_isPerfectPow_le`.
- Section 3 (lines 228–282): `radQ_two_erase_eq_of_isSquare_prod`,
  `card_symmInterval_noSquare_oddProdSquare_le_sum`,
  `card_mulBox_noSquare_oddProdSquare_le_sum`,
  `exists_pos_card_symmInterval_noSquare_oddProdSquare_le`, and
  `exists_pos_card_mulBox_noSquare_oddProdSquare_le`.
- Section 4 (lines 289–332): `radQ_erase_eq_of_prod_eq_pow_mul_prod`,
  `exists_pos_card_symmInterval_noPerfectPow_ratioPow_le`, and
  `exists_pos_card_mulBox_noPerfectPow_ratioPow_le`.

## Formalization Notes

None within the scope of this module. Routine totalization guards (`1 ≤ N` in real-power bounds at
$N = 0$, and symmetry reduction to nonempty $A_2$ when $A_2 = \emptyset$ in the Section 4 ratio
condition) are handled explicitly without altering any mathematical claim.
-/

public section

open Filter

namespace Papers.arxiv_2308_13167

attribute [local instance] Classical.propDecidable

/-! ### 1. Counting perfect `q`-th powers in `[N]` and `[N]^×` -/

private theorem nat_pow_le_imp_le_floor_rpow {m q N : ℕ} (hq : 1 ≤ q) (h : m ^ q ≤ N) :
    m ≤ ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ := by
  refine Nat.le_floor ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using Real.rpow_nonneg (Nat.cast_nonneg N) (1 / (q : ℝ))
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hpow : ((m : ℝ) ^ (q : ℝ)) ≤ (N : ℝ) := by
      have h1 : ((m ^ q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
      simpa [Real.rpow_natCast] using h1
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / (q : ℝ))
    rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hle

/-- In `symmInterval N`, there are at most `2 * ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ + 1` perfect `q`-th
powers whenever `1 ≤ q`. -/
theorem card_filter_symmInterval_isPerfectPow_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ((symmInterval N).filter (fun x ↦ IsPerfectPow q x)).card ≤
      2 * ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ + 1 := by
  let M : ℕ := ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊
  have hsub : (symmInterval N).filter (fun x ↦ IsPerfectPow q x) ⊆
      (symmInterval M).image (fun z : ℤ ↦ z ^ q) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxN, hxPow⟩
    rcases isPerfectPow_iff.mp hxPow with ⟨z, rfl⟩
    have hz_pow : z.natAbs ^ q ≤ N := by
      rw [← Int.natAbs_pow]; exact mem_symmInterval_iff_natAbs_le.mp hxN
    exact Finset.mem_image.mpr
      ⟨z, mem_symmInterval_iff_natAbs_le.mpr (nat_pow_le_imp_le_floor_rpow hq hz_pow), rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [card_symmInterval]))

/-- In `symmInterval N`, there are at most `Nat.sqrt N + 1` perfect squares. -/
theorem card_filter_symmInterval_isPerfectPow_two_le (N : ℕ) :
    ((symmInterval N).filter (fun x ↦ IsPerfectPow 2 x)).card ≤ Nat.sqrt N + 1 := by
  have hsub : (symmInterval N).filter (fun x ↦ IsPerfectPow 2 x) ⊆
      (Finset.range (Nat.sqrt N + 1)).image (fun m : ℕ ↦ (m : ℤ) ^ 2) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxN, hxPow⟩
    rcases isPerfectPow_iff.mp hxPow with ⟨z, rfl⟩
    have hz : z.natAbs ≤ Nat.sqrt N := Nat.le_sqrt'.mpr <| by
      rw [← Int.natAbs_pow]; exact mem_symmInterval_iff_natAbs_le.mp hxN
    refine Finset.mem_image.mpr ⟨z.natAbs, Finset.mem_range.mpr (Nat.lt_succ_of_le hz), ?_⟩
    rw [Int.natAbs_sq]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- For `1 ≤ q` and `1 ≤ N`, the count of perfect `q`-th powers in `symmInterval N` is at most
`3 * (N : ℝ) ^ (1 / (q : ℝ))`. -/
theorem card_filter_symmInterval_isPerfectPow_real_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) :
    (((symmInterval N).filter (fun x ↦ IsPerfectPow q x)).card : ℝ) ≤
      3 * (N : ℝ) ^ (1 / (q : ℝ)) := by
  have hcast : (((symmInterval N).filter (fun x ↦ IsPerfectPow q x)).card : ℝ) ≤
      2 * (⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ : ℝ) + 1 := by
    exact_mod_cast card_filter_symmInterval_isPerfectPow_le hq N
  have hfloor : (⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / (q : ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (q : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  linarith

private theorem isPerfectPow_mulBoxElem_iff {q N : ℕ} (hq : q.Prime) (s : Bool)
    (e : Fin N → Fin (N + 1)) :
    IsPerfectPow q (mulBoxElem N s e) ↔
      (Even q → s = true) ∧ ∀ i : Fin N, q ∣ (e i : ℕ) := by
  rw [isPerfectPow_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hs : Even q → s = true := fun hq_even ↦ by
      rw [← mulBoxElem_pos_iff N s e, ← hz]
      rcases hq_even with ⟨m, rfl⟩
      have hne0 : z ≠ 0 := fun h0 ↦
        mulBoxElem_ne_zero N s e (by rw [← hz, h0, zero_pow hq.ne_zero])
      rw [show z ^ (m + m) = (z ^ m) ^ 2 by rw [← two_mul, mul_comm, pow_mul]]
      exact sq_pos_of_ne_zero (pow_ne_zero m hne0)
    refine ⟨hs, fun i ↦ ?_⟩
    have hfac : (z.natAbs ^ q).factorization (Nat.nth Nat.Prime i) =
        (mulBoxElem N s e).natAbs.factorization (Nat.nth Nat.Prime i) := by
      rw [← Int.natAbs_pow, hz]
    rw [factorization_natAbs_mulBoxElem_nth, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul] at hfac
    exact ⟨z.natAbs.factorization (Nat.nth Nat.Prime i), hfac.symm⟩
  · rintro ⟨hs, hdvd⟩
    let m : ℕ := ∏ i : Fin N, (Nat.nth Nat.Prime i) ^ ((e i : ℕ) / q)
    have hmq : m ^ q = (mulBoxElem N s e).natAbs := by
      dsimp only [m]
      rw [← Finset.prod_pow, natAbs_mulBoxElem]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, Nat.div_mul_cancel (hdvd i)]
    rcases Nat.even_or_odd q with hq_even | hq_odd
    · refine ⟨(m : ℤ), ?_⟩
      have hpos : 0 < mulBoxElem N s e := (mulBoxElem_pos_iff N s e).mpr (hs hq_even)
      rw [show ((m : ℤ) ^ q) = ((m ^ q : ℕ) : ℤ) by push_cast; rfl, hmq,
        Int.natAbs_of_nonneg hpos.le]
    · by_cases hs_true : s = true
      · refine ⟨(m : ℤ), ?_⟩
        have hpos : 0 < mulBoxElem N s e := (mulBoxElem_pos_iff N s e).mpr hs_true
        rw [show ((m : ℤ) ^ q) = ((m ^ q : ℕ) : ℤ) by push_cast; rfl, hmq,
          Int.natAbs_of_nonneg hpos.le]
      · refine ⟨-(m : ℤ), ?_⟩
        have hneg : mulBoxElem N s e < 0 := lt_of_le_of_ne
          (not_lt.mp ((mulBoxElem_pos_iff N s e).not.mpr hs_true)) (mulBoxElem_ne_zero N s e)
        rw [hq_odd.neg_pow, show ((m : ℤ) ^ q) = ((m ^ q : ℕ) : ℤ) by push_cast; rfl, hmq,
          Int.ofNat_natAbs_of_nonpos hneg.le, neg_neg]

private theorem card_fin_mod_eq_le {N q : ℕ} (r : ℕ) :
    (Finset.univ.filter (fun x : Fin (N + 1) ↦ (x : ℕ) % q = r)).card ≤ N / q + 1 := by
  let f : Fin (N + 1) → Fin (N / q + 1) :=
    fun x ↦ ⟨(x : ℕ) / q, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ x.isLt))⟩
  have hinj : Set.InjOn f ↑(Finset.univ.filter (fun x : Fin (N + 1) ↦ (x : ℕ) % q = r)) := by
    intro x hx y hy hxy
    have hrx : (x : ℕ) % q = r := (Finset.mem_filter.mp hx).2
    have hry : (y : ℕ) % q = r := (Finset.mem_filter.mp hy).2
    have hdiv : (x : ℕ) / q = (y : ℕ) / q := congrArg Fin.val hxy
    exact Fin.ext (by rw [← Nat.div_add_mod (x : ℕ) q, ← Nat.div_add_mod (y : ℕ) q, hdiv, hrx, hry])
  simpa using Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj

private theorem card_pi_modEq_le {N q : ℕ} (r : Fin N → ℕ) :
    (Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % q = r i)).card ≤
      (N / q + 1) ^ N := by
  let F : Fin N → Finset (Fin (N + 1)) :=
    fun i ↦ Finset.univ.filter (fun x : Fin (N + 1) ↦ (x : ℕ) % q = r i)
  have hsub :
      Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % q = r i) ⊆
        Fintype.piFinset F := fun e he ↦
    Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 i⟩
  calc (Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % q = r i)).card
      ≤ (Fintype.piFinset F).card := Finset.card_le_card hsub
    _ = ∏ i : Fin N, (F i).card := Fintype.card_piFinset F
    _ ≤ ∏ _i : Fin N, (N / q + 1) := Finset.prod_le_prod fun i _ ↦ card_fin_mod_eq_le (r i)
    _ = (N / q + 1) ^ N := by simp

/-- In `mulBox N`, there are at most `2 * (N / q + 1) ^ N` perfect `q`-th powers for any prime `q`.
-/
theorem card_filter_mulBox_isPerfectPow_le {q : ℕ} (hq : q.Prime) (N : ℕ) :
    ((mulBox N).filter (fun x ↦ IsPerfectPow q x)).card ≤ 2 * (N / q + 1) ^ N := by
  let E : Finset (Fin N → Fin (N + 1)) :=
    Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % q = 0)
  have hsub : (mulBox N).filter (fun x ↦ IsPerfectPow q x) ⊆
      ((Finset.univ : Finset Bool) ×ˢ E).image (fun p ↦ mulBoxElem N p.1 p.2) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxBox, hxPow⟩
    rcases mem_mulBox_iff_exists.mp hxBox with ⟨s, e, rfl⟩
    have hdvd := ((isPerfectPow_mulBoxElem_iff hq s e).mp hxPow).2
    refine Finset.mem_image.mpr ⟨(s, e), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ Nat.mod_eq_zero_of_dvd (hdvd i)⟩
  calc ((mulBox N).filter (fun x ↦ IsPerfectPow q x)).card
      ≤ (((Finset.univ : Finset Bool) ×ˢ E).image (fun p ↦ mulBoxElem N p.1 p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ E).card := Finset.card_image_le
    _ = 2 * E.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    _ ≤ 2 * (N / q + 1) ^ N := Nat.mul_le_mul_left 2 (card_pi_modEq_le fun _ ↦ 0)

/-- In `mulBox N`, there are at most `(N / 2 + 1) ^ N` perfect squares. -/
theorem card_filter_mulBox_isPerfectPow_two_le (N : ℕ) :
    ((mulBox N).filter (fun x ↦ IsPerfectPow 2 x)).card ≤ (N / 2 + 1) ^ N := by
  let E : Finset (Fin N → Fin (N + 1)) :=
    Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦ ∀ i : Fin N, (e i : ℕ) % 2 = 0)
  have hsub : (mulBox N).filter (fun x ↦ IsPerfectPow 2 x) ⊆
      E.image (fun e ↦ mulBoxElem N true e) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxBox, hxPow⟩
    rcases mem_mulBox_iff_exists.mp hxBox with ⟨s, e, rfl⟩
    have hinfo := (isPerfectPow_mulBoxElem_iff Nat.prime_two s e).mp hxPow
    have hs : s = true := hinfo.1 even_two
    subst hs
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i ↦ Nat.mod_eq_zero_of_dvd (hinfo.2 i)⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (card_pi_modEq_le fun _ ↦ 0))

/-! ### 2. Single-integer densities for perfect `q`-th powers -/

private theorem ncard_setOf_isPerfectPow_inter_symmInterval_eq (q N : ℕ) :
    ({a : ℤ | IsPerfectPow q a} ∩ (symmInterval N : Set ℤ)).ncard =
      ((symmInterval N).filter (fun x ↦ IsPerfectPow q x)).card := by
  have hEq : {a : ℤ | IsPerfectPow q a} ∩ (symmInterval N : Set ℤ) =
      (((symmInterval N).filter (fun x ↦ IsPerfectPow q x) : Finset ℤ) : Set ℤ) := by
    ext x; simp [and_comm]
  rw [hEq, Set.ncard_coe_finset]

private theorem ncard_setOf_isPerfectPow_inter_mulBox_eq (q N : ℕ) :
    ({a : ℤ | IsPerfectPow q a} ∩ (mulBox N : Set ℤ)).ncard =
      ((mulBox N).filter (fun x ↦ IsPerfectPow q x)).card := by
  have hEq : {a : ℤ | IsPerfectPow q a} ∩ (mulBox N : Set ℤ) =
      (((mulBox N).filter (fun x ↦ IsPerfectPow q x) : Finset ℤ) : Set ℤ) := by
    ext x; simp [and_comm]
  rw [hEq, Set.ncard_coe_finset]

/-- For every prime `q`, the set of perfect `q`-th powers in `ℤ` has additive density `0`. -/
theorem hasAdditiveDensity_isPerfectPow_zero {q : ℕ} (hq : q.Prime) :
    HasAdditiveDensity {a : ℤ | IsPerfectPow q a} 0 := by
  rw [hasAdditiveDensity_iff]
  have hexp : 0 < 1 - 1 / (q : ℝ) := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [sub_pos, div_lt_one (by positivity)]; exact hq1
  have hbound : Tendsto (fun N : ℕ ↦ (3 / 2 : ℝ) * (N : ℝ) ^ (-(1 - 1 / (q : ℝ))))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - 1 / (q : ℝ)))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun N ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  rw [ncard_setOf_isPerfectPow_inter_symmInterval_eq]
  have hnum := card_filter_symmInterval_isPerfectPow_real_le hq.one_lt.le hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc ((((symmInterval N).filter (fun x ↦ IsPerfectPow q x)).card : ℝ)) / (2 * (N : ℝ) + 1)
      ≤ (3 * (N : ℝ) ^ (1 / (q : ℝ))) / (2 * (N : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
    _ = (3 / 2 : ℝ) * ((N : ℝ) ^ (1 / (q : ℝ)) / (N : ℝ)) := by ring
    _ = (3 / 2 : ℝ) * (N : ℝ) ^ (-(1 - 1 / (q : ℝ))) := by
        rw [← Real.rpow_sub_one hNpos.ne']; congr 2; ring

/-- For every prime `q`, the set of perfect `q`-th powers in `ℤ` has multiplicative density `0`. -/
theorem hasMultiplicativeDensity_isPerfectPow_zero {q : ℕ} (hq : q.Prime) :
    HasMultiplicativeDensity {a : ℤ | IsPerfectPow q a} 0 := by
  rw [hasMultiplicativeDensity_iff]
  have hbound : Tendsto (fun N : ℕ ↦ ((3 / 4 : ℝ) ^ N)) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun N ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  rw [ncard_setOf_isPerfectPow_inter_mulBox_eq]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbase : ((N / q + 1 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * ((N : ℝ) + 1) := by
    have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self N q
    have hdiv2 : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) / 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) two_pos hq2
    push_cast; linarith
  have hnum : (((mulBox N).filter (fun x ↦ IsPerfectPow q x)).card : ℝ) ≤
      2 * ((3 / 4 : ℝ) * ((N : ℝ) + 1)) ^ N := by
    have h1 : (((mulBox N).filter (fun x ↦ IsPerfectPow q x)).card : ℝ) ≤
        2 * ((N / q + 1 : ℕ) : ℝ) ^ N := by
      exact_mod_cast card_filter_mulBox_isPerfectPow_le hq N
    exact h1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase N) zero_le_two)
  calc ((((mulBox N).filter (fun x ↦ IsPerfectPow q x)).card : ℝ)) / (2 * ((N : ℝ) + 1) ^ N)
      ≤ (2 * ((3 / 4 : ℝ) * ((N : ℝ) + 1)) ^ N) / (2 * ((N : ℝ) + 1) ^ N) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (3 / 4 : ℝ) ^ N := by rw [mul_pow]; field_simp

/-! ### 3. Exponential absorption helpers and `k`-subset perfect-power bounds -/

private theorem div_add_one_pow_le_exp_mul {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (N : ℕ) :
    (x / q + 1) ^ N ≤ Real.exp (N * q / x) * (x / q) ^ N := by
  have h1 : x / q + 1 ≤ (x / q) * Real.exp (q / x) := by
    have hle := Real.add_one_le_exp (q / x)
    calc x / q + 1 = (x / q) * (q / x + 1) := by field_simp; ring
      _ ≤ (x / q) * Real.exp (q / x) := mul_le_mul_of_nonneg_left hle (by positivity)
  calc (x / q + 1) ^ N ≤ ((x / q) * Real.exp (q / x)) ^ N := pow_le_pow_left₀ (by positivity) h1 N
    _ = Real.exp (N * q / x) * (x / q) ^ N := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm]; congr 2; ring

private theorem add_one_pow_le_exp_mul {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (x + 1) ^ N ≤ Real.exp (N / x) * x ^ N := by
  simpa using div_add_one_pow_le_exp_mul hx one_pos N

private theorem nat_div_add_one_pow_le_exp_mul {q N : ℕ} (hq : 0 < q) (hN : 1 ≤ N) :
    (((N / q + 1 : ℕ) : ℝ) ^ N) ≤ Real.exp q * ((N : ℝ) ^ N / (q : ℝ) ^ N) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbase : ((N / q + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) + 1 := by
    have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqR]; exact_mod_cast Nat.div_mul_le_self N q
    push_cast; linarith
  have h1 : ((N / q + 1 : ℕ) : ℝ) ^ N ≤ ((N : ℝ) / (q : ℝ) + 1) ^ N :=
    pow_le_pow_left₀ (by positivity) hbase N
  have h2 := div_add_one_pow_le_exp_mul hNR hqR N
  rw [show N * (q : ℝ) / (N : ℝ) = q by field_simp, div_pow] at h2
  exact h1.trans h2

private theorem nat_add_one_pow_le_exp_mul {N : ℕ} (hN : 1 ≤ N) :
    ((N + 1 : ℝ) ^ N) ≤ Real.exp 1 * (N : ℝ) ^ N := by
  have h := add_one_pow_le_exp_mul (by exact_mod_cast hN : (0 : ℝ) < N) N
  rwa [div_self (by positivity : (N : ℝ) ≠ 0)] at h

private theorem choose_symmInterval_le_pow {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ((2 * N + 1).choose k : ℝ) ≤ (3 * (N : ℝ)) ^ k := by
  have h1 : ((2 * N + 1).choose k : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ k := by
    exact_mod_cast Nat.choose_le_pow _ _
  have h2 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact h1.trans (by push_cast; exact pow_le_pow_left₀ (by positivity) h2 k)

private theorem choose_mulBox_le_exp_pow {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ((2 * (N + 1) ^ N).choose k : ℝ) ≤ (2 : ℝ) ^ k * Real.exp k * (N : ℝ) ^ (N * k) := by
  have h1 : ((2 * (N + 1) ^ N).choose k : ℝ) ≤ (2 * ((N : ℝ) + 1) ^ N) ^ k := by
    exact_mod_cast Nat.choose_le_pow (2 * (N + 1) ^ N) k
  have h2 := pow_le_pow_left₀ (by positivity) (nat_add_one_pow_le_exp_mul hN) k
  calc ((2 * (N + 1) ^ N).choose k : ℝ)
      ≤ (2 * ((N : ℝ) + 1) ^ N) ^ k := h1
    _ = (2 : ℝ) ^ k * (((N : ℝ) + 1) ^ N) ^ k := by rw [mul_pow]
    _ ≤ (2 : ℝ) ^ k * (Real.exp 1 * (N : ℝ) ^ N) ^ k :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 : ℝ) ^ k * Real.exp k * (N : ℝ) ^ (N * k) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one, ← pow_mul]; ring

/-- Explicit binomial sum upper bound for `k`-element subsets of `symmInterval N` containing at
least one perfect `q`-th power. -/
theorem card_powersetCard_symmInterval_isPerfectPow_le_sum {q : ℕ} (hq : 1 ≤ q) (k N : ℕ) :
    (((symmInterval N).powersetCard k).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card ≤
      ∑ i ∈ Finset.Icc 1 k,
        (2 * ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ + 1).choose i * (2 * N + 1).choose (k - i) := by
  let P : Finset ℤ := (symmInterval N).filter (fun x ↦ IsPerfectPow q x)
  let Q : Finset ℤ := (symmInterval N).filter (fun x ↦ ¬ IsPerfectPow q x)
  have hpart : ((symmInterval N).powersetCard k).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b) ⊆
      (Finset.Icc 1 k).biUnion fun i ↦
        (P.powersetCard i ×ˢ Q.powersetCard (k - i)).image fun p ↦ p.1 ∪ p.2 := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBsub, b₀, hb₀B, hb₀Pow⟩
    rcases Finset.mem_powersetCard.mp hBsub with ⟨hBN, hBcard⟩
    let B₁ : Finset ℤ := B.filter (fun x ↦ IsPerfectPow q x)
    let B₂ : Finset ℤ := B.filter (fun x ↦ ¬ IsPerfectPow q x)
    have hB1_P : B₁ ⊆ P := fun x hx ↦
      Finset.mem_filter.mpr ⟨hBN (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hB2_Q : B₂ ⊆ Q := fun x hx ↦
      Finset.mem_filter.mpr ⟨hBN (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hunion : B₁ ∪ B₂ = B := by
      ext x; simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hcard_sum : B₁.card + B₂.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hBcard]
    have hB2_card : B₂.card = k - B₁.card := by omega
    have hB1_pos : 1 ≤ B₁.card := Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀B, hb₀Pow⟩⟩
    refine Finset.mem_biUnion.mpr ⟨B₁.card, Finset.mem_Icc.mpr ⟨hB1_pos, by omega⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(B₁, B₂), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hB1_P, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨hB2_Q, hB2_card⟩⟩, hunion⟩
  calc (((symmInterval N).powersetCard k).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card
      ≤ ((Finset.Icc 1 k).biUnion fun i ↦
          (P.powersetCard i ×ˢ Q.powersetCard (k - i)).image fun p ↦ p.1 ∪ p.2).card :=
        Finset.card_le_card hpart
    _ ≤ ∑ i ∈ Finset.Icc 1 k, (P.powersetCard i ×ˢ Q.powersetCard (k - i)).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    _ = ∑ i ∈ Finset.Icc 1 k, P.card.choose i * Q.card.choose (k - i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
    _ ≤ ∑ i ∈ Finset.Icc 1 k,
          (2 * ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊ + 1).choose i * (2 * N + 1).choose (k - i) := by
        refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul
          (Nat.choose_le_choose i (card_filter_symmInterval_isPerfectPow_le hq N))
          (Nat.choose_le_choose (k - i) <|
            (Finset.card_filter_le _ _).trans (by rw [card_symmInterval]))

/-- For any prime `q` and `k : ℕ`, there is a constant `a' > 0` such that for all `N ≥ 1`, the
number of `k`-element subsets of `symmInterval N` containing at least one perfect `q`-th power is
at most `a' * N ^ (k - (1 - 1 / q))`. -/
theorem exists_pos_card_powersetCard_symmInterval_isPerfectPow_le {q : ℕ} (hq : q.Prime) (k : ℕ) :
    ∃ a' : ℝ, 0 < a' ∧ ∀ N : ℕ, 1 ≤ N →
      ((((symmInterval N).powersetCard k).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card : ℝ) ≤
        a' * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ))) := by
  cases k with
  | zero =>
    refine ⟨1, one_pos, fun N _hN ↦ ?_⟩
    have h0 : ((symmInterval N).powersetCard 0).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b) = ∅ := by
      rw [Finset.powersetCard_zero]; simp
    rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
  | succ k =>
    refine ⟨(3 : ℝ) ^ (k + 1), by positivity, fun N hN ↦ ?_⟩
    let P : Finset ℤ := (symmInterval N).filter (fun x ↦ IsPerfectPow q x)
    have hsub : ((symmInterval N).powersetCard (k + 1)).filter
        (fun B ↦ ∃ b ∈ B, IsPerfectPow q b) ⊆
        (P ×ˢ (symmInterval N).powersetCard k).image (fun p ↦ insert p.1 p.2) := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBsub, b, hbB, hbPow⟩
      rcases Finset.mem_powersetCard.mp hBsub with ⟨hBN, hBcard⟩
      exact Finset.mem_image.mpr ⟨(b, B.erase b), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hBN hbB, hbPow⟩, Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset b B).trans hBN,
            by rw [Finset.card_erase_of_mem hbB, hBcard]; simp⟩⟩,
        Finset.insert_erase hbB⟩
    have hcard_le : (((symmInterval N).powersetCard (k + 1)).filter
        (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card ≤ P.card * (2 * N + 1).choose k :=
      (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <| by
        rw [Finset.card_product, Finset.card_powersetCard, card_symmInterval]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc ((((symmInterval N).powersetCard (k + 1)).filter
          (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card : ℝ)
        ≤ (P.card : ℝ) * ((2 * N + 1).choose k : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (3 * (N : ℝ) ^ (1 / (q : ℝ))) * (3 * (N : ℝ)) ^ k :=
          mul_le_mul (card_filter_symmInterval_isPerfectPow_real_le hq.one_lt.le hN)
            (choose_symmInterval_le_pow hN k) (Nat.cast_nonneg _) (by positivity)
      _ = (3 : ℝ) ^ (k + 1) * ((N : ℝ) ^ (1 / (q : ℝ)) * (N : ℝ) ^ (k : ℝ)) := by
          rw [mul_pow, Real.rpow_natCast]; ring
      _ = (3 : ℝ) ^ (k + 1) * (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - (1 - 1 / (q : ℝ))) := by
          rw [← Real.rpow_add hNpos]; congr 2; push_cast; ring

/-- At `k = 1` and `N = 0`, `symmInterval 0 = {0}` contains the perfect `q`-th power `0`, so the
unguarded real-power bound `card ≤ a' * 0 ^ (1 - (1 - 1 / q))` fails for every `a' : ℝ`. -/
theorem exists_powersetCard_symmInterval_isPerfectPow_zero_one_lt {q : ℕ} (hq : q.Prime)
    (a' : ℝ) :
    a' * ((0 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) - (1 - 1 / (q : ℝ))) <
      ((((symmInterval 0).powersetCard 1).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card :
        ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hexp_ne : (((1 : ℕ) : ℝ) - (1 - 1 / (q : ℝ))) ≠ 0 := by
    push_cast; ring_nf; exact inv_ne_zero hq_pos.ne'
  rw [Nat.cast_zero, Real.zero_rpow hexp_ne, mul_zero]
  have hcard : 1 ≤ (((symmInterval 0).powersetCard 1).filter
      (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card := by
    refine Finset.card_pos.mpr ⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.singleton_subset_iff.mpr (mem_symmInterval_iff.mpr ⟨le_rfl, le_rfl⟩),
        Finset.card_singleton 0⟩, 0, Finset.mem_singleton_self 0, isPerfectPow_zero hq.ne_zero⟩⟩
  exact_mod_cast hcard

/-- For any prime `q` and `k : ℕ`, there is a constant `m' > 0` such that for all `N : ℕ`, the
number of `k`-element subsets of `mulBox N` containing at least one perfect `q`-th power is at most
`m' * (N ^ (N * k) / q ^ N)`. -/
theorem exists_pos_card_powersetCard_mulBox_isPerfectPow_le {q : ℕ} (hq : q.Prime) (k : ℕ) :
    ∃ m' : ℝ, 0 < m' ∧ ∀ N : ℕ,
      ((((mulBox N).powersetCard k).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card : ℝ) ≤
        m' * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N) := by
  cases k with
  | zero =>
    refine ⟨1, one_pos, fun N ↦ ?_⟩
    have h0 : ((mulBox N).powersetCard 0).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b) = ∅ := by
      rw [Finset.powersetCard_zero]; simp
    rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
  | succ k =>
    refine ⟨2 ^ (k + 1) * Real.exp ((q : ℝ) + (k : ℝ)), by positivity, fun N ↦ ?_⟩
    rcases eq_or_ne N 0 with rfl | hN0
    · have hc : (((mulBox 0).powersetCard (k + 1)).filter
          (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card ≤ 2 ^ (k + 1) :=
        (Finset.card_filter_le _ _).trans <| by
          rw [Finset.card_powersetCard, card_mulBox]; simpa using Nat.choose_le_pow 2 (k + 1)
      have hcR : ((((mulBox 0).powersetCard (k + 1)).filter
          (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast hc
      have hexp1 : (1 : ℝ) ≤ Real.exp ((q : ℝ) + (k : ℝ)) :=
        Real.one_le_exp (by positivity)
      simpa using hcR.trans (le_mul_of_one_le_right (by positivity) hexp1)
    · have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      let P : Finset ℤ := (mulBox N).filter (fun x ↦ IsPerfectPow q x)
      have hsub : ((mulBox N).powersetCard (k + 1)).filter (fun B ↦ ∃ b ∈ B, IsPerfectPow q b) ⊆
          (P ×ˢ (mulBox N).powersetCard k).image (fun p ↦ insert p.1 p.2) := by
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBsub, b, hbB, hbPow⟩
        rcases Finset.mem_powersetCard.mp hBsub with ⟨hBN, hBcard⟩
        exact Finset.mem_image.mpr ⟨(b, B.erase b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hBN hbB, hbPow⟩, Finset.mem_powersetCard.mpr
            ⟨(Finset.erase_subset b B).trans hBN,
              by rw [Finset.card_erase_of_mem hbB, hBcard]; simp⟩⟩,
          Finset.insert_erase hbB⟩
      have hcard_le : (((mulBox N).powersetCard (k + 1)).filter
          (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card ≤ P.card * (2 * (N + 1) ^ N).choose k :=
        (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <| by
          rw [Finset.card_product, Finset.card_powersetCard, card_mulBox]
      have hP : (P.card : ℝ) ≤ 2 * Real.exp q * ((N : ℝ) ^ N / (q : ℝ) ^ N) := by
        have hP1 : (P.card : ℝ) ≤ 2 * ((N / q + 1 : ℕ) : ℝ) ^ N := by
          exact_mod_cast card_filter_mulBox_isPerfectPow_le hq N
        exact hP1.trans <| (mul_le_mul_of_nonneg_left
          (nat_div_add_one_pow_le_exp_mul hq.pos hN) zero_le_two).trans_eq (by ring)
      calc ((((mulBox N).powersetCard (k + 1)).filter
            (fun B ↦ ∃ b ∈ B, IsPerfectPow q b)).card : ℝ)
          ≤ (P.card : ℝ) * ((2 * (N + 1) ^ N).choose k : ℝ) := by exact_mod_cast hcard_le
        _ ≤ (2 * Real.exp q * ((N : ℝ) ^ N / (q : ℝ) ^ N)) *
              ((2 : ℝ) ^ k * Real.exp k * (N : ℝ) ^ (N * k)) :=
            mul_le_mul hP (choose_mulBox_le_exp_pow hN k) (Nat.cast_nonneg _) (by positivity)
        _ = (2 ^ (k + 1) * Real.exp ((q : ℝ) + (k : ℝ))) *
              ((N : ℝ) ^ (N * (k + 1)) / (q : ℝ) ^ N) := by
            rw [Real.exp_add, mul_add N k 1, mul_one, pow_add]; ring

/-! ### 4. General additive and multiplicative subset-density zero squeeze lemmas -/

/-- **Additive subset-density squeeze lemma.** If for a prime `q` and constant `a : ℝ`, a family
`𝒮` satisfies `|𝒮 ∩ 𝔓_k([N])| ≤ a * N ^ (k - (1 - 1 / q))` for all `N ≥ 1`, then
`HasAdditiveSubsetDensity k 𝒮 0`. -/
theorem hasAdditiveSubsetDensity_zero_of_bound {q : ℕ} (hq : q.Prime) (k : ℕ)
    (𝒮 : Set (Finset ℤ)) (a : ℝ)
    (hbound : ∀ N : ℕ, 1 ≤ N →
      ((𝒮 ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) ≤
        a * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ)))) :
    HasAdditiveSubsetDensity k 𝒮 0 := by
  rw [hasAdditiveSubsetDensity_iff]
  have hexp : 0 < 1 - 1 / (q : ℝ) := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [sub_pos, div_lt_one (by positivity)]
    exact hq1
  have hlim : Tendsto (fun N : ℕ ↦ (a * (k.factorial : ℝ)) * (N : ℝ) ^ (-(1 - 1 / (q : ℝ))))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - 1 / (q : ℝ)))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using (tendsto_const_nhds (x := a * (k.factorial : ℝ))).mul h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((eventually_ge_atTop (max k 1)).mono fun N hN ↦ ?_)
  have hkN : k ≤ N := (le_max_left k 1).trans hN
  have h1N : 1 ≤ N := (le_max_right k 1).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1N
  have hden : (N : ℝ) ^ k ≤ (k.factorial : ℝ) * ((2 * N + 1).choose k : ℝ) := by
    exact_mod_cast pow_le_factorial_mul_choose_two_mul_add_one hkN
  have hchoose_pos : (0 : ℝ) < ((2 * N + 1).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hnum := hbound N h1N
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hle_div : (N : ℝ) ^ k / (k.factorial : ℝ) ≤ ((2 * N + 1).choose k : ℝ) :=
    (div_le_iff₀' hfac_pos).mpr hden
  calc ((𝒮 ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) / ((2 * N + 1).choose k : ℝ)
      ≤ (a * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ)))) / ((2 * N + 1).choose k : ℝ) :=
        div_le_div_of_nonneg_right hnum hchoose_pos.le
    _ ≤ (a * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ)))) / ((N : ℝ) ^ k / (k.factorial : ℝ)) := by
        have ha_nonneg : 0 ≤ a * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ))) :=
          (Nat.cast_nonneg _).trans hnum
        exact div_le_div_of_nonneg_left ha_nonneg (by positivity) hle_div
    _ = (a * (k.factorial : ℝ)) *
          ((N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ))) / (N : ℝ) ^ k) := by
        rw [div_div_eq_mul_div, mul_right_comm, mul_div_assoc]
    _ = (a * (k.factorial : ℝ)) * (N : ℝ) ^ (-(1 - 1 / (q : ℝ))) := by
        rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_sub hNpos]
        congr 2
        ring

/-- **Multiplicative subset-density squeeze lemma.** If for a prime `q` and constant `m : ℝ`, a
family `𝒯` satisfies `|𝒯 ∩ 𝔓_k([N]^×)| ≤ m * (N ^ (N * k) / q ^ N)` for all `N ≥ 1`, then
`HasMultiplicativeSubsetDensity k 𝒯 0`. -/
theorem hasMultiplicativeSubsetDensity_zero_of_bound {q : ℕ} (hq : q.Prime) (k : ℕ)
    (𝒯 : Set (Finset ℤ)) (m : ℝ)
    (hbound : ∀ N : ℕ, 1 ≤ N →
      ((𝒯 ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) ≤
        m * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N)) :
    HasMultiplicativeSubsetDensity k 𝒯 0 := by
  rw [hasMultiplicativeSubsetDensity_iff]
  have hq_inv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hlim :
      Tendsto (fun N : ℕ ↦ (m * (k.factorial : ℝ)) * (1 / (q : ℝ)) ^ N) atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (1 / (q : ℝ)) ^ N) atTop (nhds 0) := by
      simpa only [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_inv
    simpa only [mul_zero] using (tendsto_const_nhds (x := m * (k.factorial : ℝ))).mul h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((eventually_ge_atTop (max k 1)).mono fun N hN ↦ ?_)
  have hkN : k ≤ N := (le_max_left k 1).trans hN
  have h1N : 1 ≤ N := (le_max_right k 1).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h1N
  have hden : (N : ℝ) ^ (N * k) ≤ (k.factorial : ℝ) * ((2 * (N + 1) ^ N).choose k : ℝ) := by
    exact_mod_cast pow_mul_le_factorial_mul_choose_two_mul_pow hkN
  have hpowN : N + 1 ≤ (N + 1) ^ N := Nat.le_self_pow (by omega) (N + 1)
  have hchoose_pos : (0 : ℝ) < ((2 * (N + 1) ^ N).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hnum := hbound N h1N
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hle_div : (N : ℝ) ^ (N * k) / (k.factorial : ℝ) ≤ ((2 * (N + 1) ^ N).choose k : ℝ) :=
    (div_le_iff₀' hfac_pos).mpr hden
  calc ((𝒯 ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) / ((2 * (N + 1) ^ N).choose k : ℝ)
      ≤ (m * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N)) / ((2 * (N + 1) ^ N).choose k : ℝ) :=
        div_le_div_of_nonneg_right hnum hchoose_pos.le
    _ ≤ (m * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N)) /
          ((N : ℝ) ^ (N * k) / (k.factorial : ℝ)) := by
        have hm_nonneg : 0 ≤ m * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N) :=
          (Nat.cast_nonneg _).trans hnum
        exact div_le_div_of_nonneg_left hm_nonneg (by positivity) hle_div
    _ = (m * (k.factorial : ℝ)) * (1 / (q : ℝ)) ^ N := by
        have hNNk : (N : ℝ) ^ (N * k) ≠ 0 := pow_ne_zero _ hNpos.ne'
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
        have hqN : (q : ℝ) ^ N ≠ 0 := pow_ne_zero _ hqpos.ne'
        rw [one_div, inv_pow]
        field_simp

/-- The family of `k`-element subsets of `ℤ` containing at least one perfect `q`-th power has
additive subset density `0` for every prime `q`. -/
theorem hasAdditiveSubsetDensity_exists_isPerfectPow_zero {q : ℕ} (hq : q.Prime) (k : ℕ) :
    HasAdditiveSubsetDensity k {B : Finset ℤ | B.card = k ∧ ∃ b ∈ B, IsPerfectPow q b} 0 := by
  obtain ⟨a', _, ha'⟩ := exists_pos_card_powersetCard_symmInterval_isPerfectPow_le hq k
  refine hasAdditiveSubsetDensity_zero_of_bound hq k _ a' fun N hN ↦ ?_
  have hEq : {B : Finset ℤ | B.card = k ∧ ∃ b ∈ B, IsPerfectPow q b} ∩
      ↑((symmInterval N).powersetCard k) =
      ((((symmInterval N).powersetCard k).filter
        (fun B ↦ ∃ b ∈ B, IsPerfectPow q b) : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
    ext B
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hex⟩, hsub, hc⟩ ↦ ⟨⟨hsub, hc⟩, hex⟩,
      fun ⟨⟨hsub, hc⟩, hex⟩ ↦ ⟨⟨hc, hex⟩, hsub, hc⟩⟩
  rw [hEq, Set.ncard_coe_finset]
  exact ha' N hN

/-- The family of `k`-element subsets of `ℤ` containing at least one perfect `q`-th power has
multiplicative subset density `0` for every prime `q`. -/
theorem hasMultiplicativeSubsetDensity_exists_isPerfectPow_zero {q : ℕ} (hq : q.Prime) (k : ℕ) :
    HasMultiplicativeSubsetDensity k {B : Finset ℤ | B.card = k ∧ ∃ b ∈ B, IsPerfectPow q b} 0 := by
  obtain ⟨m', _, hm'⟩ := exists_pos_card_powersetCard_mulBox_isPerfectPow_le hq k
  refine hasMultiplicativeSubsetDensity_zero_of_bound hq k _ m' fun N _ ↦ ?_
  have hEq : {B : Finset ℤ | B.card = k ∧ ∃ b ∈ B, IsPerfectPow q b} ∩
      ↑((mulBox N).powersetCard k) =
      ((((mulBox N).powersetCard k).filter
        (fun B ↦ ∃ b ∈ B, IsPerfectPow q b) : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
    ext B
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hex⟩, hsub, hc⟩ ↦ ⟨⟨hsub, hc⟩, hex⟩,
      fun ⟨⟨hsub, hc⟩, hex⟩ ↦ ⟨⟨hc, hex⟩, hsub, hc⟩⟩
  rw [hEq, Set.ncard_coe_finset]
  exact hm' N

/-! ### 5. Quadratic combinatorial bounds (`q = 2`, odd-cardinality square products) -/

private theorem natAbs_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ a ∈ s, f a).natAbs = ∏ a ∈ s, (f a).natAbs :=
  Int.natAbs_prod s f

private theorem prod_ne_zero_of_forall_ne_zero {S : Finset ℤ} (hS : ∀ a ∈ S, a ≠ 0) :
    (∏ a ∈ S, a) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr hS

/-- If `S : Finset ℤ` consists of nonzero integers and `∏ a ∈ S, a` is a square, then for any
`x ∈ S`, `x` and `∏ a ∈ S.erase x, a` have the same strict sign (`0 < x * ∏ a ∈ S.erase x, a`) and
equal `2`-free radical (`radQ 2 x.natAbs = radQ 2 (∏ a ∈ S.erase x, a).natAbs`). -/
theorem radQ_two_erase_eq_of_isSquare_prod {S : Finset ℤ} (hS0 : ∀ a ∈ S, a ≠ 0)
    {x : ℤ} (hx : x ∈ S) (hsq : IsSquare (∏ a ∈ S, a)) :
    0 < x * (∏ a ∈ S.erase x, a) ∧ radQ 2 x.natAbs = radQ 2 (∏ a ∈ S.erase x, a).natAbs := by
  have hx0 : x ≠ 0 := hS0 x hx
  have hS'_ne : (∏ a ∈ S.erase x, a) ≠ 0 :=
    prod_ne_zero_of_forall_ne_zero fun a ha ↦ hS0 a (Finset.mem_of_mem_erase ha)
  have hprod : x * (∏ a ∈ S.erase x, a) = ∏ a ∈ S, a := Finset.mul_prod_erase S id hx
  have hpos : 0 < x * (∏ a ∈ S.erase x, a) := by
    rw [hprod]
    rcases hsq with ⟨z, hz⟩
    rw [hz]
    have hz0 : z ≠ 0 := fun h0 ↦
      mul_ne_zero hx0 hS'_ne (by rw [hprod, hz, h0, mul_zero])
    exact mul_self_pos.mpr hz0
  refine ⟨hpos, ?_⟩
  rcases hsq with ⟨z, hz⟩
  have hnat_eq : x.natAbs * (∏ a ∈ S.erase x, a).natAbs = z.natAbs ^ 2 := by
    rw [← Int.natAbs_mul, hprod, hz, ← sq, Int.natAbs_pow]
  have hx_nat0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  have hS'_nat0 : (∏ a ∈ S.erase x, a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hS'_ne
  refine Nat.eq_of_factorization_eq (radQ_ne_zero 2 _) (radQ_ne_zero 2 _) fun p ↦ ?_
  rw [factorization_radQ, factorization_radQ]
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hnat_eq
  rw [Nat.factorization_mul hx_nat0 hS'_nat0, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at hfac
  omega

private theorem exists_mul_radQ_two_sq_eq_of_isSquare_prod {S : Finset ℤ} (hS0 : ∀ a ∈ S, a ≠ 0)
    {x : ℤ} (hx : x ∈ S) (hsq : IsSquare (∏ a ∈ S, a)) :
    ∃ m : ℕ, 0 < m ∧
      x = (if 0 < ∏ a ∈ S.erase x, a then (1 : ℤ) else -1) *
        (radQ 2 (∏ a ∈ S.erase x, a).natAbs : ℤ) * (m : ℤ) ^ 2 := by
  have hx0 : x ≠ 0 := hS0 x hx
  obtain ⟨hpos, hrad⟩ := radQ_two_erase_eq_of_isSquare_prod hS0 hx hsq
  let m : ℕ := ∏ p ∈ x.natAbs.primeFactors, p ^ (x.natAbs.factorization p / 2)
  have hxm : radQ 2 x.natAbs * m ^ 2 = x.natAbs := radQ_mul_pow_eq (Int.natAbs_ne_zero.mpr hx0)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hx0 <| Int.natAbs_eq_zero.mp <| by
    rw [← hxm, hm0, zero_pow two_ne_zero, mul_zero]
  refine ⟨m, hm_pos, ?_⟩
  have hmag : (x.natAbs : ℤ) = (radQ 2 (∏ a ∈ S.erase x, a).natAbs : ℤ) * (m : ℤ) ^ 2 := by
    rw [← hrad]; exact_mod_cast hxm.symm
  have hP0 : (∏ a ∈ S.erase x, a) ≠ 0 :=
    prod_ne_zero_of_forall_ne_zero fun a ha ↦ hS0 a (Finset.mem_of_mem_erase ha)
  split_ifs with hPpos
  · have hx_pos : 0 < x := by nlinarith
    rw [one_mul, ← hmag, Int.natAbs_of_nonneg hx_pos.le]
  · have hPneg : ∏ a ∈ S.erase x, a < 0 := lt_of_le_of_ne (not_lt.mp hPpos) hP0
    have hx_neg : x < 0 := by nlinarith
    rw [neg_one_mul, neg_mul, ← hmag, Int.ofNat_natAbs_of_nonpos hx_neg.le, neg_neg]

private theorem noSquare_oddProdSquare_exists_three_le {B : Finset ℤ}
    (hnoSq : ∀ b ∈ B, ¬ IsPerfectPow 2 b) {S : Finset ℤ} (hSB : S ⊆ B) (hodd : Odd S.card)
    (hsq : IsSquare (∏ a ∈ S, a)) :
    3 ≤ S.card ∧ ∀ a ∈ S, a ≠ 0 := by
  have hS0 : ∀ a ∈ S, a ≠ 0 := fun a ha ↦
    ne_zero_of_not_isPerfectPow two_ne_zero (hnoSq a (hSB ha))
  have h1 : S.card ≠ 1 := by
    intro hcard1
    rcases Finset.card_eq_one.mp hcard1 with ⟨a, rfl⟩
    simp only [Finset.prod_singleton] at hsq
    exact hnoSq a (hSB (Finset.mem_singleton_self a)) (isPerfectPow_two_iff_isSquare.mpr hsq)
  obtain ⟨m, hm⟩ := hodd
  have h3 : 3 ≤ S.card := by omega
  exact ⟨h3, hS0⟩

/-- Explicit binomial upper bound on the number of `k`-element subsets `B` of `symmInterval N`
containing no perfect square yet containing an odd-cardinality subset `S ⊆ B` whose product is a
square. -/
theorem card_symmInterval_noSquare_oddProdSquare_le_sum (k N : ℕ) :
    (((symmInterval N).powersetCard k).filter
      (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
        ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card ≤
      ∑ r ∈ (Finset.Icc 3 k).filter Odd,
        (2 * N).choose (r - 1) * (2 * N + 1 - r).choose (k - r) * (Nat.sqrt N + 1) := by
  let Target : Finset (Finset ℤ) := ((symmInterval N).powersetCard k).filter
    (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧ ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))
  let R : Finset ℕ := (Finset.Icc 3 k).filter Odd
  let M : ℕ := Nat.sqrt N + 1
  let nonZeroInt : Finset ℤ := (symmInterval N).erase 0
  have hcard_nz : nonZeroInt.card = 2 * N := by
    have h0mem : (0 : ℤ) ∈ symmInterval N := by simp
    rw [Finset.card_erase_of_mem h0mem, card_symmInterval]; omega
  let stepX : Finset ℤ → ℕ → ℤ := fun S' m ↦
    (if 0 < ∏ a ∈ S', a then (1 : ℤ) else -1) *
      (radQ 2 (∏ a ∈ S', a).natAbs : ℤ) * (m : ℤ) ^ 2
  let innerFin : ℕ → Finset ℤ → ℕ → Finset (Finset ℤ) := fun r S' m ↦
    let x := stepX S' m
    if x ∈ symmInterval N ∧ x ∉ S' then
      ((symmInterval N \ insert x S').powersetCard (k - r)).image fun C ↦ insert x (S' ∪ C)
    else ∅
  let step : ℕ → Finset (Finset ℤ) := fun r ↦
    (nonZeroInt.powersetCard (r - 1)).biUnion fun S' ↦
      (Finset.Ico 1 M).biUnion fun m ↦ innerFin r S' m
  have hcov : Target ⊆ R.biUnion step := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBk, hnoSq, S, hSB, hodd, hsq⟩
    rcases Finset.mem_powersetCard.mp hBk with ⟨hBN, hBcard⟩
    obtain ⟨hS3, hS0⟩ := noSquare_oddProdSquare_exists_three_le hnoSq hSB hodd hsq
    have hSk : S.card ≤ k := by rw [← hBcard]; exact Finset.card_le_card hSB
    have hr_mem : S.card ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS3, hSk⟩, hodd⟩
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' : Finset ℤ := S.erase x
    obtain ⟨m, hm_pos, hx_eq⟩ := exists_mul_radQ_two_sq_eq_of_isSquare_prod hS0 hxS hsq
    have hx_step : stepX S' m = x := hx_eq.symm
    have hxm_le : m ^ 2 ≤ N := by
      have hxN : x.natAbs ≤ N := mem_symmInterval_iff_natAbs_le.mp (hBN (hSB hxS))
      have hpos_rad : 0 < radQ 2 (∏ a ∈ S', a).natAbs := radQ_pos 2 _
      have hprod_eq : radQ 2 (∏ a ∈ S', a).natAbs * m ^ 2 = x.natAbs := by
        have h1 := congrArg Int.natAbs hx_eq
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_natCast]
          at h1
        have hsign : (if 0 < ∏ a ∈ S', a then (1 : ℤ) else -1).natAbs = 1 := by
          split_ifs <;> simp
        rw [hsign, one_mul] at h1
        exact h1.symm
      exact (Nat.le_mul_of_pos_left (m ^ 2) hpos_rad).trans (hprod_eq ▸ hxN)
    have hm_lt : m < M := Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hxm_le)
    let C : Finset ℤ := B \ S
    have hS_ins : insert x S' = S := Finset.insert_erase hxS
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hxS
    have hS'_sub : S' ⊆ nonZeroInt := fun y hy ↦ Finset.mem_erase.mpr
      ⟨hS0 y (Finset.mem_of_mem_erase hy), hBN (hSB (Finset.mem_of_mem_erase hy))⟩
    have hx_memN : stepX S' m ∈ symmInterval N := hx_step ▸ hBN (hSB hxS)
    have hx_notMemS' : stepX S' m ∉ S' := hx_step ▸ Finset.notMem_erase x S
    have hC_sub : C ⊆ symmInterval N \ insert (stepX S' m) S' := by
      rw [hx_step, hS_ins]
      intro c hc
      rcases Finset.mem_sdiff.mp hc with ⟨hcB, hcS⟩
      exact Finset.mem_sdiff.mpr ⟨hBN hcB, hcS⟩
    have hC_card : C.card = k - S.card := by
      rw [Finset.card_sdiff_of_subset hSB, hBcard]
    have hunion : insert (stepX S' m) (S' ∪ C) = B := by
      rw [hx_step, ← Finset.insert_union, hS_ins, Finset.union_sdiff_of_subset hSB]
    refine Finset.mem_biUnion.mpr ⟨S.card, hr_mem, Finset.mem_biUnion.mpr
      ⟨S', Finset.mem_powersetCard.mpr ⟨hS'_sub, hS'_card⟩, Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, hm_lt⟩, ?_⟩⟩⟩
    dsimp only [innerFin]
    split_ifs with hcond
    · exact Finset.mem_image.mpr ⟨C, Finset.mem_powersetCard.mpr ⟨hC_sub, hC_card⟩, hunion⟩
    · exact absurd ⟨hx_memN, hx_notMemS'⟩ hcond
  have hstep_card : ∀ r ∈ R, (step r).card ≤
      (2 * N).choose (r - 1) * (2 * N + 1 - r).choose (k - r) * M := fun r hr ↦ by
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hIco_le : (Finset.Ico 1 M).card ≤ M := by rw [Nat.card_Ico]; omega
    calc (step r).card
        ≤ ∑ S' ∈ nonZeroInt.powersetCard (r - 1),
            ((Finset.Ico 1 M).biUnion fun m ↦ innerFin r S' m).card := Finset.card_biUnion_le
      _ ≤ ∑ _S' ∈ nonZeroInt.powersetCard (r - 1),
            M * (2 * N + 1 - r).choose (k - r) := by
          refine Finset.sum_le_sum fun S' hS' ↦ ?_
          have hS'_sub : S' ⊆ symmInterval N :=
            (Finset.mem_powersetCard.mp hS').1.trans (Finset.erase_subset 0 _)
          have hS'_card := (Finset.mem_powersetCard.mp hS').2
          refine Finset.card_biUnion_le.trans ?_
          have hterm_le : ∀ m ∈ Finset.Ico 1 M,
              (innerFin r S' m).card ≤ (2 * N + 1 - r).choose (k - r) := fun m _ ↦ by
            dsimp only [innerFin]
            split_ifs with hx
            · refine Finset.card_image_le.trans ?_
              rw [Finset.card_powersetCard]
              refine Nat.choose_le_choose (k - r) ?_
              have hins_sub : insert (stepX S' m) S' ⊆ symmInterval N :=
                Finset.insert_subset_iff.mpr ⟨hx.1, hS'_sub⟩
              have hins_card : (insert (stepX S' m) S').card = r := by
                rw [Finset.card_insert_of_notMem hx.2, hS'_card]; omega
              rw [Finset.card_sdiff_of_subset hins_sub, card_symmInterval, hins_card]
            · simp
          exact (Finset.sum_le_card_nsmul _ _ _ hterm_le).trans
            (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hIco_le)
      _ = (2 * N).choose (r - 1) * (M * (2 * N + 1 - r).choose (k - r)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hcard_nz]
      _ = (2 * N).choose (r - 1) * (2 * N + 1 - r).choose (k - r) * M := by ring
  exact (Finset.card_le_card hcov).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum hstep_card))

/-- Explicit binomial upper bound on the number of `k`-element subsets `B` of `mulBox N`
containing no perfect square yet containing an odd-cardinality subset `S ⊆ B` whose product is a
square. -/
theorem card_mulBox_noSquare_oddProdSquare_le_sum (k N : ℕ) :
    (((mulBox N).powersetCard k).filter
      (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
        ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card ≤
      ∑ r ∈ (Finset.Icc 3 k).filter Odd,
        (2 * (N + 1) ^ N).choose (r - 1) * (2 * (N + 1) ^ N - r).choose (k - r) *
          (N / 2 + 1) ^ N := by
  let Target : Finset (Finset ℤ) := ((mulBox N).powersetCard k).filter
    (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧ ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))
  let R : Finset ℕ := (Finset.Icc 3 k).filter Odd
  let fibers : ℤ → Finset ℤ := fun P ↦
    ((Finset.univ.filter fun e : Fin N → Fin (N + 1) ↦
      ∀ i : Fin N, (e i : ℕ) % 2 = P.natAbs.factorization (Nat.nth Nat.Prime i) % 2).image
      fun e ↦ mulBoxElem N (decide (0 < P)) e)
  let innerFin : ℕ → Finset ℤ → ℤ → Finset (Finset ℤ) := fun r S' x ↦
    if x ∈ mulBox N ∧ x ∉ S' then
      ((mulBox N \ insert x S').powersetCard (k - r)).image fun C ↦ insert x (S' ∪ C)
    else ∅
  let step : ℕ → Finset (Finset ℤ) := fun r ↦
    ((mulBox N).powersetCard (r - 1)).biUnion fun S' ↦
      (fibers (∏ a ∈ S', a)).biUnion fun x ↦ innerFin r S' x
  have hcov : Target ⊆ R.biUnion step := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBk, hnoSq, S, hSB, hodd, hsq⟩
    rcases Finset.mem_powersetCard.mp hBk with ⟨hBN, hBcard⟩
    obtain ⟨hS3, hS0⟩ := noSquare_oddProdSquare_exists_three_le hnoSq hSB hodd hsq
    have hSk : S.card ≤ k := by rw [← hBcard]; exact Finset.card_le_card hSB
    have hr_mem : S.card ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS3, hSk⟩, hodd⟩
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' : Finset ℤ := S.erase x
    obtain ⟨hpos, hrad⟩ := radQ_two_erase_eq_of_isSquare_prod hS0 hxS hsq
    rcases mem_mulBox_iff_exists.mp (hBN (hSB hxS)) with ⟨s, e, hxe⟩
    have hx_mem_fib : x ∈ fibers (∏ a ∈ S', a) := by
      have hS'_ne : (∏ a ∈ S', a) ≠ 0 :=
        prod_ne_zero_of_forall_ne_zero fun a ha ↦ hS0 a (Finset.mem_of_mem_erase ha)
      have hs_eq : s = decide (0 < ∏ a ∈ S', a) := by
        have hxpos_iff : 0 < x ↔ s = true := hxe ▸ mulBoxElem_pos_iff N s e
        have hPpos_iff : 0 < x ↔ 0 < ∏ a ∈ S', a := by
          rcases lt_or_gt_of_ne hS'_ne with hPneg | hPpos
          · constructor
            · intro hxpos; exfalso; nlinarith
            · intro hlt; exact absurd hlt (not_lt.mpr hPneg.le)
          · constructor
            · intro _; exact hPpos
            · intro _; nlinarith
        exact Bool.eq_iff_iff.mpr (by rw [← hxpos_iff, hPpos_iff, decide_eq_true_eq])
      have he_mod : ∀ i : Fin N,
          (e i : ℕ) % 2 = (∏ a ∈ S', a).natAbs.factorization (Nat.nth Nat.Prime i) % 2 := by
        intro i
        have hfac : (radQ 2 x.natAbs).factorization (Nat.nth Nat.Prime i) =
            (radQ 2 (∏ a ∈ S', a).natAbs).factorization (Nat.nth Nat.Prime i) :=
          congrArg (fun n : ℕ ↦ n.factorization (Nat.nth Nat.Prime i)) hrad
        have hxfac : x.natAbs.factorization (Nat.nth Nat.Prime i) = (e i : ℕ) := by
          rw [← hxe, factorization_natAbs_mulBoxElem_nth]
        rw [factorization_radQ, factorization_radQ, hxfac] at hfac
        exact hfac
      refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_mod⟩, ?_⟩
      rw [← hs_eq, hxe]
    let C : Finset ℤ := B \ S
    have hS_ins : insert x S' = S := Finset.insert_erase hxS
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hxS
    have hS'_sub : S' ⊆ mulBox N := (Finset.erase_subset x S).trans (hSB.trans hBN)
    have hC_sub : C ⊆ mulBox N \ insert x S' := by
      rw [hS_ins]
      intro c hc
      rcases Finset.mem_sdiff.mp hc with ⟨hcB, hcS⟩
      exact Finset.mem_sdiff.mpr ⟨hBN hcB, hcS⟩
    have hC_card : C.card = k - S.card := by rw [Finset.card_sdiff_of_subset hSB, hBcard]
    have hunion : insert x (S' ∪ C) = B := by
      rw [← Finset.insert_union, hS_ins, Finset.union_sdiff_of_subset hSB]
    refine Finset.mem_biUnion.mpr ⟨S.card, hr_mem, Finset.mem_biUnion.mpr
      ⟨S', Finset.mem_powersetCard.mpr ⟨hS'_sub, hS'_card⟩, Finset.mem_biUnion.mpr
        ⟨x, hx_mem_fib, ?_⟩⟩⟩
    dsimp only [innerFin]
    split_ifs with hcond
    · exact Finset.mem_image.mpr ⟨C, Finset.mem_powersetCard.mpr ⟨hC_sub, hC_card⟩, hunion⟩
    · exact absurd ⟨hBN (hSB hxS), Finset.notMem_erase x S⟩ hcond
  have hfib_le : ∀ P : ℤ, (fibers P).card ≤ (N / 2 + 1) ^ N := fun P ↦
    Finset.card_image_le.trans (card_pi_modEq_le _)
  have hstep_card : ∀ r ∈ R, (step r).card ≤
      (2 * (N + 1) ^ N).choose (r - 1) * (2 * (N + 1) ^ N - r).choose (k - r) *
        (N / 2 + 1) ^ N := fun r hr ↦ by
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    calc (step r).card
        ≤ ∑ S' ∈ (mulBox N).powersetCard (r - 1),
            ((fibers (∏ a ∈ S', a)).biUnion fun x ↦ innerFin r S' x).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S' ∈ (mulBox N).powersetCard (r - 1),
            (N / 2 + 1) ^ N * (2 * (N + 1) ^ N - r).choose (k - r) := by
          refine Finset.sum_le_sum fun S' hS' ↦ ?_
          have hS'_sub := (Finset.mem_powersetCard.mp hS').1
          have hS'_card := (Finset.mem_powersetCard.mp hS').2
          refine Finset.card_biUnion_le.trans ?_
          have hterm_le : ∀ x ∈ fibers (∏ a ∈ S', a),
              (innerFin r S' x).card ≤ (2 * (N + 1) ^ N - r).choose (k - r) := fun x _ ↦ by
            dsimp only [innerFin]
            split_ifs with hx
            · refine Finset.card_image_le.trans ?_
              rw [Finset.card_powersetCard]
              refine Nat.choose_le_choose (k - r) ?_
              have hins_sub : insert x S' ⊆ mulBox N :=
                Finset.insert_subset_iff.mpr ⟨hx.1, hS'_sub⟩
              have hins_card : (insert x S').card = r := by
                rw [Finset.card_insert_of_notMem hx.2, hS'_card]; omega
              rw [Finset.card_sdiff_of_subset hins_sub, card_mulBox, hins_card]
            · simp
          exact (Finset.sum_le_card_nsmul _ _ _ hterm_le).trans
            (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hfib_le _))
      _ = (2 * (N + 1) ^ N).choose (r - 1) *
            ((N / 2 + 1) ^ N * (2 * (N + 1) ^ N - r).choose (k - r)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, card_mulBox]
      _ = (2 * (N + 1) ^ N).choose (r - 1) * (2 * (N + 1) ^ N - r).choose (k - r) *
            (N / 2 + 1) ^ N := by ring
  exact (Finset.card_le_card hcov).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum hstep_card))

/-- Asymptotic additive bound for `q = 2`: there exists `a'' > 0` such that for all `N ≥ 1`, the
number of `k`-element subsets of `symmInterval N` containing no perfect square yet containing an
odd-cardinality subset with square product is at most `a'' * N ^ (k - (1 - 1 / 2))`. -/
theorem exists_pos_card_symmInterval_noSquare_oddProdSquare_le (k : ℕ) :
    ∃ a'' : ℝ, 0 < a'' ∧ ∀ N : ℕ, 1 ≤ N →
      ((((symmInterval N).powersetCard k).filter
        (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
          ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card : ℝ) ≤
          a'' * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (2 : ℝ))) := by
  let R : Finset ℕ := (Finset.Icc 3 k).filter Odd
  refine ⟨(R.card + 1 : ℝ) * 2 * (3 : ℝ) ^ k, by positivity, fun N hN ↦ ?_⟩
  have hsum : ((((symmInterval N).powersetCard k).filter
      (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
        ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card : ℝ) ≤
      ∑ r ∈ R, ((2 * N).choose (r - 1) : ℝ) *
        ((2 * N + 1 - r).choose (k - r) : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_symmInterval_noSquare_oddProdSquare_le_sum k N
  have hsqrt : ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / (2 : ℝ)) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ)) := by
      have hsq : ((Nat.sqrt N : ℝ) ^ (2 : ℝ)) ≤ (N : ℝ) := by
        have : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' N
        simpa [Real.rpow_natCast] using (by exact_mod_cast this : ((Nat.sqrt N : ℝ) ^ 2) ≤ (N : ℝ))
      have hle := Real.rpow_le_rpow (by positivity) hsq (by positivity : 0 ≤ 1 / (2 : ℝ))
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at hle
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    push_cast; linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNR1 : (2 * (N : ℝ) + 1) ≤ 3 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hterm : ∀ r ∈ R, ((2 * N).choose (r - 1) : ℝ) *
      ((2 * N + 1 - r).choose (k - r) : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤
      2 * (3 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (2 : ℝ))) := fun r hr ↦ by
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hrk : r ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    have hc1 : ((2 * N).choose (r - 1) : ℝ) ≤ (3 * (N : ℝ)) ^ (r - 1) := by
      have h0 : ((2 * N).choose (r - 1) : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (r - 1) := by
        exact_mod_cast Nat.choose_le_pow _ _
      have h23 : (2 * (N : ℝ)) ≤ 3 * (N : ℝ) := by linarith
      exact h0.trans (by push_cast; exact pow_le_pow_left₀ (by positivity) h23 _)
    have hc2 : ((2 * N + 1 - r).choose (k - r) : ℝ) ≤ (3 * (N : ℝ)) ^ (k - r) := by
      have h0 : ((2 * N + 1 - r).choose (k - r) : ℝ) ≤ ((2 * N + 1 - r : ℕ) : ℝ) ^ (k - r) := by
        exact_mod_cast Nat.choose_le_pow _ _
      have hsub : ((2 * N + 1 - r : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
        have : (2 * N + 1 - r : ℕ) ≤ 2 * N + 1 := Nat.sub_le _ _
        exact (by exact_mod_cast this : ((2 * N + 1 - r : ℕ) : ℝ) ≤ 2 * (N : ℝ) + 1).trans hNR1
      exact h0.trans (pow_le_pow_left₀ (by positivity) hsub _)
    have hexp_sum : (r - 1) + (k - r) = k - 1 := by omega
    have h3pow : (3 : ℝ) ^ (k - 1) ≤ (3 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    calc ((2 * N).choose (r - 1) : ℝ) *
          ((2 * N + 1 - r).choose (k - r) : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ)
        ≤ (3 * (N : ℝ)) ^ (r - 1) * (3 * (N : ℝ)) ^ (k - r) * (2 * (N : ℝ) ^ (1 / (2 : ℝ))) :=
          mul_le_mul (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)) hsqrt
            (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (3 : ℝ) ^ (k - 1) * ((N : ℝ) ^ (k - 1) * (N : ℝ) ^ (1 / (2 : ℝ))) := by
          rw [← pow_add, hexp_sum, mul_pow]; ring
      _ ≤ 2 * (3 : ℝ) ^ k * ((N : ℝ) ^ (k - 1) * (N : ℝ) ^ (1 / (2 : ℝ))) := by
          have h23 : 2 * (3 : ℝ) ^ (k - 1) ≤ 2 * (3 : ℝ) ^ k := by linarith
          exact mul_le_mul_of_nonneg_right h23 (by positivity)
      _ = 2 * (3 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (2 : ℝ))) := by
          congr 1
          rw [← Real.rpow_natCast (N : ℝ) (k - 1), ← Real.rpow_add hNpos,
            Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          congr 1; ring
  have hsum2 : ∑ r ∈ R, ((2 * N).choose (r - 1) : ℝ) *
      ((2 * N + 1 - r).choose (k - r) : ℝ) * ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤
      (R.card : ℝ) * (2 * (3 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (2 : ℝ)))) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hnonneg : 0 ≤ 2 * (3 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (2 : ℝ))) := by positivity
  refine hsum.trans (hsum2.trans ?_)
  nlinarith

/-- Equivalent `N ^ (k - 1 / 2)` form of `exists_pos_card_symmInterval_noSquare_oddProdSquare_le`.
-/
theorem exists_pos_card_symmInterval_noSquare_oddProdSquare_le_sub_half (k : ℕ) :
    ∃ a'' : ℝ, 0 < a'' ∧ ∀ N : ℕ, 1 ≤ N →
      ((((symmInterval N).powersetCard k).filter
        (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
          ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card : ℝ) ≤
          a'' * (N : ℝ) ^ ((k : ℝ) - 1 / (2 : ℝ)) := by
  obtain ⟨a'', ha'', hbound⟩ := exists_pos_card_symmInterval_noSquare_oddProdSquare_le k
  refine ⟨a'', ha'', fun N hN ↦ ?_⟩
  simpa only [show (1 : ℝ) - 1 / (2 : ℝ) = 1 / (2 : ℝ) by norm_num] using hbound N hN

/-- Asymptotic multiplicative bound for `q = 2`: there exists `m'' > 0` such that for all `N : ℕ`,
the number of `k`-element subsets of `mulBox N` containing no perfect square yet containing an
odd-cardinality subset with square product is at most `m'' * (N ^ (N * k) / 2 ^ N)`. -/
theorem exists_pos_card_mulBox_noSquare_oddProdSquare_le (k : ℕ) :
    ∃ m'' : ℝ, 0 < m'' ∧ ∀ N : ℕ,
      ((((mulBox N).powersetCard k).filter
        (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
          ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card : ℝ) ≤
          m'' * ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N) := by
  let R : Finset ℕ := (Finset.Icc 3 k).filter Odd
  refine ⟨(R.card + 1 : ℝ) * 2 ^ k * Real.exp ((2 : ℝ) + (k : ℝ)), by positivity, fun N ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · have hc : (((mulBox 0).powersetCard k).filter
        (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
          ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card ≤ 2 ^ k :=
      (Finset.card_filter_le _ _).trans <| by
        rw [Finset.card_powersetCard, card_mulBox]; simpa using Nat.choose_le_pow 2 k
    have hcR : ((((mulBox 0).powersetCard k).filter
        (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
          ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast hc
    have hmul1 : (1 : ℝ) ≤ (R.card + 1 : ℝ) * Real.exp ((2 : ℝ) + (k : ℝ)) := by
      have h0 : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg R.card
      have h1 : (1 : ℝ) ≤ (R.card + 1 : ℝ) := by linarith
      have h2 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) + (k : ℝ)) := Real.one_le_exp (by positivity)
      nlinarith
    simpa [mul_right_comm _ ((2 : ℝ) ^ k)] using
      hcR.trans (le_mul_of_one_le_left (by positivity) hmul1)
  · have hsum : ((((mulBox N).powersetCard k).filter
        (fun B ↦ (∀ b ∈ B, ¬ IsPerfectPow 2 b) ∧
          ∃ S ⊆ B, Odd S.card ∧ IsSquare (∏ a ∈ S, a))).card : ℝ) ≤
        ∑ r ∈ R, ((2 * (N + 1) ^ N).choose (r - 1) : ℝ) *
          ((2 * (N + 1) ^ N - r).choose (k - r) : ℝ) * ((N / 2 + 1 : ℕ) : ℝ) ^ N := by
      exact_mod_cast card_mulBox_noSquare_oddProdSquare_le_sum k N
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hdiv_pow : ((N / 2 + 1 : ℕ) : ℝ) ^ N ≤ Real.exp 2 * ((N : ℝ) ^ N / (2 : ℝ) ^ N) := by
      simpa using nat_div_add_one_pow_le_exp_mul two_pos hN
    have hterm : ∀ r ∈ R, ((2 * (N + 1) ^ N).choose (r - 1) : ℝ) *
        ((2 * (N + 1) ^ N - r).choose (k - r) : ℝ) * ((N / 2 + 1 : ℕ) : ℝ) ^ N ≤
        2 ^ k * Real.exp ((2 : ℝ) + (k : ℝ)) * ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N) := fun r hr ↦ by
      have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hrk : r ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
      have h1 := choose_mulBox_le_exp_pow hN (r - 1)
      have h2 : ((2 * (N + 1) ^ N - r).choose (k - r) : ℝ) ≤
          (2 : ℝ) ^ (k - r) * Real.exp (k - r : ℕ) * (N : ℝ) ^ (N * (k - r)) := by
        have hcsub : ((2 * (N + 1) ^ N - r).choose (k - r) : ℝ) ≤
            ((2 * (N + 1) ^ N).choose (k - r) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose (k - r) (Nat.sub_le (2 * (N + 1) ^ N) r)
        exact hcsub.trans (choose_mulBox_le_exp_pow hN (k - r))
      have hexp_sum : (r - 1) + (k - r) = k - 1 := by omega
      have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      have he2k : Real.exp ((r - 1 : ℕ) : ℝ) * Real.exp ((k - r : ℕ) : ℝ) * Real.exp 2 ≤
          Real.exp ((2 : ℝ) + (k : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hksub : ((r - 1 : ℕ) : ℝ) + ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast hexp_sum.trans_le (Nat.sub_le k 1)
        exact Real.exp_le_exp.mpr (by linarith)
      have hNpow : (N : ℝ) ^ (N * (r - 1)) * (N : ℝ) ^ (N * (k - r)) * (N : ℝ) ^ N =
          (N : ℝ) ^ (N * k) := by
        rw [← pow_add, ← pow_add]
        congr 1
        calc N * (r - 1) + N * (k - r) + N = N * ((r - 1) + (k - r) + 1) := by ring
          _ = N * k := by rw [hexp_sum, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      calc ((2 * (N + 1) ^ N).choose (r - 1) : ℝ) *
            ((2 * (N + 1) ^ N - r).choose (k - r) : ℝ) * ((N / 2 + 1 : ℕ) : ℝ) ^ N
          ≤ ((2 : ℝ) ^ (r - 1) * Real.exp (r - 1 : ℕ) * (N : ℝ) ^ (N * (r - 1))) *
              ((2 : ℝ) ^ (k - r) * Real.exp (k - r : ℕ) * (N : ℝ) ^ (N * (k - r))) *
              (Real.exp 2 * ((N : ℝ) ^ N / (2 : ℝ) ^ N)) :=
            mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) hdiv_pow
              (by positivity) (by positivity)
        _ = (((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (k - r)) *
              (Real.exp (r - 1 : ℕ) * Real.exp (k - r : ℕ) * Real.exp 2)) *
              (((N : ℝ) ^ (N * (r - 1)) * (N : ℝ) ^ (N * (k - r)) * (N : ℝ) ^ N) /
                (2 : ℝ) ^ N) := by ring
        _ = ((2 : ℝ) ^ (k - 1) *
              (Real.exp (r - 1 : ℕ) * Real.exp (k - r : ℕ) * Real.exp 2)) *
              ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N) := by rw [← pow_add, hexp_sum, hNpow]
        _ ≤ ((2 : ℝ) ^ k * Real.exp ((2 : ℝ) + (k : ℝ))) *
              ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h2pow he2k (by positivity) (by positivity)) (by positivity)
    have hsum2 : ∑ r ∈ R, ((2 * (N + 1) ^ N).choose (r - 1) : ℝ) *
        ((2 * (N + 1) ^ N - r).choose (k - r) : ℝ) * ((N / 2 + 1 : ℕ) : ℝ) ^ N ≤
        (R.card : ℝ) *
          (2 ^ k * Real.exp ((2 : ℝ) + (k : ℝ)) * ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N)) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hnonneg :
        0 ≤ 2 ^ k * Real.exp ((2 : ℝ) + (k : ℝ)) * ((N : ℝ) ^ (N * k) / (2 : ℝ) ^ N) := by
      positivity
    refine hsum.trans (hsum2.trans ?_)
    nlinarith

/-! ### 6. Odd prime `q` disjoint ratio combinatorial bounds -/

/-- Prime-exponent and `q`-free radical determination for a `q`-th power product ratio: if `A₁`
and `A₂` consist of nonzero integers, `x ∈ A₂`, `1 ≤ q`, `g ≠ 0`, and
`∏_{a ∈ A₁} a = g ^ q * ∏_{b ∈ A₂} b` in `ℚ`, then for every natural number `p`,
`(v_p(|x|) + ∑_{b ∈ A₂.erase x} v_p(|b|)) % q = (∑_{a ∈ A₁} v_p(|a|)) % q`, and `radQ q x.natAbs`
equals `radQ q ((∏_{a ∈ A₁} |a|) * (∏_{b ∈ A₂.erase x} |b|) ^ (q - 1))`. -/
theorem radQ_erase_eq_of_prod_eq_pow_mul_prod {q : ℕ} (hq : 1 ≤ q)
    {A₁ A₂ : Finset ℤ} (hA₁ : ∀ a ∈ A₁, a ≠ 0) (hA₂ : ∀ b ∈ A₂, b ≠ 0) {x : ℤ} (hx : x ∈ A₂)
    {g : ℚ} (hg : g ≠ 0)
    (hratio : (∏ a ∈ A₁, (a : ℚ)) = g ^ q * (∏ b ∈ A₂, (b : ℚ))) :
    (∀ p : ℕ, (x.natAbs.factorization p + ∑ b ∈ A₂.erase x, b.natAbs.factorization p) % q =
      (∑ a ∈ A₁, a.natAbs.factorization p) % q) ∧
      radQ q x.natAbs =
        radQ q ((∏ a ∈ A₁, a.natAbs) * (∏ b ∈ A₂.erase x, b.natAbs) ^ (q - 1)) := by
  have hg_num : g.num ≠ 0 := Rat.num_ne_zero.mpr hg
  have hg_den : g.den ≠ 0 := g.pos.ne'
  have hrat_eq : ((∏ a ∈ A₁, (a : ℚ)) * (g.den : ℚ) ^ q) =
      (g.num : ℚ) ^ q * (∏ b ∈ A₂, (b : ℚ)) := by
    have hmul : (∏ a ∈ A₁, (a : ℚ)) * (g.den : ℚ) ^ q =
        (g ^ q * (∏ b ∈ A₂, (b : ℚ))) * (g.den : ℚ) ^ q :=
      congrArg (fun z : ℚ ↦ z * (g.den : ℚ) ^ q) hratio
    have hg_cast : g * (g.den : ℚ) = (g.num : ℚ) := by
      calc g * (g.den : ℚ) = ((g.num : ℚ) / (g.den : ℚ)) * (g.den : ℚ) := by rw [Rat.num_div_den]
        _ = (g.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hg_den)
    rw [hmul, mul_right_comm, ← mul_pow, hg_cast]
  have hint_eq : (∏ a ∈ A₁, a) * (g.den : ℤ) ^ q = g.num ^ q * (∏ b ∈ A₂, b) := by
    apply Int.cast_injective (α := ℚ); push_cast; exact hrat_eq
  have hnat_eq : (∏ a ∈ A₁, a.natAbs) * g.den ^ q = g.num.natAbs ^ q * (∏ b ∈ A₂, b.natAbs) := by
    have h1 := congrArg Int.natAbs hint_eq
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, natAbs_prod_finset] using h1
  let U : ℕ := ∏ a ∈ A₁, a.natAbs
  let V : ℕ := ∏ b ∈ A₂.erase x, b.natAbs
  have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha ↦ Int.natAbs_ne_zero.mpr (hA₁ a ha)
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb ↦
    Int.natAbs_ne_zero.mpr (hA₂ b (Finset.mem_of_mem_erase hb))
  have hx0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hA₂ x hx)
  have hA₂_nat : (∏ b ∈ A₂, b.natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ Int.natAbs_ne_zero.mpr (hA₂ b hb)
  have hmod_all : ∀ p : ℕ,
      (x.natAbs.factorization p + ∑ b ∈ A₂.erase x, b.natAbs.factorization p) % q =
        (∑ a ∈ A₁, a.natAbs.factorization p) % q := fun p ↦ by
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hnat_eq
    rw [Nat.factorization_mul hU (pow_ne_zero q hg_den),
      Nat.factorization_mul (pow_ne_zero q (Int.natAbs_ne_zero.mpr hg_num)) hA₂_nat,
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Nat.factorization_prod_apply fun a ha ↦ Int.natAbs_ne_zero.mpr (hA₁ a ha),
      Nat.factorization_prod_apply fun b hb ↦ Int.natAbs_ne_zero.mpr (hA₂ b hb),
      ← Finset.add_sum_erase A₂ (fun b ↦ b.natAbs.factorization p) hx] at hfac
    have hmod : (∑ a ∈ A₁, a.natAbs.factorization p + q * g.den.factorization p) % q =
        (q * g.num.natAbs.factorization p +
          (x.natAbs.factorization p + ∑ b ∈ A₂.erase x, b.natAbs.factorization p)) % q :=
      congrArg (· % q) hfac
    rw [Nat.add_mul_mod_self_left, add_comm (q * _), Nat.add_mul_mod_self_left] at hmod
    exact hmod.symm
  refine ⟨hmod_all, ?_⟩
  have hA₂_split : (∏ b ∈ A₂, b.natAbs) = x.natAbs * V :=
    (Finset.mul_prod_erase A₂ (fun b ↦ b.natAbs) hx).symm
  have hpowV : V * V ^ (q - 1) = V ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]
  have hmulV : (U * V ^ (q - 1)) * g.den ^ q = x.natAbs * (g.num.natAbs * V) ^ q := by
    calc (U * V ^ (q - 1)) * g.den ^ q = (U * g.den ^ q) * V ^ (q - 1) := by ring
      _ = g.num.natAbs ^ q * (x.natAbs * V) * V ^ (q - 1) := by rw [hnat_eq, hA₂_split]
      _ = x.natAbs * (g.num.natAbs ^ q * (V * V ^ (q - 1))) := by ring
      _ = x.natAbs * (g.num.natAbs * V) ^ q := by rw [hpowV, mul_pow]
  have hrad := congrArg (radQ q) hmulV
  rw [radQ_mul_pow (mul_ne_zero hU (pow_ne_zero _ hV)) hg_den,
    radQ_mul_pow hx0 (mul_ne_zero (Int.natAbs_ne_zero.mpr hg_num) hV)] at hrad
  exact hrad.symm

private theorem exists_nonempty_second_of_ratioPow {q : ℕ} {D A₁ A₂ : Finset ℤ}
    (hA₁D : A₁ ⊆ D) (hA₂D : A₂ ⊆ D) (hdisj : Disjoint A₁ A₂)
    (hmod : ¬ (A₁.card ≡ A₂.card [MOD q])) {g : ℚ} (hg : g ≠ 0)
    (hratio : (∏ a ∈ A₁, (a : ℚ)) = g ^ q * (∏ b ∈ A₂, (b : ℚ))) :
    ∃ B₁ ⊆ D, ∃ B₂ ⊆ D, Disjoint B₁ B₂ ∧ B₂.Nonempty ∧
      ∃ h : ℚ, h ≠ 0 ∧ (∏ a ∈ B₁, ((a : ℤ) : ℚ)) = h ^ q * (∏ b ∈ B₂, ((b : ℤ) : ℚ)) := by
  by_cases hA₂ : A₂.Nonempty
  · exact ⟨A₁, hA₁D, A₂, hA₂D, hdisj, hA₂, g, hg, hratio⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA₂; subst hA₂
    have hA₁_ne : A₁.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact hmod rfl
    refine ⟨∅, Finset.empty_subset D, A₁, hA₁D, Finset.disjoint_empty_left A₁, hA₁_ne,
      g⁻¹, inv_ne_zero hg, ?_⟩
    simp only [Finset.prod_empty] at hratio ⊢
    rw [hratio, mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero q hg)]

/-- Asymptotic additive bound for odd prime `q`: there exists `a'' > 0` such that for all `N ≥ 1`,
the number of `k`-element subsets `D` of `symmInterval N` containing no perfect `q`-th power yet
admitting disjoint `A₁, A₂ ⊆ D` with `|A₁| ≢ |A₂| (mod q)` and `∏_{a ∈ A₁} a = g ^ q * ∏_{b ∈ A₂} b`
for some nonzero `g : ℚ` is at most `a'' * N ^ (k - (1 - 1 / q))`. -/
theorem exists_pos_card_symmInterval_noPerfectPow_ratioPow_le {q : ℕ} (hq : q.Prime)
    (hq_odd : Odd q) (k : ℕ) :
    ∃ a'' : ℝ, 0 < a'' ∧ ∀ N : ℕ, 1 ≤ N →
      ((((symmInterval N).powersetCard k).filter
        (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
          ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
            ∃ g : ℚ, g ≠ 0 ∧
              (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ)))).card : ℝ) ≤
        a'' * (N : ℝ) ^ ((k : ℝ) - (1 - 1 / (q : ℝ))) := by
  cases k with
  | zero =>
    refine ⟨1, one_pos, fun N _hN ↦ ?_⟩
    have h0 : ((symmInterval N).powersetCard 0).filter
        (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
          ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
            ∃ g : ℚ, g ≠ 0 ∧
              (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ))) = ∅ := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, rfl⟩ _ ⟨A₁, hA₁, A₂, hA₂, _, hmod, _⟩
      rw [Finset.subset_empty.mp hA₁, Finset.subset_empty.mp hA₂] at hmod; exact hmod rfl
    rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
  | succ k =>
    refine ⟨3 * (12 : ℝ) ^ k, by positivity, fun N hN ↦ ?_⟩
    let M : ℕ := ⌊(N : ℝ) ^ (1 / (q : ℝ))⌋₊
    let radVal : Finset ℤ → Finset ℤ → ℕ := fun A₁ B' ↦
      radQ q ((∏ a ∈ A₁, a.natAbs) * (∏ b ∈ B', b.natAbs) ^ (q - 1))
    let Target := ((symmInterval N).powersetCard (k + 1)).filter
      (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
        ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
          ∃ g : ℚ, g ≠ 0 ∧
            (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ)))
    let Cover : Finset (Finset ℤ) :=
      ((symmInterval N).powersetCard k).biUnion fun E ↦
        (E.powerset ×ˢ E.powerset).biUnion fun p ↦
          (symmInterval M).image fun z : ℤ ↦ insert ((radVal p.1 p.2 : ℤ) * z ^ q) E
    have hsub : Target ⊆ Cover := by
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDk, hnoPow, A₁₀, hA₁₀, A₂₀, hA₂₀, hdisj₀, hmod₀,
        g₀, hg₀, hrat₀⟩
      rcases Finset.mem_powersetCard.mp hDk with ⟨hDN, hDcard⟩
      have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd ↦
        ne_zero_of_not_isPerfectPow hq.ne_zero (hnoPow d hd)
      obtain ⟨A₁, hA₁D, A₂, hA₂D, hdisj, ⟨x, hxA₂⟩, g, hg, hrat⟩ :=
        exists_nonempty_second_of_ratioPow hA₁₀ hA₂₀ hdisj₀ hmod₀ hg₀ hrat₀
      have hxD : x ∈ D := hA₂D hxA₂
      let E : Finset ℤ := D.erase x
      have hrad := (radQ_erase_eq_of_prod_eq_pow_mul_prod hq.one_lt.le
        (fun a ha ↦ hD0 a (hA₁D ha)) (fun b hb ↦ hD0 b (hA₂D hb)) hxA₂ hg hrat).2
      obtain ⟨z, _, hxz⟩ := exists_int_pow_mul_radQ_eq hq_odd (hD0 x hxD)
      have hzM : z ∈ symmInterval M := by
        have hxN : x.natAbs ≤ N := mem_symmInterval_iff_natAbs_le.mp (hDN hxD)
        have hmag : radQ q x.natAbs * z.natAbs ^ q = x.natAbs := by
          simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] using
            congrArg Int.natAbs hxz
        exact mem_symmInterval_iff_natAbs_le.mpr (nat_pow_le_imp_le_floor_rpow hq.one_lt.le
          ((Nat.le_mul_of_pos_left _ (radQ_pos q x.natAbs)).trans (hmag.trans_le hxN)))
      have hA₁E : A₁ ⊆ E := fun a ha ↦ Finset.mem_erase.mpr
        ⟨fun hax ↦ Finset.disjoint_left.mp hdisj ha (hax ▸ hxA₂), hA₁D ha⟩
      refine Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset x D).trans hDN, by rw [Finset.card_erase_of_mem hxD, hDcard]; simp⟩,
        Finset.mem_biUnion.mpr ⟨(A₁, A₂.erase x), Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr hA₁E,
            Finset.mem_powerset.mpr (Finset.erase_subset_erase x hA₂D)⟩,
          Finset.mem_image.mpr ⟨z, hzM, ?_⟩⟩⟩
      dsimp only [radVal]; rw [← hrad, hxz, Finset.insert_erase hxD]
    have hcard_nat : Target.card ≤ (2 * N + 1).choose k * 4 ^ k * (2 * M + 1) := by
      calc Target.card ≤ Cover.card := Finset.card_le_card hsub
        _ ≤ ∑ E ∈ (symmInterval N).powersetCard k,
              ((E.powerset ×ˢ E.powerset).biUnion fun p ↦
                (symmInterval M).image fun z : ℤ ↦
                  insert ((radVal p.1 p.2 : ℤ) * z ^ q) E).card := Finset.card_biUnion_le
        _ ≤ ∑ _E ∈ (symmInterval N).powersetCard k, 4 ^ k * (2 * M + 1) := by
            refine Finset.sum_le_sum fun E hE ↦ ?_
            have hEcard : E.card = k := (Finset.mem_powersetCard.mp hE).2
            refine Finset.card_biUnion_le.trans ?_
            have hinner : ∀ p ∈ E.powerset ×ˢ E.powerset,
                ((symmInterval M).image fun z : ℤ ↦
                  insert ((radVal p.1 p.2 : ℤ) * z ^ q) E).card ≤ 2 * M + 1 := fun _ _ ↦
              Finset.card_image_le.trans (by rw [card_symmInterval])
            refine (Finset.sum_le_card_nsmul _ _ _ hinner).trans ?_
            rw [smul_eq_mul, Finset.card_product, Finset.card_powerset, hEcard, ← mul_pow]; norm_num
        _ = (2 * N + 1).choose k * 4 ^ k * (2 * M + 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, card_symmInterval]; ring
    have hM_real : (2 * (M : ℝ) + 1) ≤ 3 * (N : ℝ) ^ (1 / (q : ℝ)) := by
      have hfl : (M : ℝ) ≤ (N : ℝ) ^ (1 / (q : ℝ)) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (q : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
      linarith
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc (Target.card : ℝ)
        ≤ ((2 * N + 1).choose k : ℝ) * (4 : ℝ) ^ k * (2 * (M : ℝ) + 1) := by
          exact_mod_cast hcard_nat
      _ ≤ (3 * (N : ℝ)) ^ k * (4 : ℝ) ^ k * (3 * (N : ℝ) ^ (1 / (q : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (choose_symmInterval_le_pow hN k) (by positivity))
            hM_real (by positivity) (by positivity)
      _ = 3 * (12 : ℝ) ^ k * ((N : ℝ) ^ (k : ℝ) * (N : ℝ) ^ (1 / (q : ℝ))) := by
          rw [mul_pow, Real.rpow_natCast, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow]; ring
      _ = 3 * (12 : ℝ) ^ k * (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - (1 - 1 / (q : ℝ))) := by
          rw [← Real.rpow_add hNpos]; congr 2; push_cast; ring

/-- Asymptotic multiplicative bound for any prime `q`: there exists `m'' > 0` such that for all
`N : ℕ`, the number of `k`-element subsets `D` of `mulBox N` containing no perfect `q`-th power yet
admitting disjoint `A₁, A₂ ⊆ D` with `|A₁| ≢ |A₂| (mod q)` and `∏_{a ∈ A₁} a = g ^ q * ∏_{b ∈ A₂} b`
for some nonzero `g : ℚ` is at most `m'' * (N ^ (N * k) / q ^ N)`. -/
theorem exists_pos_card_mulBox_noPerfectPow_ratioPow_le {q : ℕ} (hq : q.Prime) (k : ℕ) :
    ∃ m'' : ℝ, 0 < m'' ∧ ∀ N : ℕ,
      ((((mulBox N).powersetCard k).filter
        (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
          ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
            ∃ g : ℚ, g ≠ 0 ∧
              (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ)))).card : ℝ) ≤
        m'' * ((N : ℝ) ^ (N * k) / (q : ℝ) ^ N) := by
  cases k with
  | zero =>
    refine ⟨1, one_pos, fun N ↦ ?_⟩
    have h0 : ((mulBox N).powersetCard 0).filter
        (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
          ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
            ∃ g : ℚ, g ≠ 0 ∧
              (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ))) = ∅ := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, rfl⟩ _ ⟨A₁, hA₁, A₂, hA₂, _, hmod, _⟩
      rw [Finset.subset_empty.mp hA₁, Finset.subset_empty.mp hA₂] at hmod; exact hmod rfl
    rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
  | succ k =>
    refine ⟨2 * (8 : ℝ) ^ k * Real.exp ((q : ℝ) + (k : ℝ)), by positivity, fun N ↦ ?_⟩
    let radVal : Finset ℤ → Finset ℤ → ℕ := fun A₁ B' ↦
      radQ q ((∏ a ∈ A₁, a.natAbs) * (∏ b ∈ B', b.natAbs) ^ (q - 1))
    let fibers : ℕ → Finset ℤ := fun r₀ ↦
      (((Finset.univ : Finset Bool) ×ˢ
        Finset.univ.filter (fun e : Fin N → Fin (N + 1) ↦
          ∀ i : Fin N, (e i : ℕ) % q = r₀.factorization (Nat.nth Nat.Prime i))).image
        fun s_e ↦ mulBoxElem N s_e.1 s_e.2)
    let Target := ((mulBox N).powersetCard (k + 1)).filter
      (fun D ↦ (∀ d ∈ D, ¬ IsPerfectPow q d) ∧
        ∃ A₁ ⊆ D, ∃ A₂ ⊆ D, Disjoint A₁ A₂ ∧ ¬ (A₁.card ≡ A₂.card [MOD q]) ∧
          ∃ g : ℚ, g ≠ 0 ∧
            (∏ a ∈ A₁, ((a : ℤ) : ℚ)) = g ^ q * (∏ b ∈ A₂, ((b : ℤ) : ℚ)))
    rcases eq_or_ne N 0 with rfl | hN0
    · have hc : Target.card ≤ 2 ^ (k + 1) :=
        (Finset.card_filter_le _ _).trans <| by
          rw [Finset.card_powersetCard, card_mulBox]; simpa using Nat.choose_le_pow 2 (k + 1)
      have hcR : (Target.card : ℝ) ≤ 2 * (8 : ℝ) ^ k :=
        ((by exact_mod_cast hc : (Target.card : ℝ) ≤ (2 : ℝ) ^ (k + 1))).trans <| by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ zero_le_two (by norm_num) k) zero_le_two
      have hpos8 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ k := by positivity
      have hexp1 : (1 : ℝ) ≤ Real.exp ((q : ℝ) + (k : ℝ)) := Real.one_le_exp (by positivity)
      change (Target.card : ℝ) ≤ _
      simpa only [Nat.zero_mul, pow_zero, div_one, mul_one] using
        hcR.trans (le_mul_of_one_le_right hpos8 hexp1)
    · have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      let Cover : Finset (Finset ℤ) :=
        ((mulBox N).powersetCard k).biUnion fun E ↦
          (E.powerset ×ˢ E.powerset).biUnion fun p ↦
            (fibers (radVal p.1 p.2)).image fun x ↦ insert x E
      have hsub : Target ⊆ Cover := by
        intro D hD
        rcases Finset.mem_filter.mp hD with ⟨hDk, hnoPow, A₁₀, hA₁₀, A₂₀, hA₂₀, hdisj₀, hmod₀,
          g₀, hg₀, hrat₀⟩
        rcases Finset.mem_powersetCard.mp hDk with ⟨hDN, hDcard⟩
        have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd ↦
          ne_zero_of_not_isPerfectPow hq.ne_zero (hnoPow d hd)
        obtain ⟨A₁, hA₁D, A₂, hA₂D, hdisj, ⟨x, hxA₂⟩, g, hg, hrat⟩ :=
          exists_nonempty_second_of_ratioPow hA₁₀ hA₂₀ hdisj₀ hmod₀ hg₀ hrat₀
        have hxD : x ∈ D := hA₂D hxA₂
        let E : Finset ℤ := D.erase x
        have hrad := (radQ_erase_eq_of_prod_eq_pow_mul_prod hq.one_lt.le
          (fun a ha ↦ hD0 a (hA₁D ha)) (fun b hb ↦ hD0 b (hA₂D hb)) hxA₂ hg hrat).2
        rcases mem_mulBox_iff_exists.mp (hDN hxD) with ⟨s, e, hxe⟩
        have hx_fib : x ∈ fibers (radVal A₁ (A₂.erase x)) := by
          refine Finset.mem_image.mpr ⟨(s, e), Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩, hxe⟩
          have hfac := congrArg (fun n : ℕ ↦ n.factorization (Nat.nth Nat.Prime i)) hrad
          have hxfac : x.natAbs.factorization (Nat.nth Nat.Prime i) = (e i : ℕ) := by
            rw [← hxe, factorization_natAbs_mulBoxElem_nth]
          rw [factorization_radQ, hxfac] at hfac
          exact hfac
        have hA₁E : A₁ ⊆ E := fun a ha ↦ Finset.mem_erase.mpr
          ⟨fun hax ↦ Finset.disjoint_left.mp hdisj ha (hax ▸ hxA₂), hA₁D ha⟩
        refine Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset x D).trans hDN, by rw [Finset.card_erase_of_mem hxD, hDcard]; simp⟩,
          Finset.mem_biUnion.mpr ⟨(A₁, A₂.erase x), Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr hA₁E,
              Finset.mem_powerset.mpr (Finset.erase_subset_erase x hA₂D)⟩,
            Finset.mem_image.mpr ⟨x, hx_fib, Finset.insert_erase hxD⟩⟩⟩
      have hfib_le : ∀ r₀ : ℕ, (fibers r₀).card ≤ 2 * (N / q + 1) ^ N := fun r₀ ↦ by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
        exact Nat.mul_le_mul_left 2 (card_pi_modEq_le _)
      have hcard_nat : Target.card ≤
          (2 * (N + 1) ^ N).choose k * 4 ^ k * (2 * (N / q + 1) ^ N) := by
        calc Target.card ≤ Cover.card := Finset.card_le_card hsub
          _ ≤ ∑ E ∈ (mulBox N).powersetCard k,
                ((E.powerset ×ˢ E.powerset).biUnion fun p ↦
                  (fibers (radVal p.1 p.2)).image fun x ↦ insert x E).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _E ∈ (mulBox N).powersetCard k, 4 ^ k * (2 * (N / q + 1) ^ N) := by
              refine Finset.sum_le_sum fun E hE ↦ ?_
              have hEcard : E.card = k := (Finset.mem_powersetCard.mp hE).2
              refine Finset.card_biUnion_le.trans ?_
              have hinner : ∀ p ∈ E.powerset ×ˢ E.powerset,
                  ((fibers (radVal p.1 p.2)).image fun x ↦ insert x E).card ≤
                    2 * (N / q + 1) ^ N := fun p _ ↦
                Finset.card_image_le.trans (hfib_le _)
              refine (Finset.sum_le_card_nsmul _ _ _ hinner).trans ?_
              rw [smul_eq_mul, Finset.card_product, Finset.card_powerset, hEcard, ← mul_pow]
              norm_num
          _ = (2 * (N + 1) ^ N).choose k * 4 ^ k * (2 * (N / q + 1) ^ N) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, card_mulBox]; ring
      calc (Target.card : ℝ)
          ≤ ((2 * (N + 1) ^ N).choose k : ℝ) * (4 : ℝ) ^ k *
              (2 * ((N / q + 1 : ℕ) : ℝ) ^ N) := by exact_mod_cast hcard_nat
        _ ≤ ((2 : ℝ) ^ k * Real.exp k * (N : ℝ) ^ (N * k)) * (4 : ℝ) ^ k *
              (2 * (Real.exp q * ((N : ℝ) ^ N / (q : ℝ) ^ N))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (choose_mulBox_le_exp_pow hN k) (by positivity))
              (mul_le_mul_of_nonneg_left (nat_div_add_one_pow_le_exp_mul hq.pos hN) zero_le_two)
              (by positivity) (by positivity)
        _ = (2 * (8 : ℝ) ^ k * Real.exp ((q : ℝ) + (k : ℝ))) *
              ((N : ℝ) ^ (N * (k + 1)) / (q : ℝ) ^ N) := by
            rw [Real.exp_add, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, mul_add N k 1,
              mul_one, pow_add]
            ring

end Papers.arxiv_2308_13167
