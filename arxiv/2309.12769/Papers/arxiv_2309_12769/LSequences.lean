module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2309_12769.PeriodicBound
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Maximum-Order Complexity and Linear Complexity of Binary $\ell$-Sequences

This module formalizes the coset-orbit partition of $(\mathbb{Z}/q\mathbb{Z})^\times$, the exact
maximum-order complexity formula for binary $\ell$-sequences, feedback-with-carry shift register
(FCSR) witnesses, and the sharp linear complexity bound from `arXiv:2309.12769`.

## Main declarations
- `twoPowSubgroup`, `natCard_twoPowSubgroup`, `index_twoPowSubgroup`,
  `mem_orbitResidues_iff_mem_coset_twoPowSubgroup`, `two_le_minimalPeriodOf_of_isBinaryLSequence`,
  `minimalPeriodOf_eq_totient_of_isBinaryLSequence`,
  `orbitResidues_eq_coprime_filter_of_isBinaryLSequence`,
  `isBinaryLSequence_iff_orbitResidues_eq_coprime_filter`.
- `orderOf_two_eq_totient_of_dvd`, `isPrimePow_and_primitive_three_five_nine`,
  `eq_three_or_five_or_nine_of_prime_pow_primitive_two_pow_add_one`.
- `maxOrderComplexity_eq_of_isBinaryLSequence`,
  `maxOrderComplexity_eq_ceil_twoAdicComplexity_of_isBinaryLSequence`.
- `fcsrSeq_properties`, `isBinaryLSequence_fcsrSeq`, `table1_lSequence_examples`,
  `table2_nonLSequence_q51`, `table2_nonLSequence_q63`.
- `linearComplexity_le_half_connectionInt_of_isBinaryLSequence`,
  `linearComplexity_eq_half_connectionInt_of_safe_prime`, `exists_safe_prime_lSequence_sharp`.

## Source correspondence & errata
Subsections 4.1–4.2 (`main.tex` lines 579–731, Table 1 `\label{Tab-ell}`,
Table 2 `\label{Tab-non-ell}`) and Section 5 (`main.tex` lines 997–999). Source discrepancies: None.
All declarations are proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2309_12769

/-! ## Subgroup $\langle 2 \rangle \le (\mathbb{Z}/q\mathbb{Z})^\times$ and Cosets -/

private lemma neZero_of_odd {q : ℕ} (hq : Odd q) : NeZero q := ⟨by rcases hq with ⟨_, _⟩; omega⟩
private abbrev unitTwo (q : ℕ) (hq : Odd q) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat)
private lemma orderOf_unitTwo (q : ℕ) (hq : Odd q) :
    orderOf (unitTwo q hq) = orderOf (2 : ZMod q) := by
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
/-- The multiplicative subgroup $\langle 2 \rangle \le (\mathbb{Z}/q\mathbb{Z})^\times$ generated
by the unit `2` modulo an odd integer `q`. -/
def twoPowSubgroup (q : ℕ) (hq : Odd q) : Subgroup (ZMod q)ˣ :=
  Subgroup.zpowers
    (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat))
theorem twoPowSubgroup_def (q : ℕ) (hq : Odd q) :
    twoPowSubgroup q hq = Subgroup.zpowers
      (ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat)) :=
  Eq.refl _
/-- The cardinality of `twoPowSubgroup q hq` equals `orderOf (2 : ZMod q)`. -/
theorem natCard_twoPowSubgroup (q : ℕ) (hq : Odd q) :
    Nat.card (twoPowSubgroup q hq) = orderOf (2 : ZMod q) := by
  rw [twoPowSubgroup_def, Nat.card_zpowers, orderOf_unitTwo q hq]
/-- For odd `q`, the index of $\langle 2 \rangle$ in $(\mathbb{Z}/q\mathbb{Z})^\times$ equals
$\varphi(q) / \mathrm{ord}_q(2)$. -/
theorem index_twoPowSubgroup (q : ℕ) (hq : Odd q) :
    (twoPowSubgroup q hq).index = Nat.totient q / orderOf (2 : ZMod q) := by
  have := neZero_of_odd hq; have hmul := Subgroup.index_mul_card (twoPowSubgroup q hq)
  rw [natCard_twoPowSubgroup, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hmul
  have hpos : 0 < orderOf (2 : ZMod q) := by rw [← orderOf_unitTwo q hq]; exact orderOf_pos _
  exact Nat.eq_div_of_mul_eq_left hpos.ne' hmul
/-- For odd `q` and `A` coprime to `q`, `orbitResidues A q (orderOf (2 : ZMod q))` consists of the
canonical representatives of $A \langle 2 \rangle \subseteq (\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem mem_orbitResidues_iff_mem_coset_twoPowSubgroup {q A u : ℕ} (hq : Odd q)
    (hcop : Nat.Coprime A q) :
    u ∈ orbitResidues A q (orderOf (2 : ZMod q)) ↔ ∃ x ∈ twoPowSubgroup q hq,
      (((ZMod.unitOfCoprime A hcop * x : (ZMod q)ˣ) : ZMod q)).val = u := by
  have := neZero_of_odd hq; set g : (ZMod q)ˣ := ZMod.unitOfCoprime A hcop
  have hcast : ∀ n : ℕ, (((g * unitTwo q hq ^ n : (ZMod q)ˣ) : ZMod q)).val = (A * 2 ^ n) % q :=
    fun n ↦ by
      have hz : ((g * unitTwo q hq ^ n : (ZMod q)ˣ) : ZMod q) = ((A * 2 ^ n : ℕ) : ZMod q) := by
        simp [g]
      rw [hz, ZMod.val_natCast]
  rw [mem_orbitResidues_iff, twoPowSubgroup_def]
  refine ⟨fun ⟨n, _, h⟩ ↦
    ⟨unitTwo q hq ^ n, Subgroup.npow_mem_zpowers _ n, (hcast n).trans h⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩; rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hx
  rcases hx with ⟨n, hn, rfl⟩
  exact ⟨n, by rw [← orderOf_unitTwo q hq]; exact Finset.mem_range.mp hn, (hcast n).symm⟩
/-- Every binary $\ell$-sequence has minimal period at least `2`. -/
theorem two_le_minimalPeriodOf_of_isBinaryLSequence {s : ℕ → ZMod 2}
    (hs : IsBinaryLSequence s) : 2 ≤ minimalPeriodOf s := by
  obtain ⟨⟨T, hT_pos, hper⟩, ⟨p, r, hp, hodd_p, hr, hq_eq⟩, _⟩ := isBinaryLSequence_iff.mp hs
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hodd_p with ⟨k, hk⟩; omega
  have hq3 : 3 ≤ connectionInt s := hq_eq ▸ hp3.trans (Nat.le_self_pow (by omega) p)
  have hT₀_pos : 0 < minimalPeriodOf s := minimalPeriodOf_pos hT_pos hper
  by_contra hlt; have h1 : minimalPeriodOf s = 1 := by omega
  have := connectionInt_le_two_pow_sub_one (T := 1) le_rfl
    (h1 ▸ periodic_minimalPeriodOf hT_pos hper); omega
/-- The minimal period of a binary $\ell$-sequence equals $\varphi(\mathrm{connectionInt}\ s)$. -/
theorem minimalPeriodOf_eq_totient_of_isBinaryLSequence {s : ℕ → ZMod 2}
    (hs : IsBinaryLSequence s) : minimalPeriodOf s = Nat.totient (connectionInt s) := by
  rw [minimalPeriodOf_eq_orderOf_two (two_le_minimalPeriodOf_of_isBinaryLSequence hs),
    (isBinaryLSequence_iff.mp hs).2.2]
private lemma card_coprime_filter_eq_totient (q : ℕ) :
    ((Finset.range q).filter (fun u ↦ Nat.Coprime u q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]; congr 1; ext u; simp [Nat.coprime_comm]
/-- For a binary $\ell$-sequence `s` with minimal connection integer `q`, the coset orbit
`orbitResidues (connectionNum s) q (minimalPeriodOf s)` equals `{u < q | gcd(u, q) = 1}`. -/
theorem orbitResidues_eq_coprime_filter_of_isBinaryLSequence {s : ℕ → ZMod 2}
    (hs : IsBinaryLSequence s) :
    orbitResidues (connectionNum s) (connectionInt s) (minimalPeriodOf s) =
      (Finset.range (connectionInt s)).filter (fun u ↦ Nat.Coprime u (connectionInt s)) := by
  have hT₀ : 2 ≤ minimalPeriodOf s := two_le_minimalPeriodOf_of_isBinaryLSequence hs
  obtain ⟨⟨T, hT_pos, hper⟩, _, hprim⟩ := isBinaryLSequence_iff.mp hs
  have hper₀ : Function.Periodic s (minimalPeriodOf s) := periodic_minimalPeriodOf hT_pos hper
  set T₀ := minimalPeriodOf s; set q := connectionInt s; set A := connectionNum s
  obtain ⟨_, _, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀
  have hodd_q : Odd q := odd_connectionInt (by omega) hper₀
  have hcopA : Nat.Coprime A q := coprime_connectionNum_connectionInt (by omega) hper₀
  have hcop2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr hodd_q.not_two_dvd_nat
  have hord : T₀ = orderOf (2 : ZMod q) := minimalPeriodOf_eq_orderOf_two hT₀
  have hsub : orbitResidues A q T₀ ⊆ (Finset.range q).filter (fun u ↦ Nat.Coprime u q) := by
    intro u hu; obtain ⟨n, _, rfl⟩ := mem_orbitResidues_iff.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec q (A * 2 ^ n), Nat.gcd_comm]
    exact (hcopA.mul_left (hcop2.pow_left n)).gcd_eq_one
  have hinj : Set.InjOn (fun n ↦ (A * 2 ^ n) % q) (Finset.range T₀) := by
    intro i hi j hj heq; rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hz : (2 : ZMod q) ^ i = (2 : ZMod q) ^ j := by
      simpa using (ZMod.natCast_eq_natCast_iff (2 ^ i) (2 ^ j) q).mpr
        (Nat.ModEq.cancel_left_of_coprime hcopA.symm heq)
    have hfin : IsOfFinOrder (2 : ZMod q) := orderOf_pos_iff.mp (by omega)
    have hrem : i % T₀ = j % T₀ := hord ▸ hfin.pow_eq_pow_iff_modEq.mp hz
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hrem
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [orbitResidues_def, Finset.card_image_of_injOn hinj, Finset.card_range, hord, hprim,
    card_coprime_filter_eq_totient]
/-- A non-constant periodic binary sequence (`2 ≤ minimalPeriodOf s`) is a binary $\ell$-sequence
iff `orbitResidues (connectionNum s) q (minimalPeriodOf s)` equals `{u < q | gcd(u, q) = 1}`. -/
theorem isBinaryLSequence_iff_orbitResidues_eq_coprime_filter {s : ℕ → ZMod 2}
    (hT₀ : 2 ≤ minimalPeriodOf s) :
    IsBinaryLSequence s ↔ orbitResidues (connectionNum s) (connectionInt s) (minimalPeriodOf s) =
      (Finset.range (connectionInt s)).filter (fun u ↦ Nat.Coprime u (connectionInt s)) := by
  refine ⟨orbitResidues_eq_coprime_filter_of_isBinaryLSequence, fun horb ↦ ?_⟩
  have hne : ({T : ℕ | 0 < T ∧ Function.Periodic s T}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [minimalPeriodOf_def, h, Nat.sInf_empty] at hT₀; omega
  have hper₀ : Function.Periodic s (minimalPeriodOf s) := by
    rw [minimalPeriodOf_def]; exact (Nat.sInf_mem hne).2
  set T₀ := minimalPeriodOf s; set q := connectionInt s
  obtain ⟨_, _, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀
  have : NeZero q := ⟨by omega⟩; have hodd_q : Odd q := odd_connectionInt (by omega) hper₀
  have hord : T₀ = orderOf (2 : ZMod q) := minimalPeriodOf_eq_orderOf_two hT₀
  have htot_le : q.totient ≤ T₀ := by
    rw [← card_coprime_filter_eq_totient q, ← horb, orbitResidues_def]
    exact Finset.card_image_le.trans (by simp)
  have hprim : orderOf (2 : ZMod q) = q.totient := le_antisymm
    (by rw [← orderOf_unitTwo q hodd_q, ← ZMod.card_units_eq_totient]; exact orderOf_le_card_univ)
    (hord ▸ htot_le)
  have hcyc : IsCyclic (ZMod q)ˣ := isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨unitTwo q hodd_q,
    by rw [orderOf_unitTwo, hprim, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]⟩
  obtain ⟨p, r, hp, hodd_p, hq_eq⟩ := (ZMod.isCyclic_units_iff_of_odd hodd_q).mp hcyc
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, pow_zero] at hq_eq; omega
  exact isBinaryLSequence_iff.mpr ⟨⟨T₀, by omega, hper₀⟩, ⟨p, r, hp, hodd_p, hr1, hq_eq⟩, hprim⟩

/-! ## Odd Prime Powers $q = p^r = 2^k + 1$ with Primitive Root $2$ -/

private lemma zpowers_unitTwo_eq_top {q : ℕ} (hq : Odd q)
    (hprim : orderOf (2 : ZMod q) = q.totient) : Subgroup.zpowers (unitTwo q hq) = ⊤ := by
  have := neZero_of_odd hq; exact (Subgroup.card_eq_iff_eq_top _).mp (by
    rw [Nat.card_zpowers, orderOf_unitTwo, hprim, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient])
private lemma two_pow_half_totient_eq_neg_one {d : ℕ} (hd3 : 3 ≤ d) (hodd : Odd d)
    (hprim : orderOf (2 : ZMod d) = d.totient) : (2 : ZMod d) ^ (d.totient / 2) = -1 := by
  have : NeZero d := ⟨by omega⟩; set u := unitTwo d hodd; set m := d.totient / 2
  have hmem : (-1 : (ZMod d)ˣ) ∈ Subgroup.zpowers u :=
    zpowers_unitTwo_eq_top hodd hprim ▸ Subgroup.mem_top (-1)
  rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
  rcases hmem with ⟨r, hr_mem, hur⟩
  have h2m : orderOf u = 2 * m := by
    rw [orderOf_unitTwo, hprim]; rcases Nat.totient_even (by omega : 2 < d) with ⟨t, ht⟩; omega
  have hr_lt : r < 2 * m := h2m ▸ Finset.mem_range.mp hr_mem
  have hr_sq : u ^ (2 * r) = 1 := by rw [mul_comm, pow_mul, hur, neg_one_sq]
  rcases (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp
      (h2m ▸ orderOf_dvd_of_pow_eq_one hr_sq) with ⟨c, rfl⟩
  have hr_ne0 : m * c ≠ 0 := fun hr0 ↦ by
    rw [hr0, pow_zero] at hur
    have h20 : (2 : ZMod d) = 0 := by
      simpa [one_add_one_eq_two] using congr_arg (fun x : (ZMod d)ˣ ↦ (x : ZMod d) + 1) hur
    have hd2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using h20))
    omega
  have hc1 : c = 1 := by
    by_contra hne; rcases (show c = 0 ∨ 2 ≤ c by omega) with rfl | _
    · exact hr_ne0 (Nat.mul_zero m)
    · have : 2 * m ≤ m * c := by nlinarith
      omega
  rw [hc1, mul_one] at hur
  simpa [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using congr_arg Units.val hur
/-- If `2` is a primitive root modulo an odd integer `q` and `d ∣ q`, then `2` is also a primitive
root modulo `d`. -/
theorem orderOf_two_eq_totient_of_dvd {q d : ℕ} (hq : Odd q)
    (hprim : orderOf (2 : ZMod q) = q.totient) (hd : d ∣ q) :
    orderOf (2 : ZMod d) = d.totient := by
  have hodd_d : Odd d := hq.of_dvd_nat hd; have := neZero_of_odd hq; have := neZero_of_odd hodd_d
  have hmap_u : ZMod.unitsMap hd (unitTwo q hq) = unitTwo d hodd_d := by
    ext; rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.coe_unitOfCoprime,
      ZMod.coe_unitOfCoprime, Nat.cast_ofNat, map_ofNat, Nat.cast_ofNat]
  have htop_d : Subgroup.zpowers (unitTwo d hodd_d) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := ZMod.unitsMap_surjective hd y
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (zpowers_unitTwo_eq_top hq hprim ▸ Subgroup.mem_top x)
    rw [map_zpow, hmap_u]; exact Subgroup.zpow_mem_zpowers _ k
  have hcard : Nat.card (Subgroup.zpowers (unitTwo d hodd_d)) = Nat.card (ZMod d)ˣ :=
    htop_d ▸ Subgroup.card_top
  rwa [Nat.card_zpowers, orderOf_unitTwo, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    at hcard
/-- If $q = p^r$ ($r \ge 1$) is a power of an odd prime $p$, $2$ is a primitive root modulo $q$,
and $q = 2^k + 1$ for some $k \ge 1$, then $q \in \{3, 5, 9\}$. -/
theorem eq_three_or_five_or_nine_of_prime_pow_primitive_two_pow_add_one
    {q p r k : ℕ} (hp : Nat.Prime p) (hodd : Odd p) (hr : 1 ≤ r) (hq : q = p ^ r)
    (hprim : orderOf (2 : ZMod q) = Nat.totient q) (hk : 1 ≤ k) (hqk : q = 2 ^ k + 1) :
    q = 3 ∨ q = 5 ∨ q = 9 := by
  by_cases hk3 : k ≤ 3
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> simp [hqk]
  exfalso
  have hq17 : 17 ≤ q := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ k); omega
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hodd with ⟨t, ht⟩; omega
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [pow_one] at hq; rw [hq] at hprim hqk hq17; have : Fact p.Prime := ⟨hp⟩
    have hp8 : p % 8 = 1 := by
      have : 8 ∣ 2 ^ k := by
        rw [show k = 3 + (k - 3) by omega, Nat.pow_add]; exact dvd_mul_right 8 _
      omega
    obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl hp8)
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hx
      have hp2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hx))
      omega
    have hpow_half : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      have heven : 2 * ((p - 1) / 2) = p - 1 := by rcases hodd with ⟨t, ht⟩; omega
      rw [hx, ← sq, ← pow_mul, heven]; exact ZMod.pow_card_sub_one_eq_one hx0
    have hle_ord := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow_half)
    rw [hprim, Nat.totient_prime hp] at hle_ord; omega
  · have hodd_q : Odd q := hq ▸ hodd.pow; rcases hodd with ⟨t, hpt⟩
    have h2k_sq : (2 : ZMod q) ^ (2 * k) = 1 := by
      have hz : ((2 ^ k + 1 : ℕ) : ZMod q) = 0 := by rw [← hqk, ZMod.natCast_self]
      push_cast at hz; rw [mul_comm, pow_mul, eq_neg_of_add_eq_zero_left hz, neg_one_sq]
    set m := p ^ (r - 2) * t; set M := m * p
    have htot_2M : q.totient = 2 * M := by
      rw [hq, Nat.totient_prime_pow hp (by omega), show p - 1 = 2 * t by omega,
        show p ^ (r - 1) = p ^ (r - 2) * p by
          conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]]
      dsimp [M, m]; ring
    rcases (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp
        (htot_2M ▸ hprim ▸ orderOf_dvd_of_pow_eq_one h2k_sq) with ⟨c, hkc⟩
    have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 ↦ by rw [hc0, mul_zero] at hkc; omega
    set d := p ^ (r - 1)
    have hd_neg1 := two_pow_half_totient_eq_neg_one (d := d)
      (hp3.trans (Nat.le_self_pow (by omega) p)) (show Odd p from ⟨t, hpt⟩).pow
      (orderOf_two_eq_totient_of_dvd hodd_q hprim (hq ▸ pow_dvd_pow p (by omega)))
    have hd_tot_half : d.totient / 2 = m := by
      dsimp [d, m]; rw [Nat.totient_prime_pow hp (by omega), show r - 1 - 1 = r - 2 by omega,
        show p - 1 = 2 * t by omega, show p ^ (r - 2) * (2 * t) = 2 * (p ^ (r - 2) * t) by ring,
        Nat.mul_div_right _ (by omega)]
    rw [hd_tot_half] at hd_neg1
    rcases (ZMod.natCast_eq_zero_iff (2 ^ m + 1) d).mp
        (by push_cast; rw [hd_neg1, neg_add_cancel]) with ⟨w, hw⟩
    have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero fun hw0 ↦ by
      rw [hw0, mul_zero] at hw; exact Nat.succ_ne_zero _ hw
    have h2k_pow : 2 ^ k = (2 ^ m) ^ (p * c) := by
      rw [hkc, show M * c = m * (p * c) by ring, pow_mul]
    have hpc3 : 3 ≤ p * c := by nlinarith
    rcases eq_or_lt_of_le (show 2 ≤ r by omega) with rfl | hr3
    · have ht2 : 2 ≤ t := by
        by_contra hlt2; have : p ^ 2 ≤ 9 := by nlinarith
        omega
      have h2m_ge : 2 * t ≤ 2 ^ m := by
        have : p ≤ d * w := by simpa [d] using Nat.le_mul_of_pos_right p hw_pos
        omega
      have hpow_ge : (2 * t) ^ 3 ≤ 2 ^ k := h2k_pow ▸ (Nat.pow_le_pow_left h2m_ge 3).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by omega)) hpc3)
      have : 2 * t ^ 2 ≤ t ^ 3 := by nlinarith
      have : p ^ 2 < (2 * t) ^ 3 + 1 := by rw [hpt]; nlinarith
      omega
    · have hd_ge : 3 * p ^ (r - 2) ≤ d := by
        dsimp [d]; rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_right _ hp3
      have h2m_gt : p ^ (r - 2) + 1 ≤ 2 ^ m := by
        have := Nat.one_le_pow (r - 2) p (by omega)
        have := hd_ge.trans (Nat.le_mul_of_pos_right d hw_pos); omega
      have hpow_gt : p ^ r < 2 ^ k := by
        rw [h2k_pow]
        calc
          p ^ r ≤ p ^ (3 * (r - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = (p ^ (r - 2)) ^ 3 := by rw [mul_comm 3 (r - 2), pow_mul]
          _ < (p ^ (r - 2) + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by omega)
          _ ≤ (2 ^ m) ^ (p * c) := (Nat.pow_le_pow_left h2m_gt 3).trans
            (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by omega)) hpc3)
      omega
private lemma orderOf_two_zmod_eq {q n : ℕ} (hn : 0 < n)
    (h : (2 : ZMod q) ^ n = 1 ∧ ∀ m ∈ Finset.Ioo 0 n, (2 : ZMod q) ^ m ≠ 1) :
    orderOf (2 : ZMod q) = n :=
  (orderOf_eq_iff hn).mpr ⟨h.1, fun m hmn hm0 ↦ h.2 m (Finset.mem_Ioo.mpr ⟨hm0, hmn⟩)⟩
/-- Converse verification: each $q \in \{3, 5, 9\}$ is a positive power of an odd prime of the
form $2^k + 1$ ($k \in \{1, 2, 3\}$) for which $2$ is a primitive root modulo $q$. -/
theorem isPrimePow_and_primitive_three_five_nine :
    (3 = 3 ^ 1 ∧ 3 = 2 ^ 1 + 1 ∧ orderOf (2 : ZMod 3) = Nat.totient 3) ∧
      (5 = 5 ^ 1 ∧ 5 = 2 ^ 2 + 1 ∧ orderOf (2 : ZMod 5) = Nat.totient 5) ∧
      (9 = 3 ^ 2 ∧ 9 = 2 ^ 3 + 1 ∧ orderOf (2 : ZMod 9) = Nat.totient 9) :=
  ⟨⟨rfl, rfl, orderOf_two_zmod_eq (by decide) (by decide)⟩,
    ⟨rfl, rfl, orderOf_two_zmod_eq (by decide) (by decide)⟩,
    ⟨rfl, rfl, orderOf_two_zmod_eq (by decide) (by decide)⟩⟩

/-! ## Exact Maximum-Order Complexity of Binary $\ell$-Sequences -/

private lemma floor_logb_two_eq {q k : ℕ} (hq : 0 < q) (h1 : 2 ^ k ≤ q) (h2 : q < 2 ^ (k + 1)) :
    ⌊Real.logb 2 (q : ℝ)⌋ = (k : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨(Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr ?_,
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr ?_⟩
  · rw [Real.rpow_natCast]; exact_mod_cast h1
  · rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast h2
private lemma ceil_logb_two_eq {q k : ℕ} (hq : 0 < q) (hk : 1 ≤ k) (h1 : 2 ^ (k - 1) < q)
    (h2 : q ≤ 2 ^ k) : ⌈Real.logb 2 (q : ℝ)⌉ = (k : ℤ) := by
  rw [Int.ceil_eq_iff, Int.cast_natCast,
    show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk, Nat.cast_one]]
  refine ⟨(Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr ?_,
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr ?_⟩ <;>
    (rw [Real.rpow_natCast]; exact_mod_cast ‹_›)
private lemma isLeast_mod_two_pow_sep_of_finset (S : Finset ℕ) (N : ℕ)
    (hN : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u % 2 ^ N ≠ v % 2 ^ N)
    (hlt : ∀ k ∈ Finset.range N, ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u % 2 ^ k ≠ v % 2 ^ k) :
    IsLeast {k : ℕ | ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u % 2 ^ k ≠ v % 2 ^ k} N :=
  ⟨hN, fun k hk ↦ by by_contra h; exact hlt k (Finset.mem_range.mpr (by omega)) hk⟩
/-- For any binary $\ell$-sequence `s` with minimal connection integer `q = connectionInt s`, the
maximum-order complexity equals $\lfloor \log_2(q) \rfloor$ if $q \in \{3, 5, 9\}$ and
$\lceil \log_2(q) \rceil$ otherwise. -/
theorem maxOrderComplexity_eq_of_isBinaryLSequence {s : ℕ → ZMod 2} (hs : IsBinaryLSequence s) :
    (maxOrderComplexity s : ℤ) =
      if connectionInt s ∈ ({3, 5, 9} : Finset ℕ) then ⌊Real.logb 2 (connectionInt s : ℝ)⌋
      else ⌈Real.logb 2 (connectionInt s : ℝ)⌉ := by
  have hT₀ : 2 ≤ minimalPeriodOf s := two_le_minimalPeriodOf_of_isBinaryLSequence hs
  have horb := orbitResidues_eq_coprime_filter_of_isBinaryLSequence hs
  let S (d : ℕ) := (Finset.range d).filter (fun u ↦ Nat.Coprime u d)
  have hchar : ∀ N : ℕ, maxOrderComplexity s = N ↔
      IsLeast {k : ℕ | ∀ u ∈ S (connectionInt s), ∀ v ∈ S (connectionInt s),
        u ≠ v → u % 2 ^ k ≠ v % 2 ^ k} N := fun N ↦ by
    rw [maxOrderComplexity_eq_iff_least_orbitResidues_connection s hT₀ N, horb]
  split_ifs with hmem
  · rcases (by simpa using hmem : connectionInt s = 3 ∨ connectionInt s = 5 ∨
      connectionInt s = 9) with hq | hq | hq
    · rw [(hchar 1).mpr (hq ▸ isLeast_mod_two_pow_sep_of_finset _ 1 (by decide) (by decide)), hq,
        floor_logb_two_eq (k := 1) (by omega) (by omega) (by omega)]
    · rw [(hchar 2).mpr (hq ▸ isLeast_mod_two_pow_sep_of_finset _ 2 (by decide) (by decide)), hq,
        floor_logb_two_eq (k := 2) (by omega) (by omega) (by omega)]
    · rw [(hchar 3).mpr (hq ▸ isLeast_mod_two_pow_sep_of_finset _ 3 (by decide) (by decide)), hq,
        floor_logb_two_eq (k := 3) (by omega) (by omega) (by omega)]
  · obtain ⟨_, ⟨p, r, hp, hodd_p, hr, hq_eq⟩, hprim⟩ := isBinaryLSequence_iff.mp hs
    obtain ⟨_, _, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀
    set q := connectionInt s; set m := Nat.clog 2 q
    have hodd_q : Odd q := by rw [show q = p ^ r from hq_eq]; exact hodd_p.pow
    have hne : q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 9 :=
      ⟨fun h ↦ hmem (by simp [h]), fun h ↦ hmem (by simp [h]), fun h ↦ hmem (by simp [h])⟩
    have hq7 : 7 ≤ q := by rcases hodd_q with ⟨_, _⟩; omega
    have hm3 : 3 ≤ m := Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega))
    have hlow : 2 ^ (m - 1) < q := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have hhigh_le : q ≤ 2 ^ m := Nat.le_pow_clog (by omega) q
    rw [ceil_logb_two_eq (by omega) (by omega) hlow hhigh_le, Nat.cast_inj, hchar m]
    have hq_ne_pow1 : q ≠ 2 ^ (m - 1) + 1 := fun hqk ↦ by
      have := eq_three_or_five_or_nine_of_prime_pow_primitive_two_pow_add_one
        hp hodd_p hr hq_eq hprim (by omega) hqk
      omega
    have hq_ge : 2 ^ (m - 1) + 3 ≤ q := by
      have : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
        rw [show m - 1 = 1 + (m - 2) by omega, Nat.pow_add, pow_one]
      rcases hodd_q with ⟨a, ha⟩; omega
    refine ⟨fun u hu v hv huv ↦ ?_, fun k hk ↦ ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hu hv
      rwa [Nat.mod_eq_of_lt (hu.1.trans_le hhigh_le), Nat.mod_eq_of_lt (hv.1.trans_le hhigh_le)]
    · by_contra hlt; rcases pow_dvd_pow 2 (show k ≤ m - 1 by omega) with ⟨t, ht⟩
      have hpow_ge4 : 4 ≤ 2 ^ (m - 1) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ m - 1 by omega)
      have hpair : ∀ a ≤ 2, Nat.Coprime a q → ¬ (p ∣ a + 2 ^ (m - 1)) → False :=
        fun a ha hca hnd ↦ hk a (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hca⟩)
          (a + 2 ^ (m - 1)) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
            rw [show q = p ^ r from hq_eq]
            exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right r⟩)
          (by omega) (by rw [ht, Nat.add_mul_mod_self_left])
      by_cases hp_dvd : p ∣ 1 + 2 ^ (m - 1)
      · refine hpair 2 le_rfl (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_q.not_two_dvd_nat)
          fun hd2 ↦ hp.not_dvd_one ?_
        have hd1 := Nat.dvd_sub hd2 hp_dvd
        rwa [show (2 + 2 ^ (m - 1)) - (1 + 2 ^ (m - 1)) = 1 by omega] at hd1
      · exact hpair 1 (by omega) (Nat.coprime_one_left q) hp_dvd
/-- Sharpness of $M(\mathcal{S}) \le \lceil \Phi_2(\mathcal{S}) \rceil$: every binary
$\ell$-sequence with minimal connection integer $q \notin \{3, 5, 9\}$ achieves equality. -/
theorem maxOrderComplexity_eq_ceil_twoAdicComplexity_of_isBinaryLSequence {s : ℕ → ZMod 2}
    (hs : IsBinaryLSequence s) (hq : connectionInt s ∉ ({3, 5, 9} : Finset ℕ)) :
    (maxOrderComplexity s : ℤ) = ⌈twoAdicComplexity s⌉ := by
  rw [maxOrderComplexity_eq_of_isBinaryLSequence hs, ite_eq_right_iff.mpr fun h ↦ absurd h hq,
    twoAdicComplexity_def]

/-! ## FCSR Sequence Realization and Concrete Witnesses -/

private lemma zmod_two_mul_inv {q : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) :
    (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd, ZMod.val_ofNat, Nat.mod_eq_of_lt hq3,
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).gcd_eq_one, Nat.cast_one]
private lemma fcsr_state_step {A q : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) (hAq : A < q) (N : ℕ) :
    2 ^ N * ((A : ZMod q) * ((2 : ZMod q)⁻¹) ^ N).val =
      A + q * prefixDyadicSum (fcsrSeq A q) N := by
  have : NeZero q := ⟨by omega⟩; have h2_inv := zmod_two_mul_inv hq3 hodd
  set u : ℕ → ℕ := fun n ↦ ((A : ZMod q) * ((2 : ZMod q)⁻¹) ^ n).val
  have hu_lt : ∀ n : ℕ, u n < q := fun _ ↦ ZMod.val_lt _
  have hu0 : u 0 = A := by
    dsimp [u]; rw [pow_zero, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hAq]
  have hstep : ∀ n : ℕ, 2 * u (n + 1) = u n + q * (fcsrSeq A q n).val := fun n ↦ by
    have hzmod : ((2 * u (n + 1) : ℕ) : ZMod q) = (u n : ZMod q) := by
      push_cast; dsimp [u]; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pow_succ',
        show (2 : ZMod q) * ((A : ZMod q) * ((2 : ZMod q)⁻¹ * ((2 : ZMod q)⁻¹) ^ n)) =
          (A : ZMod q) * ((2 : ZMod q) * (2 : ZMod q)⁻¹) * ((2 : ZMod q)⁻¹) ^ n by ring,
        h2_inv, mul_one]
    have hmod_eq : (2 * u (n + 1)) % q = u n := by
      have hv := congr_arg ZMod.val hzmod
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hu_lt n)] at hv
    have hs_val : (fcsrSeq A q n).val = u n % 2 := by rw [fcsrSeq_apply, ZMod.val_natCast]
    obtain ⟨c, hc_def⟩ : ∃ c, (2 * u (n + 1)) / q = c := ⟨_, rfl⟩
    have hc_lt : c < 2 := hc_def ▸ Nat.div_lt_of_lt_mul (by have := hu_lt (n + 1); omega)
    have hdiv_mod : q * c + (2 * u (n + 1)) % q = 2 * u (n + 1) :=
      hc_def ▸ Nat.div_add_mod (2 * u (n + 1)) q
    rcases (show c = 0 ∨ c = 1 by omega) with hc0 | hc1
    · rw [hc0, mul_zero, zero_add, hmod_eq] at hdiv_mod
      rw [hs_val, show u n % 2 = 0 by omega, mul_zero, add_zero, hdiv_mod]
    · rw [hc1, mul_one, hmod_eq] at hdiv_mod
      rw [hs_val, show u n % 2 = 1 by rcases hodd with ⟨k, hk⟩; omega, mul_one]; omega
  induction N with
  | zero => change 2 ^ 0 * u 0 = A + q * prefixDyadicSum (fcsrSeq A q) 0; simp [hu0]
  | succ N ih =>
    change 2 ^ N * u N = _ at ih; change 2 ^ (N + 1) * u (N + 1) = _
    rw [pow_succ, mul_assoc, hstep N, mul_add, ← mul_assoc, ih, prefixDyadicSum_succ]; ring
/-- Fundamental parameters of `fcsrSeq A q`: for odd `q ≥ 3` and `A < q` with `gcd(A, q) = 1`,
`fcsrSeq A q` has minimal period `orderOf (2 : ZMod q)`, minimal connection integer `q`, and
connection numerator `A`. -/
theorem fcsrSeq_properties {A q : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) (hAq : A < q)
    (hcop : Nat.Coprime A q) :
    Function.Periodic (fcsrSeq A q) (orderOf (2 : ZMod q)) ∧
      minimalPeriodOf (fcsrSeq A q) = orderOf (2 : ZMod q) ∧
      connectionInt (fcsrSeq A q) = q ∧ connectionNum (fcsrSeq A q) = A := by
  have : NeZero q := ⟨by omega⟩; set T := orderOf (2 : ZMod q)
  have hT_pos : 0 < T := by dsimp [T]; rw [← orderOf_unitTwo q hodd]; exact orderOf_pos _
  have hinv_pow_T : ((2 : ZMod q)⁻¹) ^ T = 1 := by
    have hmul : (2 : ZMod q) ^ T * ((2 : ZMod q)⁻¹) ^ T = 1 := by
      rw [← mul_pow, zmod_two_mul_inv hq3 hodd, one_pow]
    rwa [pow_orderOf_eq_one, one_mul] at hmul
  have hper : Function.Periodic (fcsrSeq A q) T := fun n ↦ by
    simp only [fcsrSeq_apply, pow_add, hinv_pow_T, mul_one]
  have hstateT := fcsr_state_step hq3 hodd hAq T
  rw [hinv_pow_T, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hAq] at hstateT
  have h1T : 1 ≤ 2 ^ T := Nat.one_le_pow _ 2 (by omega)
  have hcross : q * prefixDyadicSum (fcsrSeq A q) T = A * (2 ^ T - 1) := by
    have : (2 ^ T - 1) * A + A = 2 ^ T * A := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left A h1T)]
    nlinarith
  rcases (ZMod.natCast_eq_zero_iff (2 ^ T - 1) q).mp (by
      rw [Nat.cast_sub h1T, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_orderOf_eq_one,
        sub_self]) with ⟨d, hd⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hT_pos; rw [hd0, mul_zero] at hd; omega
  have hsum_eq : prefixDyadicSum (fcsrSeq A q) T = A * d :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by rw [hcross, hd]; ring)
  have hgcd_eq : Nat.gcd (2 ^ T - 1) (prefixDyadicSum (fcsrSeq A q) T) = d := by
    rw [hd, hsum_eq, mul_comm q d, mul_comm A d, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
  have hq_conn : connectionInt (fcsrSeq A q) = q := by
    rw [connectionInt_eq_of_periodic hT_pos hper, hgcd_eq, hd, Nat.mul_div_cancel _ hd_pos]
  have hA_conn : connectionNum (fcsrSeq A q) = A := by
    rw [connectionNum_eq_of_periodic hT_pos hper, hgcd_eq, hsum_eq, Nat.mul_div_cancel _ hd_pos]
  have hT₀_ge2 : 2 ≤ minimalPeriodOf (fcsrSeq A q) := by
    have := minimalPeriodOf_pos hT_pos hper; by_contra hlt2
    have h1 : minimalPeriodOf (fcsrSeq A q) = 1 := by omega
    have := connectionInt_le_two_pow_sub_one (T := 1) le_rfl
      (h1 ▸ periodic_minimalPeriodOf hT_pos hper); omega
  exact ⟨hper, (minimalPeriodOf_eq_orderOf_two hT₀_ge2).trans (by rw [hq_conn]), hq_conn, hA_conn⟩
/-- Whenever `q = p^r` (`r ≥ 1`) is a power of an odd prime `p`, `2` is primitive modulo `q`, and
`A < q` with `gcd(A, q) = 1`, `fcsrSeq A q` is a binary $\ell$-sequence. -/
theorem isBinaryLSequence_fcsrSeq {A q p r : ℕ} (hp : Nat.Prime p) (hodd : Odd p) (hr : 1 ≤ r)
    (hq : q = p ^ r) (hprim : orderOf (2 : ZMod q) = q.totient) (hAq : A < q)
    (hcop : Nat.Coprime A q) : IsBinaryLSequence (fcsrSeq A q) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hodd with ⟨k, hk⟩; omega
  have hq3 : 3 ≤ q := hq ▸ hp3.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨hper, _, hq_conn, _⟩ := fcsrSeq_properties hq3 (hq ▸ hodd.pow) hAq hcop
  have hpos : 0 < orderOf (2 : ZMod q) := hprim ▸ Nat.totient_pos.mpr (by omega)
  exact isBinaryLSequence_iff.mpr ⟨⟨orderOf (2 : ZMod q), hpos, hper⟩,
    ⟨p, r, hp, hodd, hr, hq_conn.trans hq⟩, by rw [hq_conn, hprim]⟩
private abbrev orbImg (A q T : ℕ) : Finset ℕ := (Finset.range T).image (fun n ↦ (A * 2 ^ n) % q)
private abbrev fcsrSpec (A q T M : ℕ) : Prop :=
  3 ≤ q ∧ q % 2 = 1 ∧ A < q ∧ Nat.Coprime A q ∧ 2 ≤ T ∧
    ((2 : ZMod q) ^ T = 1 ∧ ∀ m ∈ Finset.Ioo 0 T, (2 : ZMod q) ^ m ≠ 1) ∧
    (∀ u ∈ orbImg A q T, ∀ v ∈ orbImg A q T, u ≠ v → u % 2 ^ M ≠ v % 2 ^ M) ∧
    (∀ k ∈ Finset.range M, ¬ ∀ u ∈ orbImg A q T, ∀ v ∈ orbImg A q T,
      u ≠ v → u % 2 ^ k ≠ v % 2 ^ k)
private lemma fcsrSeq_witness {A q T M : ℕ} (h : fcsrSpec A q T M) :
    connectionInt (fcsrSeq A q) = q ∧ minimalPeriodOf (fcsrSeq A q) = T ∧
      maxOrderComplexity (fcsrSeq A q) = M := by
  obtain ⟨hq3, hq2, hAq, hcop, hT2, hord, hsep, hlt⟩ := h
  obtain ⟨_, hT_eq, hq_eq, hA_eq⟩ := fcsrSeq_properties hq3 (Nat.odd_iff.mpr hq2) hAq hcop
  have hT₀ : minimalPeriodOf (fcsrSeq A q) = T :=
    hT_eq.trans (orderOf_two_zmod_eq (by omega) hord)
  refine ⟨hq_eq, hT₀, ?_⟩
  rw [maxOrderComplexity_eq_iff_least_orbitResidues_connection _ (by omega), hA_eq, hq_eq, hT₀,
    orbitResidues_def]
  exact isLeast_mod_two_pow_sep_of_finset _ M hsep hlt
private lemma lSeq_witness (p r : ℕ) {q T M : ℕ}
    (h : Nat.Prime p ∧ p % 2 = 1 ∧ 1 ≤ r ∧ q = p ^ r ∧ q.totient = T ∧ fcsrSpec 1 q T M) :
    IsBinaryLSequence (fcsrSeq 1 q) ∧ connectionInt (fcsrSeq 1 q) = q ∧
      minimalPeriodOf (fcsrSeq 1 q) = T ∧ maxOrderComplexity (fcsrSeq 1 q) = M := by
  obtain ⟨hp, hp2, hr, hq, htot, hw⟩ := h
  have ho := orderOf_two_zmod_eq (by have := hw.2.2.2.2.1; omega) hw.2.2.2.2.2.1
  exact ⟨isBinaryLSequence_fcsrSeq hp (Nat.odd_iff.mpr hp2) hr hq (ho.trans htot.symm) hw.2.2.1
    hw.2.2.2.1, fcsrSeq_witness hw⟩
/-- Concrete binary $\ell$-sequence witnesses for $q \in \{3, 5, 9, 19, 27\}$, achieving
maximum-order complexities $1, 2, 3, 5, 5$ respectively. -/
theorem table1_lSequence_examples :
    (IsBinaryLSequence (fcsrSeq 1 3) ∧ connectionInt (fcsrSeq 1 3) = 3 ∧
      minimalPeriodOf (fcsrSeq 1 3) = 2 ∧ maxOrderComplexity (fcsrSeq 1 3) = 1) ∧
    (IsBinaryLSequence (fcsrSeq 1 5) ∧ connectionInt (fcsrSeq 1 5) = 5 ∧
      minimalPeriodOf (fcsrSeq 1 5) = 4 ∧ maxOrderComplexity (fcsrSeq 1 5) = 2) ∧
    (IsBinaryLSequence (fcsrSeq 1 9) ∧ connectionInt (fcsrSeq 1 9) = 9 ∧
      minimalPeriodOf (fcsrSeq 1 9) = 6 ∧ maxOrderComplexity (fcsrSeq 1 9) = 3) ∧
    (IsBinaryLSequence (fcsrSeq 1 19) ∧ connectionInt (fcsrSeq 1 19) = 19 ∧
      minimalPeriodOf (fcsrSeq 1 19) = 18 ∧ maxOrderComplexity (fcsrSeq 1 19) = 5) ∧
    (IsBinaryLSequence (fcsrSeq 1 27) ∧ connectionInt (fcsrSeq 1 27) = 27 ∧
      minimalPeriodOf (fcsrSeq 1 27) = 18 ∧ maxOrderComplexity (fcsrSeq 1 27) = 5) :=
  ⟨lSeq_witness 3 1 (by decide), lSeq_witness 5 1 (by decide), lSeq_witness 3 2 (by decide),
    lSeq_witness 19 1 (by decide), lSeq_witness 3 3 (by decide)⟩
/-- Non-$\ell$-sequence FCSR witnesses for $q = 51$ ($T = \mathrm{ord}_{51}(2) = 8 \ne 32$):
varying $A \in \{5, 1\}$ yields distinct maximum-order complexities $\{4, 5\}$. -/
theorem table2_nonLSequence_q51 :
    (connectionInt (fcsrSeq 5 51) = 51 ∧ minimalPeriodOf (fcsrSeq 5 51) = 8 ∧
      maxOrderComplexity (fcsrSeq 5 51) = 4) ∧
    (connectionInt (fcsrSeq 1 51) = 51 ∧ minimalPeriodOf (fcsrSeq 1 51) = 8 ∧
      maxOrderComplexity (fcsrSeq 1 51) = 5) :=
  ⟨fcsrSeq_witness (by decide), fcsrSeq_witness (by decide)⟩
/-- Non-$\ell$-sequence FCSR witnesses for $q = 63$ ($T = \mathrm{ord}_{63}(2) = 6 \ne 36$):
varying $A \in \{11, 5, 1\}$ realizes all three maximum-order complexities $\{3, 4, 5\}$. -/
theorem table2_nonLSequence_q63 :
    (connectionInt (fcsrSeq 11 63) = 63 ∧ minimalPeriodOf (fcsrSeq 11 63) = 6 ∧
      maxOrderComplexity (fcsrSeq 11 63) = 3) ∧
    (connectionInt (fcsrSeq 5 63) = 63 ∧ minimalPeriodOf (fcsrSeq 5 63) = 6 ∧
      maxOrderComplexity (fcsrSeq 5 63) = 4) ∧
    (connectionInt (fcsrSeq 1 63) = 63 ∧ minimalPeriodOf (fcsrSeq 1 63) = 6 ∧
      maxOrderComplexity (fcsrSeq 1 63) = 5) :=
  ⟨fcsrSeq_witness (by decide), fcsrSeq_witness (by decide), fcsrSeq_witness (by decide)⟩

/-! ## Linear Complexity Upper Bound and Safe-Prime Sharpness -/

private lemma half_period_complement_of_isBinaryLSequence {s : ℕ → ZMod 2}
    (hs : IsBinaryLSequence s) (n : ℕ) : s (n + minimalPeriodOf s / 2) = s n + 1 := by
  have hT₀ : 2 ≤ minimalPeriodOf s := two_le_minimalPeriodOf_of_isBinaryLSequence hs
  obtain ⟨⟨T_per, hT_per_pos, hper_raw⟩, _, hprim⟩ := isBinaryLSequence_iff.mp hs
  set T := minimalPeriodOf s; set q := connectionInt s; set h := T / 2
  have hper : Function.Periodic s T := periodic_minimalPeriodOf hT_per_pos hper_raw
  obtain ⟨_, _, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀
  have hodd_q : Odd q := odd_connectionInt (by omega) hper
  have h2_neg1 : (2 : ZMod q) ^ h = -1 := by
    dsimp [h, T]; rw [minimalPeriodOf_eq_totient_of_isBinaryLSequence hs]
    exact two_pow_half_totient_eq_neg_one hq3 hodd_q hprim
  have hper_shift : ∀ k : ℕ, Function.Periodic (fun m ↦ s (m + k)) T := fun k m ↦ by
    dsimp only; rw [show m + T + k = m + k + T by omega, hper (m + k)]
  have hbit_mod : ∀ k : ℕ, (s k).val = connectionNum (fun m ↦ s (m + k)) % 2 := fun k ↦ by
    have hshift1 :=
      two_pow_mul_connectionNum_shift (s := fun m ↦ s (m + k)) (by omega) (hper_shift k) 1
    rw [pow_one, connectionInt_shift (by omega) hper k, prefixDyadicSum_succ,
      prefixDyadicSum_zero, zero_add, pow_zero, mul_one, zero_add] at hshift1
    have hmod2 := congr_arg (· % 2) hshift1; have hv_lt : (s k).val < 2 := ZMod.val_lt (s k)
    rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp hodd_q, one_mul,
      Nat.mod_eq_of_lt hv_lt] at hmod2; omega
  have hA_lt : ∀ k : ℕ, 0 < connectionNum (fun m ↦ s (m + k)) ∧
      connectionNum (fun m ↦ s (m + k)) < q := fun k ↦ by
    have hb := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf
      (s := fun m ↦ s (m + k)) (by rwa [minimalPeriodOf_shift (by omega) hper k])
    rw [connectionInt_shift (by omega) hper k] at hb; exact ⟨hb.1, hb.2.1⟩
  set An := connectionNum (fun m ↦ s (m + n)); set Anh := connectionNum (fun m ↦ s (m + (n + h)))
  have hshift_h := mul_connectionNum_shift_mod (by omega : 1 ≤ T) (hper_shift n) h
  rw [connectionInt_shift (by omega) hper n, show (fun m ↦ s (m + h + n)) =
    (fun m ↦ s (m + (n + h))) from funext fun m ↦ by congr 1; omega] at hshift_h
  have hzmod_eq : ((2 ^ h * Anh : ℕ) : ZMod q) = (An : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ q).mpr hshift_h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2_neg1, neg_mul, one_mul] at hzmod_eq
  rcases (ZMod.natCast_eq_zero_iff (Anh + An) q).mp
      (by push_cast; rw [← hzmod_eq, add_neg_cancel]) with ⟨c, hc⟩
  have := hA_lt n; have := hA_lt (n + h)
  have hc1 : c = 1 := by
    by_contra hne; rcases (show c = 0 ∨ 2 ≤ c by omega) with rfl | _
    · simp at hc; omega
    · have : 2 * q ≤ q * c := by nlinarith
      omega
  rw [hc1, mul_one] at hc
  have hodd_sum : ((s (n + h)).val + (s n).val) % 2 = 1 := by
    rw [hbit_mod (n + h), hbit_mod n, ← Nat.add_mod, hc, Nat.odd_iff.mp hodd_q]
  have := ZMod.val_lt (s (n + h)); have := ZMod.val_lt (s n)
  apply ZMod.val_injective 2; rw [ZMod.val_add, ZMod.val_one]; omega
private lemma zmod2_facts :
    (∀ a b : ZMod 2, b + 1 = a + b + (a + 1)) ∧ (∀ x : ZMod 2, x + x = 0) ∧
      (∀ a : ZMod 2, a + 1 + a = 1) ∧ (∀ a b : ZMod 2, a - b = a + b) ∧
      (∀ a b : ZMod 2, a + b = 0 → a = b) ∧ (∀ a b : ZMod 2, a * b = 1 → a = 1) ∧
      (∀ a : ZMod 2, a = 0 ∨ a = 1) := by decide
/-- Every binary $\ell$-sequence `s` with minimal connection integer `q = connectionInt s` has
linear complexity at most `(q + 1) / 2`. -/
theorem linearComplexity_le_half_connectionInt_of_isBinaryLSequence {s : ℕ → ZMod 2}
    (hs : IsBinaryLSequence s) : linearComplexity s ≤ (connectionInt s + 1) / 2 := by
  have hT₀ : 2 ≤ minimalPeriodOf s := two_le_minimalPeriodOf_of_isBinaryLSequence hs
  set T := minimalPeriodOf s; set q := connectionInt s; set h := T / 2
  obtain ⟨_, _, hq3⟩ := connectionNum_pos_and_lt_of_two_le_minimalPeriodOf hT₀
  have hT_tot : T = q.totient := minimalPeriodOf_eq_totient_of_isBinaryLSequence hs
  have htot_lt : q.totient < q := Nat.totient_lt q (by omega)
  have hh_le : h + 1 ≤ (q + 1) / 2 := by
    rcases Nat.totient_even (by omega : 2 < q) with ⟨t, ht⟩; omega
  refine (linearComplexity_le ?_).trans hh_le; rw [generatesLinearSeq_iff]
  refine ⟨fun k ↦ (if k.val = 0 then 1 else 0) + (if k.val = 1 then 1 else 0) +
    (if k.val = h then 1 else 0), fun i ↦ ?_⟩
  have hs1 : ∀ r (hr : r < h + 1),
      (∑ k : Fin (h + 1), (if k.val = r then (1 : ZMod 2) else 0) * s (i + k.val)) = s (i + r) :=
    fun r hr ↦ by
      rw [Finset.sum_eq_single ⟨r, hr⟩]
      · simp
      · intro k _ hk; rw [ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext hv) hk, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  simp only [add_mul, Finset.sum_add_distrib, hs1 0 (by omega), hs1 1 (by omega),
    hs1 h (by omega), Nat.add_zero]
  rw [show i + (h + 1) = (i + 1) + h by omega,
    half_period_complement_of_isBinaryLSequence hs (i + 1),
    half_period_complement_of_isBinaryLSequence hs i]
  exact zmod2_facts.1 (s i) (s (i + 1))
private def shiftEnd : Module.End (ZMod 2) (ℕ → ZMod 2) :=
  { toFun := fun u n ↦ u (n + 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma aeval_shiftEnd_X_pow (k : ℕ) (u : ℕ → ZMod 2) (n : ℕ) :
    ((Polynomial.aeval shiftEnd (Polynomial.X ^ k : Polynomial (ZMod 2))) u) n = u (n + k) := by
  induction k generalizing u n with
  | zero => simp [one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, Polynomial.aeval_X]
    change ((Polynomial.aeval shiftEnd (Polynomial.X ^ k)) u) (n + 1) = u (n + (k + 1))
    rw [ih, Nat.add_assoc, Nat.add_comm 1 k]
private lemma aeval_shiftEnd_C_mul_X_pow (a : ZMod 2) (k : ℕ) (u : ℕ → ZMod 2) (n : ℕ) :
    ((Polynomial.aeval shiftEnd (Polynomial.C a * Polynomial.X ^ k)) u) n = a * u (n + k) := by
  rw [map_mul, mul_apply_eq_comp, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul, aeval_shiftEnd_X_pow]
private lemma zmod2_poly_sub_eq_add (P Q : Polynomial (ZMod 2)) : P - Q = P + Q := by
  ext n; simp only [Polynomial.coeff_sub, Polynomial.coeff_add]; exact zmod2_facts.2.2.2.1 _ _
private lemma dvd_X_add_one_of_natDegree_le_one {H : Polynomial (ZMod 2)}
    (hdeg : H.natDegree ≤ 1) (hdvd : H ∣ (Polynomial.X + 1) ^ 2) : H ∣ Polynomial.X + 1 := by
  rcases hdvd with ⟨K, hHK⟩
  have hc0 : H.coeff 0 = 1 := by
    have h0 := congr_arg (fun Q ↦ Q.coeff 0) hHK
    simp only [sq, Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_X_zero,
      AddMonoidAlgebra.coeff_one_zero, zero_add, mul_one] at h0
    exact zmod2_facts.2.2.2.2.2.1 _ _ h0.symm
  have hHeq : H = Polynomial.C (H.coeff 1) * Polynomial.X + 1 := by
    ext n; rcases n with _ | _ | n
    · rw [hc0, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        AddMonoidAlgebra.coeff_one_zero, zero_add]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega), add_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero, add_zero]
  rcases zmod2_facts.2.2.2.2.2.2 (H.coeff 1) with hc1 | hc1 <;> (rw [hc1] at hHeq; simp [hHeq])
/-- Safe-prime sharpness: if `p` is an odd prime, `q = 2 * p + 1` is prime, `2` is primitive
modulo `p`, and `s` is a binary $\ell$-sequence with `connectionInt s = q`, then
`linearComplexity s = (q + 1) / 2 = p + 1`. -/
theorem linearComplexity_eq_half_connectionInt_of_safe_prime {s : ℕ → ZMod 2} {p : ℕ}
    (hs : IsBinaryLSequence s) (hp : Nat.Prime p) (hodd_p : Odd p)
    (hq_prime : Nat.Prime (2 * p + 1)) (hq_eq : connectionInt s = 2 * p + 1)
    (hprim_p : orderOf (2 : ZMod p) = p - 1) :
    linearComplexity s = (connectionInt s + 1) / 2 := by
  have hle := linearComplexity_le_half_connectionInt_of_isBinaryLSequence hs
  rw [hq_eq, show (2 * p + 1 + 1) / 2 = p + 1 by omega] at hle ⊢
  refine le_antisymm hle ?_; by_contra hlt; set L := linearComplexity s
  have hT_tot : minimalPeriodOf s = 2 * p := by
    rw [minimalPeriodOf_eq_totient_of_isBinaryLSequence hs, hq_eq, Nat.totient_prime hq_prime]
    omega
  obtain ⟨⟨T_per, hT_pos, hper_raw⟩, _, _⟩ := isBinaryLSequence_iff.mp hs
  obtain ⟨c, hc⟩ := generatesLinearSeq_iff.mp
    (generatesLinearSeq_linearComplexity ⟨T_per, generatesLinearSeq_of_periodic hT_pos hper_raw⟩)
  let P : Polynomial (ZMod 2) :=
    Polynomial.X ^ L + ∑ k : Fin L, Polynomial.C (c k) * Polynomial.X ^ k.val
  have hdeg_lt :
      (∑ k : Fin L, Polynomial.C (c k) * Polynomial.X ^ k.val).degree < (L : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe L)).mpr
      fun k _ ↦ (Polynomial.degree_C_mul_X_pow_le k.val (c k)).trans_lt
        (WithBot.coe_lt_coe.mpr k.isLt))
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add hdeg_lt
  have hP_deg : P.natDegree = L := by
    dsimp [P]; rw [Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
    rwa [Polynomial.degree_X_pow]
  have hann_P : (Polynomial.aeval shiftEnd P) s = 0 := by
    ext n; simp only [P, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply,
      Finset.sum_apply, aeval_shiftEnd_X_pow, aeval_shiftEnd_C_mul_X_pow, Pi.zero_apply]
    rw [hc n]; exact zmod2_facts.2.1 _
  have hcomp_p : ∀ n : ℕ, s (n + p) = s n + 1 := fun n ↦ by
    simpa [hT_tot, Nat.mul_div_right p (by omega : 0 < 2)] using
      half_period_complement_of_isBinaryLSequence hs n
  have hXp_s : (Polynomial.aeval shiftEnd (Polynomial.X ^ p + (1 : Polynomial (ZMod 2)))) s =
      fun _ ↦ 1 := by
    ext n; rw [show (Polynomial.X ^ p + 1 : Polynomial (ZMod 2)) = Polynomial.X ^ p +
      Polynomial.X ^ 0 by simp, map_add, LinearMap.add_apply, Pi.add_apply, aeval_shiftEnd_X_pow,
      aeval_shiftEnd_X_pow, Nat.add_zero, hcomp_p n]; exact zmod2_facts.2.2.1 (s n)
  let F : Polynomial (ZMod 2) := (Polynomial.X ^ p + 1) * (Polynomial.X + 1)
  have hann_F : (Polynomial.aeval shiftEnd F) s = 0 := by
    rw [show F = (Polynomial.X + 1) * (Polynomial.X ^ p + 1) by dsimp [F]; ring, map_mul,
      mul_apply_eq_comp, hXp_s]
    ext n; rw [show (Polynomial.X + 1 : Polynomial (ZMod 2)) = Polynomial.X ^ 1 + Polynomial.X ^ 0
      by simp, map_add, LinearMap.add_apply, Pi.add_apply, aeval_shiftEnd_X_pow,
      aeval_shiftEnd_X_pow]; exact zmod2_facts.2.1 1
  set G := EuclideanDomain.gcd F P
  have hann_G : (Polynomial.aeval shiftEnd G) s = 0 := by
    have hbez : G = EuclideanDomain.gcdA F P * F + EuclideanDomain.gcdB F P * P := by
      simpa [mul_comm] using EuclideanDomain.gcd_eq_gcd_ab F P
    rw [hbez, map_add, LinearMap.add_apply, Polynomial.aeval_mul, mul_apply_eq_comp, hann_F,
      map_zero, Polynomial.aeval_mul, mul_apply_eq_comp, hann_P, map_zero, add_zero]
  have hGF : G ∣ F := EuclideanDomain.gcd_dvd_left F P
  have hGP : G ∣ P := EuclideanDomain.gcd_dvd_right F P
  have hG_ne0 : G ≠ 0 := ne_zero_of_dvd_ne_zero hP_monic.ne_zero hGP
  have hG_deg : G.natDegree ≤ p := by
    have := Polynomial.natDegree_le_of_dvd hGP hP_monic.ne_zero; omega
  have : Fact p.Prime := ⟨hp⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Φ := Polynomial.cyclotomic p (ZMod 2)
  have hΦ_deg : Φ.natDegree = p - 1 :=
    (Polynomial.natDegree_cyclotomic p (ZMod 2)).trans (Nat.totient_prime hp)
  have hΦ_irr : Irreducible Φ :=
    ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := p) hodd_p.not_two_dvd_nat
      dvd_rfl (by rw [hΦ_deg, orderOf_unitTwo p hodd_p, hprim_p])
  have hXp_eq : Polynomial.X ^ p + (1 : Polynomial (ZMod 2)) = Φ * (Polynomial.X + 1) := by
    have hsub := Polynomial.cyclotomic_prime_mul_X_sub_one (ZMod 2) p
    rwa [zmod2_poly_sub_eq_add, zmod2_poly_sub_eq_add, eq_comm] at hsub
  have hF_fact : F = Φ * (Polynomial.X + 1) ^ 2 := by dsimp [F]; rw [hXp_eq]; ring
  have hann_of_dvd : ∀ Q : Polynomial (ZMod 2), G ∣ Q → (Polynomial.aeval shiftEnd Q) s = 0 := by
    rintro Q ⟨R, rfl⟩; rw [mul_comm, map_mul, mul_apply_eq_comp, hann_G, map_zero]
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hodd_p with ⟨t, ht⟩; omega
  by_cases hΦ_dvd : Φ ∣ G
  · rcases hΦ_dvd with ⟨H, hGH⟩
    have hH_ne0 : H ≠ 0 := fun h0 ↦ hG_ne0 (by rw [hGH, h0, mul_zero])
    have hGH_deg : G.natDegree = (p - 1) + H.natDegree := by
      rw [hGH, Polynomial.natDegree_mul hΦ_irr.ne_zero hH_ne0, hΦ_deg]
    have hH_dvd_sq : H ∣ (Polynomial.X + 1) ^ 2 := by
      rw [hF_fact, hGH] at hGF; exact (mul_dvd_mul_iff_left hΦ_irr.ne_zero).mp hGF
    have h10 := hann_of_dvd _
      (hXp_eq ▸ hGH ▸ mul_dvd_mul_left Φ (dvd_X_add_one_of_natDegree_le_one (by omega) hH_dvd_sq))
    rw [hXp_s] at h10; exact one_ne_zero (congr_fun h10 0)
  · have hcop : IsCoprime Φ G := hΦ_irr.coprime_iff_not_dvd.mpr hΦ_dvd; rw [hF_fact] at hGF
    have hann_sq := hann_of_dvd _ (hcop.symm.dvd_of_dvd_mul_left hGF)
    rw [add_sq, one_pow, mul_one, show (2 : Polynomial (ZMod 2)) = 0 from CharP.cast_eq_zero _ 2,
      zero_mul, add_zero, ← pow_zero Polynomial.X] at hann_sq
    have hper2 : Function.Periodic s 2 := fun n ↦ by
      have hn := congr_fun hann_sq n
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, aeval_shiftEnd_X_pow,
        Nat.add_zero, Pi.zero_apply] at hn
      exact zmod2_facts.2.2.2.2.1 _ _ hn
    have := minimalPeriodOf_le (by omega) hper2; omega
/-- Concrete safe-prime witness ($p = 5$, $q = 11 = 2 \cdot 5 + 1$): the binary $\ell$-sequence
`fcsrSeq 1 11` has minimal connection integer `11`, minimal period `10`, and achieves the sharp
linear complexity `(11 + 1) / 2 = 6`. -/
theorem exists_safe_prime_lSequence_sharp :
    IsBinaryLSequence (fcsrSeq 1 11) ∧ connectionInt (fcsrSeq 1 11) = 11 ∧
      minimalPeriodOf (fcsrSeq 1 11) = 10 ∧ linearComplexity (fcsrSeq 1 11) = 6 := by
  have ho11 := orderOf_two_zmod_eq (q := 11) (n := 10) (by decide) (by decide)
  have ho5 := orderOf_two_zmod_eq (q := 5) (n := 4) (by decide) (by decide)
  have hl11 := isBinaryLSequence_fcsrSeq (A := 1) (q := 11) (p := 11) (r := 1) (by decide)
    ⟨5, rfl⟩ le_rfl rfl (ho11.trans (by decide)) (by omega) (by decide)
  have hp11 := fcsrSeq_properties (A := 1) (q := 11) (by omega) ⟨5, rfl⟩ (by omega) (by decide)
  have hlin := linearComplexity_eq_half_connectionInt_of_safe_prime (p := 5) hl11 (by decide)
    ⟨2, rfl⟩ (by decide) hp11.2.2.1 ho5
  rw [hp11.2.2.1] at hlin; exact ⟨hl11, hp11.2.2.1, hp11.2.1.trans ho11, hlin⟩

end Papers.arxiv_2309_12769
