module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2304_03988.BkSequence
public import Papers.arxiv_2304_03988.DiscreteLog

/-!
# Odd Prime-Power Moduli, Cyclic Discrete Logarithms, and Generator `2` Modulo `3 ^ r`

This module formalizes the odd prime-power and `p = 3` observations from the `Notes` section of
Igor S. Sergeev, *An explicit finite $B_k$-sequence* (`arXiv:2304.03988`, 2023-04-08 preprint):
1. For an odd prime `p` and `1 ≤ r`, `(ZMod (p ^ r))ˣ` is cyclic of order `(p - 1) * p ^ (r - 1)`
   (`card_units_prime_pow`, `natCard_units_prime_pow`, `exists_generator_units_prime_pow`).
2. Cyclic discrete logarithms `unitDLog` and `natUnitDLog` transfer multiplicative $B_k[1]$-sets
   in `ℕ` coprime to `m` with `k`-fold products `< m` to additive $B_k[1]$-sets in
   `ZMod (orderOf g)`, `ℕ`, and `ℤ` (`isAddSidonOfOrder_unitDLog`).
3. For `p = 3`, `2` (`unitTwoThreePow r`) has order `2 * 3 ^ (r - 1)` (`orderOf_unitTwoThreePow`)
   and generates `(ZMod (3 ^ r))ˣ` (`zpowers_unitTwoThreePow_eq_top`), yielding pairwise-coprime
   transfer corollaries (`isAddSidonOfOrder_primePow_of_pairwise_coprime`,
   `exists_isAddSidonOfOrder_primePow_of_pairwise_coprime`,
   `isAddSidonOfOrder_threePow_of_pairwise_coprime`) and concrete witnesses.

## Source correspondence

Notes (`{\bf Notes.}`) of `main.tex`:
* Cyclicity & order of `\mathbb{Z}^*_{p^r}`: `card_units_prime_pow`,
  `exists_generator_units_prime_pow`, `isAddSidonOfOrder_unitDLog`.
* Generator `2` for `\mathbb{Z}^*_{3^r}`: `unitTwoThreePow`, `orderOf_unitTwoThreePow`,
  `zpowers_unitTwoThreePow_eq_top`, `isAddSidonOfOrder_three_pow_four_witness`.
* Pairwise coprime transfer corollaries: `isAddSidonOfOrder_primePow_of_pairwise_coprime`,
  `exists_isAddSidonOfOrder_primePow_of_pairwise_coprime`,
  `isAddSidonOfOrder_threePow_of_pairwise_coprime`,
  `isAddSidonOfOrder_threePow_four_five_witness`.
-/

public section

namespace Papers.arxiv_2304_03988

open Finset

private lemma prod_lt_of_forall_mem_lt {B : Finset ℕ} {M k : ℕ} (hk : 1 ≤ k)
    (hlt : ∀ b ∈ B, b ^ k < M) {f : Fin k → ℕ} (hf : ∀ i, f i ∈ B) :
    (∏ i, f i) < M := by
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f ⟨i₀, Finset.mem_univ i₀⟩
  have hprod : (∏ i, f i) ≤ (f j) ^ k := by
    calc (∏ i, f i) ≤ ∏ _i : Fin k, f j := Finset.prod_le_prod fun i _ ↦ hj i (Finset.mem_univ i)
      _ = (f j) ^ k := by simp
  exact lt_of_le_of_lt hprod (hlt (f j) (hf j))

private lemma multiset_map_ofFn_eq {α β : Type*} {k : ℕ} (f : α → β) {a : Fin k → α}
    {u : Fin k → β} (hau : ∀ i, f (a i) = u i) :
    Multiset.map f (Multiset.ofList (List.ofFn a)) = Multiset.ofList (List.ofFn u) := by
  rw [Multiset.map_coe, List.map_ofFn]
  exact congrArg (Multiset.ofList ∘ List.ofFn) (funext hau)

private lemma pairwise_coprime_pair {a b : ℕ} (hab : Nat.Coprime a b) :
    (({a, b} : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hab.symm
  · exact (hxy rfl).elim

private lemma image_pair_eq {f : ℕ → ℕ} {a b u v : ℕ} (ha : f a = u) (hb : f b = v) :
    ({a, b} : Finset ℕ).image f = {u, v} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩; exacts [Or.inl ha, Or.inr hb],
    by rintro (rfl | rfl); exacts [⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, hb⟩]⟩

private lemma isAddSidonOfOrder_of_nat_log {A : Finset ℕ} {f : ℕ → ℕ} {M k : ℕ}
    (hA : Set.IsMulSidonOfOrder (A : Set ℕ) k 1) (hf_lt : ∀ a ∈ A, f a < M)
    (hinj_zmod : (A : Set ℕ).InjOn fun a ↦ (f a : ZMod M))
    (hmul : ∀ a b : Fin k → ℕ, (∀ i, a i ∈ A) → (∀ i, b i ∈ A) →
      (∑ i, (f (a i) : ZMod M)) = ∑ i, (f (b i) : ZMod M) → (∏ i, a i) = ∏ i, b i) :
    (A.image f).card = A.card ∧ (A.image fun a ↦ (f a : ZMod M)).card = A.card ∧
      Set.IsAddSidonOfOrder ((A.image fun a ↦ (f a : ZMod M) : Finset (ZMod M)) :
        Set (ZMod M)) k 1 ∧
      Set.IsAddSidonOfOrder ((A.image f : Finset ℕ) : Set ℕ) k 1 ∧
      Set.IsAddSidonOfOrder (((A.image f).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) k 1 := by
  classical
  let fZMod : ℕ → ZMod M := fun a ↦ (f a : ZMod M)
  have hinj_nat : (A : Set ℕ).InjOn f := fun a ha b hb heq ↦ hinj_zmod ha hb (by simp [heq])
  have hZMod : Set.IsAddSidonOfOrder ((A.image fZMod : Finset (ZMod M)) : Set (ZMod M)) k 1 := by
    rw [isAddSidonOfOrder_one_iff_multiset_eq]
    intro u v hu hv hsum
    have hpre_u : ∀ i, ∃ a ∈ A, fZMod a = u i := fun i ↦ by
      simpa using Finset.mem_image.mp (Finset.mem_coe.mp (hu i))
    have hpre_v : ∀ i, ∃ b ∈ A, fZMod b = v i := fun i ↦ by
      simpa using Finset.mem_image.mp (Finset.mem_coe.mp (hv i))
    let a : Fin k → ℕ := fun i ↦ (hpre_u i).choose
    let b : Fin k → ℕ := fun i ↦ (hpre_v i).choose
    have haA : ∀ i, a i ∈ A := fun i ↦ (hpre_u i).choose_spec.1
    have hbA : ∀ i, b i ∈ A := fun i ↦ (hpre_v i).choose_spec.1
    have hau : ∀ i, fZMod (a i) = u i := fun i ↦ (hpre_u i).choose_spec.2
    have hbv : ∀ i, fZMod (b i) = v i := fun i ↦ (hpre_v i).choose_spec.2
    have hsum_z : (∑ i, fZMod (a i)) = ∑ i, fZMod (b i) := by
      calc ∑ i, fZMod (a i) = ∑ i, u i := Finset.sum_congr rfl fun i _ ↦ hau i
        _ = ∑ i, v i := hsum
        _ = ∑ i, fZMod (b i) := Finset.sum_congr rfl fun i _ ↦ (hbv i).symm
    have hmult := (prod_eq_iff_multiset_eq_of_isMulSidonOfOrder hA
      (fun i ↦ Finset.mem_coe.mpr (haA i))
      (fun i ↦ Finset.mem_coe.mpr (hbA i))).mp (hmul a b haA hbA hsum_z)
    have hmap := congrArg (Multiset.map fZMod) hmult
    rwa [multiset_map_ofFn_eq fZMod hau, multiset_map_ofFn_eq fZMod hbv] at hmap
  have himg_eq : (A.image f).image (Nat.cast : ℕ → ZMod M) = A.image fZMod := by
    rw [Finset.image_image]; rfl
  have hNatInt := isAddSidonOfOrder_of_zmod_natCast_lt
    (fun x hx ↦ by obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hx; exact hf_lt a haA)
    (himg_eq ▸ hZMod)
  exact ⟨Finset.card_image_of_injOn hinj_nat, Finset.card_image_of_injOn hinj_zmod,
    hZMod, hNatInt.1, hNatInt.2⟩

private lemma addSidon_witness_of_image_pair {B : Finset ℕ} {f : ℕ → ℕ} {N u v : ℕ}
    (himg : B.image f = {u, v})
    (htr : (B.image f).card = B.card ∧
      (B.image fun b ↦ (f b : ZMod N)).card = B.card ∧
      Set.IsAddSidonOfOrder
        ((B.image fun b ↦ (f b : ZMod N) : Finset (ZMod N)) : Set (ZMod N)) 2 1 ∧
      Set.IsAddSidonOfOrder ((B.image f : Finset ℕ) : Set ℕ) 2 1 ∧
      Set.IsAddSidonOfOrder (((B.image f).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) 2 1) :
    Set.IsAddSidonOfOrder (({(u : ZMod N), (v : ZMod N)} : Finset (ZMod N)) :
        Set (ZMod N)) 2 1 ∧
      Set.IsAddSidonOfOrder (({u, v} : Finset ℕ) : Set ℕ) 2 1 ∧
      Set.IsAddSidonOfOrder (({(u : ℤ), (v : ℤ)} : Finset ℤ) : Set ℤ) 2 1 := by
  have hzmod_eq : (B.image fun b ↦ (f b : ZMod N)) = {(u : ZMod N), (v : ZMod N)} := by
    have heq : (B.image fun b ↦ (f b : ZMod N)) = (B.image f).image (Nat.cast : ℕ → ZMod N) := by
      rw [Finset.image_image]; rfl
    rw [heq, himg, Finset.image_insert, Finset.image_singleton]
  have hint_eq : (B.image f).image (Nat.cast : ℕ → ℤ) = {(u : ℤ), (v : ℤ)} := by
    rw [himg, Finset.image_insert, Finset.image_singleton]
  exact ⟨hzmod_eq ▸ htr.2.2.1, himg ▸ htr.2.2.2.1, hint_eq ▸ htr.2.2.2.2⟩

/-! ### Cyclic Multiplicative Group of `ZMod (p ^ r)` and Discrete Logarithm -/

section CyclicPrimePow

/-- For a prime `p` and `1 ≤ r`, `(ZMod (p ^ r))ˣ` has cardinality `(p - 1) * p ^ (r - 1)`. -/
theorem card_units_prime_pow {p r : ℕ} [Fintype (ZMod (p ^ r))ˣ]
    (hp : p.Prime) (hr : 1 ≤ r) :
    Fintype.card (ZMod (p ^ r))ˣ = (p - 1) * p ^ (r - 1) := by
  have hnz : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega), mul_comm]

/-- `Nat.card` form of `card_units_prime_pow`, requiring no `Fintype` instance. -/
theorem natCard_units_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Nat.card (ZMod (p ^ r))ˣ = (p - 1) * p ^ (r - 1) := by
  have hnz : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, card_units_prime_pow hp hr]

/-- For an odd prime `p` and `1 ≤ r`, `(ZMod (p ^ r))ˣ` is cyclic and admits a generator `g`
of multiplicative order `(p - 1) * p ^ (r - 1)`. -/
theorem exists_generator_units_prime_pow {p r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) :
    ∃ g : (ZMod (p ^ r))ˣ,
      orderOf g = (p - 1) * p ^ (r - 1) ∧ Subgroup.zpowers g = ⊤ := by
  have hcyc : IsCyclic (ZMod (p ^ r))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 r
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  exact ⟨g, by rw [orderOf_eq_card_of_zpowers_eq_top hg, natCard_units_prime_pow hp hr], hg⟩

end CyclicPrimePow

section UnitDiscreteLog

/-- Discrete logarithm of `u : (ZMod m)ˣ` base `g : (ZMod m)ˣ`: the least natural exponent
`k` with `g ^ k = u` when `u ∈ Subgroup.zpowers g`, and `0` otherwise. -/
@[expose]
noncomputable def unitDLog {m : ℕ} (g u : (ZMod m)ˣ) : ℕ := by
  classical exact if h : u ∈ Subgroup.zpowers g then
    Nat.find ((Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr h)) else 0

/-- Definitional equality unfolding `unitDLog`. -/
theorem unitDLog_def {m : ℕ} (g u : (ZMod m)ˣ) :
    unitDLog g u = by
      classical exact if h : u ∈ Subgroup.zpowers g then
        Nat.find ((Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr h))
      else 0 := rfl

/-- Every value of `unitDLog g u` is strictly less than `orderOf g`. -/
theorem unitDLog_lt {m : ℕ} (g u : (ZMod m)ˣ) : unitDLog g u < orderOf g := by
  classical
  have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  rw [unitDLog_def]
  split_ifs with hu
  · set hex := (Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr hu)
    by_contra hle
    have hlt : Nat.find hex % orderOf g < Nat.find hex :=
      (Nat.mod_lt _ hpos).trans_le (Nat.not_lt.mp hle)
    exact Nat.find_min hex hlt (by rw [pow_mod_orderOf]; exact Nat.find_spec hex)
  · exact hpos

/-- Outside `Subgroup.zpowers g`, `unitDLog g u` defaults to `0`. -/
@[simp]
theorem unitDLog_of_notMem {m : ℕ} {g u : (ZMod m)ˣ} (hu : u ∉ Subgroup.zpowers g) :
    unitDLog g u = 0 := by
  classical rw [unitDLog_def, dite_eq_right]; exact fun h ↦ absurd h hu

/-- For `u ∈ Subgroup.zpowers g`, raising `g` to `unitDLog g u` recovers `u`. -/
theorem pow_unitDLog {m : ℕ} {g u : (ZMod m)ˣ} (hu : u ∈ Subgroup.zpowers g) :
    g ^ unitDLog g u = u := by
  classical rw [unitDLog_def, dite_eq_left hu]
  exact Nat.find_spec ((Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr hu))

/-- Ring-element form of `pow_unitDLog`: `(g : ZMod m) ^ unitDLog g u = u`. -/
theorem coe_pow_unitDLog {m : ℕ} {g u : (ZMod m)ˣ} (hu : u ∈ Subgroup.zpowers g) :
    (g : ZMod m) ^ unitDLog g u = u := by
  rw [← Units.val_pow_eq_pow_val, pow_unitDLog hu]

/-- For any exponent `k : ℕ`, `unitDLog g (g ^ k) = k % orderOf g`. -/
@[simp]
theorem unitDLog_pow {m : ℕ} (g : (ZMod m)ˣ) (k : ℕ) :
    unitDLog g (g ^ k) = k % orderOf g := by
  have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have hpow : g ^ unitDLog g (g ^ k) = g ^ (k % orderOf g) := by
    rw [pow_unitDLog (Subgroup.npow_mem_zpowers g k), pow_mod_orderOf]
  rw [pow_inj_mod, Nat.mod_eq_of_lt (unitDLog_lt g (g ^ k)),
    Nat.mod_eq_of_lt (Nat.mod_lt k hpos)] at hpow
  exact hpow

/-- For `k < orderOf g`, `unitDLog g (g ^ k) = k`. -/
theorem unitDLog_pow_of_lt {m : ℕ} {g : (ZMod m)ˣ} {k : ℕ} (hk : k < orderOf g) :
    unitDLog g (g ^ k) = k := by
  rw [unitDLog_pow, Nat.mod_eq_of_lt hk]

/-- The identity unit `1` has `unitDLog g 1 = 0`. -/
@[simp]
theorem unitDLog_one {m : ℕ} (g : (ZMod m)ˣ) : unitDLog g 1 = 0 := by
  simpa using unitDLog_pow g 0

/-- `unitDLog` is additive modulo `orderOf g` on `Subgroup.zpowers g`. -/
theorem unitDLog_mul_mod {m : ℕ} {g u v : (ZMod m)ˣ}
    (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g) :
    (unitDLog g (u * v) : ZMod (orderOf g)) = unitDLog g u + unitDLog g v := by
  have hpow : g ^ unitDLog g (u * v) = g ^ (unitDLog g u + unitDLog g v) := by
    rw [pow_add, pow_unitDLog hu, pow_unitDLog hv, pow_unitDLog (Subgroup.mul_mem _ hu hv)]
  rw [pow_eq_pow_iff_modEq] at hpow
  simpa [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff _ _ (orderOf g)).mpr hpow

/-- `unitDLog` sends inverses to negatives modulo `orderOf g` on `Subgroup.zpowers g`. -/
theorem unitDLog_inv_mod {m : ℕ} {g u : (ZMod m)ˣ} (hu : u ∈ Subgroup.zpowers g) :
    (unitDLog g u⁻¹ : ZMod (orderOf g)) = -(unitDLog g u : ZMod (orderOf g)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← unitDLog_mul_mod (Subgroup.inv_mem _ hu) hu, inv_mul_cancel, unitDLog_one, Nat.cast_zero]

/-- `unitDLog` is linear in natural-number exponents modulo `orderOf g`. -/
theorem unitDLog_pow_mod {m : ℕ} {g u : (ZMod m)ˣ} (hu : u ∈ Subgroup.zpowers g) (k : ℕ) :
    (unitDLog g (u ^ k) : ZMod (orderOf g)) = k * unitDLog g u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, unitDLog_mul_mod (Subgroup.pow_mem _ hu k) hu, ih, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]

/-- Two units in `Subgroup.zpowers g` have equal `unitDLog` if and only if they are equal. -/
theorem unitDLog_eq_iff {m : ℕ} {g u v : (ZMod m)ˣ}
    (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g) :
    unitDLog g u = unitDLog g v ↔ u = v :=
  ⟨fun h ↦ by rw [← pow_unitDLog hu, ← pow_unitDLog hv, h], fun h ↦ by rw [h]⟩

/-- Two units in `Subgroup.zpowers g` have congruent `unitDLog` modulo `orderOf g` if and
only if they are equal. -/
theorem zmodCast_unitDLog_eq_iff {m : ℕ} {g u v : (ZMod m)ˣ}
    (hu : u ∈ Subgroup.zpowers g) (hv : v ∈ Subgroup.zpowers g) :
    (unitDLog g u : ZMod (orderOf g)) = unitDLog g v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hval := congrArg ZMod.val h
  change (unitDLog g u : ZMod (orderOf g)).val = (unitDLog g v : ZMod (orderOf g)).val at hval
  rw [ZMod.val_natCast_of_lt (unitDLog_lt g u), ZMod.val_natCast_of_lt (unitDLog_lt g v)] at hval
  exact (unitDLog_eq_iff hu hv).mp hval

/-- Discrete logarithm of a natural number `a` relative to `g : (ZMod m)ˣ`, defined via
`unitDLog g (ZMod.unitOfCoprime a h)` when `Nat.Coprime a m` and defaulting to `0`
otherwise. -/
@[expose]
noncomputable def natUnitDLog {m : ℕ} (g : (ZMod m)ˣ) (a : ℕ) : ℕ := by
  classical exact if h : Nat.Coprime a m then unitDLog g (ZMod.unitOfCoprime a h) else 0

/-- Definitional equality unfolding `natUnitDLog`. -/
theorem natUnitDLog_def {m : ℕ} (g : (ZMod m)ˣ) (a : ℕ) :
    natUnitDLog g a = by
      classical exact if h : Nat.Coprime a m then
        unitDLog g (ZMod.unitOfCoprime a h) else 0 := rfl

/-- Every value of `natUnitDLog g a` is strictly less than `orderOf g`. -/
theorem natUnitDLog_lt {m : ℕ} (g : (ZMod m)ˣ) (a : ℕ) : natUnitDLog g a < orderOf g := by
  classical rw [natUnitDLog_def]
  split_ifs with h
  · exact unitDLog_lt g (ZMod.unitOfCoprime a h)
  · exact (isOfFinOrder_of_finite g).orderOf_pos

/-- Evaluation of `natUnitDLog` when `Nat.Coprime a m` holds. -/
theorem natUnitDLog_of_coprime {m : ℕ} (g : (ZMod m)ˣ) {a : ℕ} (ha : Nat.Coprime a m) :
    natUnitDLog g a = unitDLog g (ZMod.unitOfCoprime a ha) := by
  classical rw [natUnitDLog_def, dite_eq_left ha]

/-- Evaluation of `natUnitDLog` when `Nat.Coprime a m` fails. -/
@[simp]
theorem natUnitDLog_of_not_coprime {m : ℕ} (g : (ZMod m)ˣ) {a : ℕ} (ha : ¬ Nat.Coprime a m) :
    natUnitDLog g a = 0 := by
  classical rw [natUnitDLog_def, dite_eq_right]; exact fun h ↦ absurd h ha

/-- When `Subgroup.zpowers g = ⊤` and `Nat.Coprime a m`, raising `(g : ZMod m)` to
`natUnitDLog g a` recovers `(a : ZMod m)`. -/
theorem coe_pow_natUnitDLog {m : ℕ} {g : (ZMod m)ˣ} (hg : Subgroup.zpowers g = ⊤)
    {a : ℕ} (ha : Nat.Coprime a m) :
    (g : ZMod m) ^ natUnitDLog g a = a := by
  rw [natUnitDLog_of_coprime g ha, coe_pow_unitDLog (hg ▸ Subgroup.mem_top _),
    ZMod.coe_unitOfCoprime]

end UnitDiscreteLog

section PairwiseCoprimeHelper

private lemma coprime_multiset_prod_right {x : ℕ} {m : Multiset ℕ}
    (hx : ∀ y ∈ m, Nat.Coprime x y) :
    Nat.Coprime x m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    rw [Multiset.prod_cons]
    exact (hx y (Multiset.mem_cons_self _ _)).mul_right
      (ih fun z hz ↦ hx z (Multiset.mem_cons_of_mem hz))

private lemma multiset_eq_of_prod_eq_of_pairwise_coprime {B : Finset ℕ}
    (hge : ∀ b ∈ B, 2 ≤ b) (hpair : (B : Set ℕ).Pairwise Nat.Coprime) :
    ∀ {m₁ m₂ : Multiset ℕ},
      (∀ x ∈ m₁, x ∈ B) → (∀ y ∈ m₂, y ∈ B) → m₁.prod = m₂.prod → m₁ = m₂ := by
  intro m₁
  induction m₁ using Multiset.induction_on with
  | empty =>
    intro m₂ _ hm₂ hprod
    rcases eq_or_ne m₂ 0 with rfl | hne
    · rfl
    · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
      have hdvd : y ∣ m₂.prod := Multiset.dvd_prod hy
      rw [← hprod, Multiset.prod_zero] at hdvd
      have hle : y ≤ 1 := Nat.le_of_dvd (by decide) hdvd
      have hy2 : 2 ≤ y := hge y (hm₂ y hy)
      omega
  | cons x m₁ ih =>
    intro m₂ hm₁ hm₂ hprod
    have hxB : x ∈ B := hm₁ x (Multiset.mem_cons_self _ _)
    have hx2 : 2 ≤ x := hge x hxB
    have hxm₂ : x ∈ m₂ := by
      by_contra hnot
      have hcop_prod : Nat.Coprime x m₂.prod :=
        coprime_multiset_prod_right fun y hy ↦
          hpair (Finset.mem_coe.mpr hxB) (Finset.mem_coe.mpr (hm₂ y hy)) (fun heq ↦ hnot (heq ▸ hy))
      have hdvd : x ∣ m₂.prod := ⟨m₁.prod, by simpa [Multiset.prod_cons] using hprod.symm⟩
      have h1 : x = 1 := Nat.dvd_one.mp (hcop_prod.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl x) hdvd)
      omega
    have hm₂_cons : x ::ₘ (m₂.erase x) = m₂ := Multiset.cons_erase hxm₂
    have hx0 : 0 < x := by omega
    have hprod_tail : m₁.prod = (m₂.erase x).prod := Nat.mul_left_cancel hx0 <| by
      calc x * m₁.prod = (x ::ₘ m₁).prod := (Multiset.prod_cons x m₁).symm
        _ = (x ::ₘ (m₂.erase x)).prod := by rw [hprod, hm₂_cons]
        _ = x * (m₂.erase x).prod := Multiset.prod_cons x _
    rw [ih (fun z hz ↦ hm₁ z (Multiset.mem_cons_of_mem hz))
      (fun y hy ↦ hm₂ y (Multiset.mem_of_mem_erase hy)) hprod_tail, hm₂_cons]

private lemma isMulSidonOfOrder_of_pairwise_coprime {B : Finset ℕ}
    (hge : ∀ b ∈ B, 2 ≤ b) (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (k : ℕ) :
    Set.IsMulSidonOfOrder (B : Set ℕ) k 1 := by
  rw [isMulSidonOfOrder_one_iff_multiset_eq]
  intro a b ha hb hprod
  refine multiset_eq_of_prod_eq_of_pairwise_coprime hge hpair
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa using hx)
    exact Finset.mem_coe.mp (ha i)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa using hy)
    exact Finset.mem_coe.mp (hb i)
  · simpa [Multiset.prod_coe, List.prod_ofFn] using hprod

end PairwiseCoprimeHelper

section UnitDLogTransfer

private lemma lt_of_coprime_of_prod_lt {A : Finset ℕ} {m k : ℕ} (hk : 1 ≤ k)
    (hcop : ∀ a ∈ A, Nat.Coprime a m)
    (hlt : ∀ f : Fin k → ℕ, (∀ i, f i ∈ A) → (∏ i, f i) < m)
    {a : ℕ} (ha : a ∈ A) :
    a < m := by
  have hpow_lt : a ^ k < m := by simpa using hlt (fun _ ↦ a) (fun _ ↦ ha)
  rcases eq_or_ne m 1 with rfl | hm1
  · have ha0 : a = 0 := by
      by_contra hne
      have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (Nat.pos_of_ne_zero hne)
      omega
    omega
  · have ha0 : a ≠ 0 := fun h0 ↦ hm1 (by simpa [h0] using hcop a ha)
    exact lt_of_le_of_lt (Nat.le_self_pow (by omega) a) hpow_lt

/-- **Multiplicative-to-additive $B_k[1]$ transfer via cyclic unit discrete logarithm**:
if `1 ≤ k`, `g : (ZMod m)ˣ` generates `(ZMod m)ˣ`, `A : Finset ℕ` is a multiplicative $B_k[1]$
set whose elements are coprime to `m`, and every `k`-fold product of elements of `A` is `< m`,
then the discrete-log image of `A` under `natUnitDLog g` has cardinality `A.card` and is an
additive $B_k[1]$ set in `ZMod (orderOf g)`, `ℕ`, and `ℤ`. -/
theorem isAddSidonOfOrder_unitDLog {m k : ℕ} (hk : 1 ≤ k) {g : (ZMod m)ˣ}
    (hg : Subgroup.zpowers g = ⊤) {A : Finset ℕ}
    (hA : Set.IsMulSidonOfOrder (A : Set ℕ) k 1)
    (hcop : ∀ a ∈ A, Nat.Coprime a m)
    (hlt : ∀ f : Fin k → ℕ, (∀ i, f i ∈ A) → (∏ i, f i) < m) :
    (A.image (natUnitDLog g)).card = A.card ∧
      (A.image (fun a ↦ (natUnitDLog g a : ZMod (orderOf g)))).card = A.card ∧
      Set.IsAddSidonOfOrder
        ((A.image (fun a ↦ (natUnitDLog g a : ZMod (orderOf g))) :
          Finset (ZMod (orderOf g))) : Set (ZMod (orderOf g))) k 1 ∧
      Set.IsAddSidonOfOrder ((A.image (natUnitDLog g) : Finset ℕ) : Set ℕ) k 1 ∧
      Set.IsAddSidonOfOrder
        (((A.image (natUnitDLog g)).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) k 1 := by
  have ha_lt : ∀ a ∈ A, a < m := fun a ha ↦ lt_of_coprime_of_prod_lt hk hcop hlt ha
  refine isAddSidonOfOrder_of_nat_log hA (fun a _ ↦ natUnitDLog_lt g a) ?_ ?_
  · intro a ha b hb heq
    have haA : a ∈ A := Finset.mem_coe.mp ha
    have hbA : b ∈ A := Finset.mem_coe.mp hb
    have hca := hcop a haA
    have hcb := hcop b hbA
    dsimp only at heq
    rw [natUnitDLog_of_coprime g hca, natUnitDLog_of_coprime g hcb] at heq
    have hu : ZMod.unitOfCoprime a hca = ZMod.unitOfCoprime b hcb :=
      (zmodCast_unitDLog_eq_iff (hg ▸ Subgroup.mem_top _)
        (hg ▸ Subgroup.mem_top _)).mp heq
    have hval := congrArg (fun u : (ZMod m)ˣ ↦ (u : ZMod m).val) hu
    simpa [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (ha_lt a haA),
      ZMod.val_natCast_of_lt (ha_lt b hbA)] using hval
  · intro a b haA hbA hsum
    have hexp_mod : ((∑ i, natUnitDLog g (a i) : ℕ) : ZMod (orderOf g)) =
        ((∑ i, natUnitDLog g (b i) : ℕ) : ZMod (orderOf g)) := by push_cast; exact hsum
    have hpow_g : g ^ (∑ i, natUnitDLog g (a i)) = g ^ (∑ i, natUnitDLog g (b i)) :=
      pow_eq_pow_iff_modEq.mpr ((ZMod.natCast_eq_natCast_iff _ _ (orderOf g)).mp hexp_mod)
    have hcoe : ∀ c : Fin k → ℕ, (∀ i, c i ∈ A) →
        ((∏ i, c i : ℕ) : ZMod m) = ((g ^ (∑ i, natUnitDLog g (c i)) : (ZMod m)ˣ) : ZMod m) :=
      fun c hc ↦ by
        calc ((∏ i, c i : ℕ) : ZMod m) = ∏ i, (c i : ZMod m) := by push_cast; rfl
          _ = ∏ i, (g : ZMod m) ^ natUnitDLog g (c i) := Finset.prod_congr rfl fun i _ ↦
              (coe_pow_natUnitDLog hg (hcop (c i) (hc i))).symm
          _ = (g : ZMod m) ^ (∑ i, natUnitDLog g (c i)) :=
              Finset.prod_pow_eq_pow_sum Finset.univ _ _
          _ = ((g ^ (∑ i, natUnitDLog g (c i)) : (ZMod m)ˣ) : ZMod m) :=
              (Units.val_pow_eq_pow_val _ _).symm
    have hprod_zmod : ((∏ i, a i : ℕ) : ZMod m) = ((∏ i, b i : ℕ) : ZMod m) := by
      rw [hcoe a haA, hcoe b hbA, hpow_g]
    have hval := congrArg ZMod.val hprod_zmod
    rwa [ZMod.val_natCast_of_lt (hlt a haA), ZMod.val_natCast_of_lt (hlt b hbA)] at hval

end UnitDLogTransfer

/-! ### Explicit Generator `2` for `(ZMod (3 ^ r))ˣ` -/

section GeneratorTwoModThreePow

/-- `2` is coprime to `3 ^ r` for every `r : ℕ`. -/
theorem coprime_two_three_pow (r : ℕ) : Nat.Coprime 2 (3 ^ r) :=
  (by decide : Nat.Coprime 2 3).pow_right r

/-- The unit `2` in `(ZMod (3 ^ r))ˣ`. -/
@[expose]
def unitTwoThreePow (r : ℕ) : (ZMod (3 ^ r))ˣ :=
  ZMod.unitOfCoprime 2 (coprime_two_three_pow r)

/-- Definitional equality unfolding `unitTwoThreePow`. -/
theorem unitTwoThreePow_def (r : ℕ) :
    unitTwoThreePow r = ZMod.unitOfCoprime 2 (coprime_two_three_pow r) :=
  rfl

/-- The underlying residue of `unitTwoThreePow r` in `ZMod (3 ^ r)` is `2`. -/
@[simp]
theorem coe_unitTwoThreePow (r : ℕ) :
    ((unitTwoThreePow r : (ZMod (3 ^ r))ˣ) : ZMod (3 ^ r)) = 2 :=
  rfl

/-- At `r = 0`, `unitTwoThreePow 0 = 1`. -/
@[simp]
theorem unitTwoThreePow_zero : unitTwoThreePow 0 = 1 := by
  decide

/-- For `1 ≤ r`, the element `2` in `(ZMod (3 ^ r))ˣ` has multiplicative order
`2 * 3 ^ (r - 1)`. -/
theorem orderOf_unitTwoThreePow {r : ℕ} (hr : 1 ≤ r) :
    orderOf (unitTwoThreePow r) = 2 * 3 ^ (r - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hord_sq : orderOf ((unitTwoThreePow (n + 1)) ^ 2) = 3 ^ n := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, coe_unitTwoThreePow,
      show (2 : ZMod (3 ^ (n + 1))) ^ 2 = 1 + 3 by norm_num]
    exact ZMod.orderOf_one_add_prime Nat.prime_three (by decide) n
  rw [orderOf_pow] at hord_sq
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right
      (orderOf (unitTwoThreePow (n + 1))) 2) with h1 | h2
  · exfalso
    rw [h1, Nat.div_one] at hord_sq
    have hpow1 : (unitTwoThreePow (n + 1)) ^ (3 ^ n) = 1 := hord_sq ▸ pow_orderOf_eq_one _
    have hcoe1 : (2 : ZMod (3 ^ (n + 1))) ^ (3 ^ n) = 1 := by
      simpa [coe_unitTwoThreePow] using congrArg Units.val hpow1
    have hmod3 := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)) hcoe1
    rw [map_pow, map_ofNat, map_one, show (2 : ZMod 3) = -1 by decide,
      (Odd.pow (by decide) : Odd (3 ^ n)).neg_one_pow] at hmod3
    exact (by decide : (-1 : ZMod 3) ≠ 1) hmod3
  · have h2dvd : 2 ∣ orderOf (unitTwoThreePow (n + 1)) := h2 ▸ Nat.gcd_dvd_left _ _
    rw [h2] at hord_sq
    simpa [Nat.add_sub_cancel] using (show orderOf (unitTwoThreePow (n + 1)) = 2 * 3 ^ n by
      rw [← hord_sq, Nat.mul_div_cancel' h2dvd])

/-- For every `r : ℕ`, `2` generates the multiplicative group `(ZMod (3 ^ r))ˣ`. -/
theorem zpowers_unitTwoThreePow_eq_top (r : ℕ) :
    Subgroup.zpowers (unitTwoThreePow r) = ⊤ := by
  rcases r with _ | n
  · rw [Subgroup.eq_top_iff']
    intro u
    have hsub : Subsingleton (ZMod (3 ^ 0))ˣ := by rw [pow_zero]; infer_instance
    rw [Subsingleton.elim u 1]
    exact Subgroup.one_mem _
  · rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers,
      orderOf_unitTwoThreePow (Nat.succ_le_succ (Nat.zero_le n)),
      natCard_units_prime_pow Nat.prime_three (Nat.succ_le_succ (Nat.zero_le n))]

private lemma unitTwoThreePow_pow_eq {r e a : ℕ} (hcop : Nat.Coprime a (3 ^ r))
    (hmod : 2 ^ e ≡ a [MOD 3 ^ r]) :
    (unitTwoThreePow r) ^ e = ZMod.unitOfCoprime a hcop := by
  ext; push_cast; rw [coe_unitTwoThreePow, ZMod.coe_unitOfCoprime]
  have hcast := (ZMod.natCast_eq_natCast_iff (2 ^ e) a (3 ^ r)).mpr hmod
  rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
  exact hcast

/-- Concrete witness for `p = 3` at `r = 4` (`3 ^ 4 = 81`, generator `2`, modulus `54`):
the factor base `{5, 7}` maps under `natUnitDLog (unitTwoThreePow 4)` to `{16, 23}`,
forming a size-`2` additive $B_2[1]$-sequence in `ZMod 54`, `ℕ`, and `ℤ`. -/
theorem isAddSidonOfOrder_three_pow_four_witness :
    let g := unitTwoThreePow 4
    let A : Finset ℕ := {5, 7}
    orderOf g = 54 ∧ A.image (natUnitDLog g) = {16, 23} ∧ ({16, 23} : Finset ℕ).card = 2 ∧
      Set.IsAddSidonOfOrder (({16, 23} : Finset (ZMod 54)) : Set (ZMod 54)) 2 1 ∧
      Set.IsAddSidonOfOrder (({16, 23} : Finset ℕ) : Set ℕ) 2 1 ∧
      Set.IsAddSidonOfOrder (({16, 23} : Finset ℤ) : Set ℤ) 2 1 := by
  let g := unitTwoThreePow 4
  let A : Finset ℕ := {5, 7}
  have hord : orderOf g = 54 := by simpa using orderOf_unitTwoThreePow (r := 4) (by decide)
  have hcop5 : Nat.Coprime 5 (3 ^ 4) := by decide
  have hcop7 : Nat.Coprime 7 (3 ^ 4) := by decide
  have hcop : ∀ a ∈ A, Nat.Coprime a (3 ^ 4) := fun a ha ↦
    (Finset.mem_insert.mp ha).elim (· ▸ hcop5) fun h ↦ Finset.mem_singleton.mp h ▸ hcop7
  have htr := isAddSidonOfOrder_unitDLog (hk := by decide) (zpowers_unitTwoThreePow_eq_top 4)
    (isMulSidonOfOrder_of_pairwise_coprime (by decide) (pairwise_coprime_pair (by decide)) 2)
    hcop (fun f hf ↦ prod_lt_of_forall_mem_lt (by decide) (by decide) hf)
  have hlog5 : natUnitDLog g 5 = 23 := by
    rw [natUnitDLog_of_coprime g hcop5,
      ← unitTwoThreePow_pow_eq (e := 23) hcop5 (by norm_num [Nat.ModEq]),
      unitDLog_pow_of_lt (by omega)]
  have hlog7 : natUnitDLog g 7 = 16 := by
    rw [natUnitDLog_of_coprime g hcop7,
      ← unitTwoThreePow_pow_eq (e := 16) hcop7 (by norm_num [Nat.ModEq]),
      unitDLog_pow_of_lt (by omega)]
  have himg : A.image (natUnitDLog g) = {16, 23} := by rw [image_pair_eq hlog5 hlog7]; decide
  rw [hord] at htr
  have hw := addSidon_witness_of_image_pair himg htr
  exact ⟨hord, himg, by decide, hw.1, hw.2.1, hw.2.2⟩

end GeneratorTwoModThreePow

/-! ### Pairwise Coprime Factor-Base Transfers for Odd Prime Powers -/

section PairwiseCoprimePrimePowTransfers

/-- **Pairwise coprime factor-base construction in `ZMod (p ^ r)`**:
given a prime `p`, `1 ≤ r`, `1 ≤ k`, a generator `g : (ZMod (p ^ r))ˣ` with
`Subgroup.zpowers g = ⊤`, and a pairwise coprime set `B : Finset ℕ` of integers `≥ 2` coprime to
`p` satisfying `b ^ k < p ^ r` for all `b ∈ B`, the image of `B` under `natUnitDLog g` has
cardinality `B.card` and is an additive $B_k[1]$-set in `ZMod ((p - 1) * p ^ (r - 1))`, `ℕ`,
and `ℤ`. -/
theorem isAddSidonOfOrder_primePow_of_pairwise_coprime {p r k : ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {g : (ZMod (p ^ r))ˣ} (hg : Subgroup.zpowers g = ⊤)
    {B : Finset ℕ} (hge : ∀ b ∈ B, 2 ≤ b) (hcop : ∀ b ∈ B, Nat.Coprime b p)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (hlt : ∀ b ∈ B, b ^ k < p ^ r) :
    (B.image (natUnitDLog g)).card = B.card ∧
      (B.image (fun b ↦ (natUnitDLog g b : ZMod ((p - 1) * p ^ (r - 1))))).card = B.card ∧
      Set.IsAddSidonOfOrder
        ((B.image (fun b ↦ (natUnitDLog g b : ZMod ((p - 1) * p ^ (r - 1)))) :
          Finset (ZMod ((p - 1) * p ^ (r - 1)))) : Set (ZMod ((p - 1) * p ^ (r - 1)))) k 1 ∧
      Set.IsAddSidonOfOrder ((B.image (natUnitDLog g) : Finset ℕ) : Set ℕ) k 1 ∧
      Set.IsAddSidonOfOrder
        (((B.image (natUnitDLog g)).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) k 1 := by
  have hord : orderOf g = (p - 1) * p ^ (r - 1) := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, natCard_units_prime_pow hp hr]
  have hres := isAddSidonOfOrder_unitDLog hk hg
    (isMulSidonOfOrder_of_pairwise_coprime hge hpair k)
    (fun b hb ↦ (hcop b hb).pow_right r) (fun f hf ↦ prod_lt_of_forall_mem_lt hk hlt hf)
  rwa [hord] at hres

/-- Existential form of `isAddSidonOfOrder_primePow_of_pairwise_coprime` for any odd prime `p`,
using `ZMod.isCyclic_units_of_prime_pow` via `exists_generator_units_prime_pow`. -/
theorem exists_isAddSidonOfOrder_primePow_of_pairwise_coprime {p r k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {B : Finset ℕ} (hge : ∀ b ∈ B, 2 ≤ b) (hcop : ∀ b ∈ B, Nat.Coprime b p)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (hlt : ∀ b ∈ B, b ^ k < p ^ r) :
    ∃ A : Finset ℕ, A.card = B.card ∧
      (∀ a ∈ A, a < (p - 1) * p ^ (r - 1)) ∧
      Set.IsAddSidonOfOrder
        ((A.image (Nat.cast : ℕ → ZMod ((p - 1) * p ^ (r - 1))) :
          Finset (ZMod ((p - 1) * p ^ (r - 1)))) : Set (ZMod ((p - 1) * p ^ (r - 1)))) k 1 ∧
      Set.IsAddSidonOfOrder (A : Set ℕ) k 1 ∧
      Set.IsAddSidonOfOrder ((A.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) k 1 := by
  obtain ⟨g, hord, hg⟩ := exists_generator_units_prime_pow hp hp2 hr
  have hres := isAddSidonOfOrder_primePow_of_pairwise_coprime hp hr hk hg hge hcop hpair hlt
  refine ⟨B.image (natUnitDLog g), hres.1, fun a ha ↦ ?_, ?_, hres.2.2.2.1, hres.2.2.2.2⟩
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact hord ▸ natUnitDLog_lt g b
  · have himg : (B.image (natUnitDLog g)).image
        (Nat.cast : ℕ → ZMod ((p - 1) * p ^ (r - 1))) =
        B.image fun b ↦ (natUnitDLog g b : ZMod ((p - 1) * p ^ (r - 1))) := by
      rw [Finset.image_image]; rfl
    rw [himg]; exact hres.2.2.1

/-- Specialization of `isAddSidonOfOrder_primePow_of_pairwise_coprime` to `p = 3` and explicit
generator `g = unitTwoThreePow r` (`2`), producing a size-`B.card` additive $B_k[1]$-set in
`ZMod (2 * 3 ^ (r - 1))`, `ℕ`, and `ℤ`. -/
theorem isAddSidonOfOrder_threePow_of_pairwise_coprime {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) {B : Finset ℕ}
    (hge : ∀ b ∈ B, 2 ≤ b) (hcop : ∀ b ∈ B, Nat.Coprime b 3)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (hlt : ∀ b ∈ B, b ^ k < 3 ^ r) :
    (B.image (natUnitDLog (unitTwoThreePow r))).card = B.card ∧
      (B.image (fun b ↦ (natUnitDLog (unitTwoThreePow r) b : ZMod (2 * 3 ^ (r - 1))))).card =
        B.card ∧
      Set.IsAddSidonOfOrder
        ((B.image (fun b ↦ (natUnitDLog (unitTwoThreePow r) b : ZMod (2 * 3 ^ (r - 1)))) :
          Finset (ZMod (2 * 3 ^ (r - 1)))) : Set (ZMod (2 * 3 ^ (r - 1)))) k 1 ∧
      Set.IsAddSidonOfOrder
        ((B.image (natUnitDLog (unitTwoThreePow r)) : Finset ℕ) : Set ℕ) k 1 ∧
      Set.IsAddSidonOfOrder
        (((B.image (natUnitDLog (unitTwoThreePow r))).image (Nat.cast : ℕ → ℤ) :
          Finset ℤ) : Set ℤ) k 1 :=
  isAddSidonOfOrder_primePow_of_pairwise_coprime Nat.prime_three hr hk
    (zpowers_unitTwoThreePow_eq_top r) hge hcop hpair hlt

/-- Concrete non-prime pairwise-coprime witness for `p = 3` at `r = 4` (`3 ^ 4 = 81`, modulus `54`)
and `k = 2`: the factor base `{4, 5}` maps under `natUnitDLog (unitTwoThreePow 4)` to `{2, 23}`,
forming a size-`2` additive $B_2[1]$-sequence in `ZMod 54`, `ℕ`, and `ℤ`. -/
theorem isAddSidonOfOrder_threePow_four_five_witness :
    let g := unitTwoThreePow 4
    let B : Finset ℕ := {4, 5}
    B.image (natUnitDLog g) = {2, 23} ∧ ({2, 23} : Finset ℕ).card = 2 ∧
      Set.IsAddSidonOfOrder (({2, 23} : Finset (ZMod 54)) : Set (ZMod 54)) 2 1 ∧
      Set.IsAddSidonOfOrder (({2, 23} : Finset ℕ) : Set ℕ) 2 1 ∧
      Set.IsAddSidonOfOrder (({2, 23} : Finset ℤ) : Set ℤ) 2 1 := by
  let g := unitTwoThreePow 4
  let B : Finset ℕ := {4, 5}
  have hcop4 : Nat.Coprime 4 (3 ^ 4) := by decide
  have hcop5 : Nat.Coprime 5 (3 ^ 4) := by decide
  have hord : orderOf g = 54 := by simpa using orderOf_unitTwoThreePow (r := 4) (by decide)
  have hlog4 : natUnitDLog g 4 = 2 := by
    rw [natUnitDLog_of_coprime g hcop4,
      ← unitTwoThreePow_pow_eq (e := 2) hcop4 (by norm_num [Nat.ModEq]),
      unitDLog_pow_of_lt (by omega)]
  have hlog5 : natUnitDLog g 5 = 23 := by
    rw [natUnitDLog_of_coprime g hcop5,
      ← unitTwoThreePow_pow_eq (e := 23) hcop5 (by norm_num [Nat.ModEq]),
      unitDLog_pow_of_lt (by omega)]
  have himg : B.image (natUnitDLog g) = {2, 23} := image_pair_eq hlog4 hlog5
  have hw := addSidon_witness_of_image_pair himg
    (isAddSidonOfOrder_threePow_of_pairwise_coprime (r := 4) (k := 2) (B := B)
      (by decide) (by decide) (by decide) (by decide)
      (pairwise_coprime_pair (by decide)) (by decide))
  exact ⟨himg, by decide, hw.1, hw.2.1, hw.2.2⟩

end PairwiseCoprimePrimePowTransfers

end Papers.arxiv_2304_03988
