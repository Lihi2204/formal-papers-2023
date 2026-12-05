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
# Pairwise Coprime Factor Bases, Dyadic Discrete-Log Transfer, and Density Non-Improvement

This module formalizes the pairwise-coprime relaxation and factor-size comparison from the `Notes`
section of Igor S. Sergeev, *An explicit finite $B_k$-sequence* (`arXiv:2304.03988`, 2023-04-08
preprint):
1. Any finite set `B : Finset ℕ` of pairwise coprime integers `≥ 2` is a multiplicative $B_k[1]$-set
   in `ℕ` for every `k : ℕ` (`isMulSidonOfOrder_of_pairwise_coprime`).
2. Under the base-`5` dyadic discrete logarithm `natTwoPowUnitLog5 r` modulo `2 ^ r` (`3 ≤ r`), any
   odd pairwise coprime factor base `B` with `b ^ k < 2 ^ (r - 1)` for all `b ∈ B` maps injectively
   onto an additive $B_k[1]$-set in `ZMod (2 ^ (r - 2))`, `ℕ`, and `ℤ`
   (`isAddSidonOfOrder_twoPowUnitLog5_of_pairwise_coprime`, illustrated on `{5, 9}` at `r = 8` by
   `isAddSidonOfOrder_twoPowUnitLog5_five_nine_witness`).
3. Relaxing prime factor bases to pairwise coprime factor bases does not improve the maximum
   element size or bit-length bound: the `B.card`-th odd prime is at most `B.max' hB`
   (`nth_prime_le_max'_of_pairwise_coprime_odd`,
   `clog_nth_prime_pow_le_clog_max'_pow_of_pairwise_coprime_odd`).

## Main declarations

* Multiplicative $B_k[1]$ property of pairwise coprime sets:
  `isMulSidonOfOrder_of_pairwise_coprime`.
* Natural-number base-`5` dyadic discrete logarithm and additive $B_k[1]$ transfer:
  `natTwoPowUnitLog5`, `natTwoPowUnitLog5_def`, `natTwoPowUnitLog5_lt`,
  `natTwoPowUnitLog5_of_coprime`, `natTwoPowUnitLog5_of_not_coprime`,
  `isAddSidonOfOrder_twoPowUnitLog5_of_pairwise_coprime`,
  `isAddSidonOfOrder_twoPowUnitLog5_five_nine_witness`.
* Density and bit-length non-improvement bounds:
  `nth_prime_pred_le_max'_of_pairwise_coprime`, `nth_prime_le_max'_of_pairwise_coprime_odd`,
  `nth_prime_pow_le_max'_pow_of_pairwise_coprime_odd`,
  `clog_nth_prime_pow_le_clog_max'_pow_of_pairwise_coprime_odd`, `density_nonimprovement_witness`.

## Source correspondence

Notes (`{\bf Notes.}`) of `main.tex`:
* Pairwise coprime multiplicative $B_k[1]$-sets: `isMulSidonOfOrder_of_pairwise_coprime`.
* Dyadic discrete-log transfer for pairwise coprime factor bases:
  `natTwoPowUnitLog5`, `isAddSidonOfOrder_twoPowUnitLog5_of_pairwise_coprime`,
  `isAddSidonOfOrder_twoPowUnitLog5_five_nine_witness`.
* Prime-bound and bit-length density non-improvement:
  `nth_prime_pred_le_max'_of_pairwise_coprime`, `nth_prime_le_max'_of_pairwise_coprime_odd`,
  `nth_prime_pow_le_max'_pow_of_pairwise_coprime_odd`,
  `clog_nth_prime_pow_le_clog_max'_pow_of_pairwise_coprime_odd`, `density_nonimprovement_witness`.
-/

public section

namespace Papers.arxiv_2304_03988

open Finset

/-! ### Pairwise Coprime Multiplicative $B_k[1]$-Sets -/

section PairwiseCoprime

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

/-- Any finite set `B : Finset ℕ` of pairwise coprime integers `≥ 2` is a multiplicative
$B_k[1]$-set in `ℕ` for every `k : ℕ`. -/
theorem isMulSidonOfOrder_of_pairwise_coprime {B : Finset ℕ}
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

end PairwiseCoprime

/-! ### Pairwise Coprime Factor Bases Under `twoPowUnitLog5` -/

section TwoPowCoprimeTransfer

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
      (fun i ↦ Finset.mem_coe.mpr (haA i)) (fun i ↦ Finset.mem_coe.mpr (hbA i))).mp
      (hmul a b haA hbA hsum_z)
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

/-- Base-`5` discrete logarithm in `ZMod (2 ^ r)` of a natural number `a` coprime to `2 ^ r`,
defined via `twoPowUnitLog5 r (ZMod.unitOfCoprime a h)` and defaulting to `0` otherwise. -/
@[expose]
noncomputable def natTwoPowUnitLog5 (r a : ℕ) : ℕ := by
  classical exact if h : Nat.Coprime a (2 ^ r) then twoPowUnitLog5 r (ZMod.unitOfCoprime a h) else 0

/-- Definitional equality unfolding `natTwoPowUnitLog5`. -/
theorem natTwoPowUnitLog5_def (r a : ℕ) :
    natTwoPowUnitLog5 r a = by
      classical exact if h : Nat.Coprime a (2 ^ r) then twoPowUnitLog5 r (ZMod.unitOfCoprime a h)
        else 0 := rfl

/-- Every value of `natTwoPowUnitLog5 r a` is strictly less than `2 ^ (r - 2)`. -/
theorem natTwoPowUnitLog5_lt (r a : ℕ) : natTwoPowUnitLog5 r a < 2 ^ (r - 2) := by
  classical rw [natTwoPowUnitLog5_def]
  split_ifs with h
  · exact twoPowUnitLog5_lt (ZMod.unitOfCoprime a h)
  · exact Nat.two_pow_pos _

/-- Evaluation of `natTwoPowUnitLog5` when `Nat.Coprime a (2 ^ r)` holds. -/
theorem natTwoPowUnitLog5_of_coprime (r : ℕ) {a : ℕ} (ha : Nat.Coprime a (2 ^ r)) :
    natTwoPowUnitLog5 r a = twoPowUnitLog5 r (ZMod.unitOfCoprime a ha) := by
  classical rw [natTwoPowUnitLog5_def, dite_eq_left ha]

/-- Evaluation of `natTwoPowUnitLog5` when `Nat.Coprime a (2 ^ r)` fails. -/
@[simp]
theorem natTwoPowUnitLog5_of_not_coprime (r : ℕ) {a : ℕ} (ha : ¬ Nat.Coprime a (2 ^ r)) :
    natTwoPowUnitLog5 r a = 0 := by
  classical rw [natTwoPowUnitLog5_def, dite_eq_right]; exact fun h ↦ absurd h ha

private lemma twoPowUnitLog5_prod_mod {r : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (ZMod (2 ^ r))ˣ) :
    (twoPowUnitLog5 r (∏ i ∈ s, g i) : ZMod (2 ^ (r - 2))) =
      ∑ i ∈ s, (twoPowUnitLog5 r (g i) : ZMod (2 ^ (r - 2))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, twoPowUnitLog5_mul_mod, ih]

private lemma eq_of_zmod_two_pow_eq_or_neg {r x y : ℕ} (hr : 3 ≤ r)
    (hx0 : 0 < x) (hxlt : x < 2 ^ (r - 1)) (hy0 : 0 < y) (hylt : y < 2 ^ (r - 1))
    (hxy : (x : ZMod (2 ^ r)) = (y : ZMod (2 ^ r)) ∨
      (x : ZMod (2 ^ r)) = -(y : ZMod (2 ^ r))) :
    x = y := by
  have hpred_lt : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow_add : 2 ^ (r - 1) + 2 ^ (r - 1) = 2 ^ r := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hr1, pow_succ, mul_two]
  rcases hxy with hpos | hneg
  · have hval := congrArg ZMod.val hpos
    rwa [ZMod.val_natCast_of_lt (hxlt.trans hpred_lt),
      ZMod.val_natCast_of_lt (hylt.trans hpred_lt)] at hval
  · exfalso
    have hsum0 : ((x + y : ℕ) : ZMod (2 ^ r)) = 0 := by push_cast; rw [hneg, neg_add_cancel]
    have hle : 2 ^ r ≤ x + y := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff (x + y) (2 ^ r)).mp hsum0)
    omega

/-- **Pairwise coprime factor-base construction via `twoPowUnitLog5`**:
given any pairwise coprime set `B : Finset ℕ` of odd integers `≥ 2`, `3 ≤ r`, and `1 ≤ k` with
`b ^ k < 2 ^ (r - 1)` for all `b ∈ B`, the image of `B` under `natTwoPowUnitLog5 r` has
cardinality `B.card` and is an additive $B_k[1]$-set in `ZMod (2 ^ (r - 2))`, `ℕ`, and `ℤ`. -/
theorem isAddSidonOfOrder_twoPowUnitLog5_of_pairwise_coprime {B : Finset ℕ} {r k : ℕ}
    (hB : ∀ b ∈ B, 2 ≤ b ∧ b % 2 = 1) (hpair : (B : Set ℕ).Pairwise Nat.Coprime)
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hlt : ∀ b ∈ B, b ^ k < 2 ^ (r - 1)) :
    (B.image (natTwoPowUnitLog5 r)).card = B.card ∧
      (B.image (fun b ↦ (natTwoPowUnitLog5 r b : ZMod (2 ^ (r - 2))))).card = B.card ∧
      Set.IsAddSidonOfOrder
        ((B.image (fun b ↦ (natTwoPowUnitLog5 r b : ZMod (2 ^ (r - 2)))) :
          Finset (ZMod (2 ^ (r - 2)))) : Set (ZMod (2 ^ (r - 2)))) k 1 ∧
      Set.IsAddSidonOfOrder ((B.image (natTwoPowUnitLog5 r) : Finset ℕ) : Set ℕ) k 1 ∧
      Set.IsAddSidonOfOrder
        (((B.image (natTwoPowUnitLog5 r)).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) k 1 := by
  have hcop : ∀ b ∈ B, Nat.Coprime b (2 ^ r) := fun b hb ↦
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (hB b hb).2)).pow_right r
  have hb_lt_pred : ∀ b ∈ B, b < 2 ^ (r - 1) := fun b hb ↦
    lt_of_le_of_lt (Nat.le_self_pow (by omega) b) (hlt b hb)
  have hMul : Set.IsMulSidonOfOrder (B : Set ℕ) k 1 :=
    isMulSidonOfOrder_of_pairwise_coprime (fun b hb ↦ (hB b hb).1) hpair k
  refine isAddSidonOfOrder_of_nat_log hMul (fun b _ ↦ natTwoPowUnitLog5_lt r b) ?_ ?_
  · intro a ha b hb heq
    have haB : a ∈ B := Finset.mem_coe.mp ha
    have hbB : b ∈ B := Finset.mem_coe.mp hb
    have hca := hcop a haB
    have hcb := hcop b hbB
    dsimp only at heq
    rw [natTwoPowUnitLog5_of_coprime r hca, natTwoPowUnitLog5_of_coprime r hcb] at heq
    have hlog_eq : twoPowUnitLog5 r (ZMod.unitOfCoprime a hca) =
        twoPowUnitLog5 r (ZMod.unitOfCoprime b hcb) := by
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (twoPowUnitLog5_lt _),
        ZMod.val_natCast_of_lt (twoPowUnitLog5_lt _)] at hval
    have hcast_eq := (twoPowUnitLog5_eq_iff _ _).mp hlog_eq |>.imp
      (fun h1 ↦ by simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val h1)
      (fun h1 ↦ by simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val h1)
    exact eq_of_zmod_two_pow_eq_or_neg hr (by have := (hB a haB).1; omega) (hb_lt_pred a haB)
      (by have := (hB b hbB).1; omega) (hb_lt_pred b hbB) hcast_eq
  · intro a b haB hbB hsum
    let ua : Fin k → (ZMod (2 ^ r))ˣ := fun i ↦ ZMod.unitOfCoprime (a i) (hcop (a i) (haB i))
    let ub : Fin k → (ZMod (2 ^ r))ˣ := fun i ↦ ZMod.unitOfCoprime (b i) (hcop (b i) (hbB i))
    have hlog_sum : (twoPowUnitLog5 r (∏ i, ua i) : ZMod (2 ^ (r - 2))) =
        (twoPowUnitLog5 r (∏ i, ub i) : ZMod (2 ^ (r - 2))) := by
      rw [twoPowUnitLog5_prod_mod, twoPowUnitLog5_prod_mod]
      calc ∑ i, (twoPowUnitLog5 r (ua i) : ZMod (2 ^ (r - 2)))
          = ∑ i, (natTwoPowUnitLog5 r (a i) : ZMod (2 ^ (r - 2))) := Finset.sum_congr rfl
              fun i _ ↦ by dsimp only [ua]; rw [natTwoPowUnitLog5_of_coprime r (hcop _ (haB i))]
        _ = ∑ i, (natTwoPowUnitLog5 r (b i) : ZMod (2 ^ (r - 2))) := hsum
        _ = ∑ i, (twoPowUnitLog5 r (ub i) : ZMod (2 ^ (r - 2))) := Finset.sum_congr rfl
              fun i _ ↦ by dsimp only [ub]; rw [natTwoPowUnitLog5_of_coprime r (hcop _ (hbB i))]
    have hlog_eq : twoPowUnitLog5 r (∏ i, ua i) = twoPowUnitLog5 r (∏ i, ub i) := by
      have hval := congrArg ZMod.val hlog_sum
      rwa [ZMod.val_natCast_of_lt (twoPowUnitLog5_lt _),
        ZMod.val_natCast_of_lt (twoPowUnitLog5_lt _)] at hval
    have hpa : ((∏ i, ua i : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) =
        ((∏ i, a i : ℕ) : ZMod (2 ^ r)) := by push_cast; simp [ua]
    have hpb : ((∏ i, ub i : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) =
        ((∏ i, b i : ℕ) : ZMod (2 ^ r)) := by push_cast; simp [ub]
    have hprod_zmod := (twoPowUnitLog5_eq_iff _ _).mp hlog_eq |>.imp
      (fun h1 ↦ by have hc := congrArg Units.val h1; rwa [hpa, hpb] at hc)
      (fun h1 ↦ by have hc := congrArg Units.val h1; rwa [Units.val_neg, hpa, hpb] at hc)
    exact eq_of_zmod_two_pow_eq_or_neg hr
      (Finset.prod_pos fun i _ ↦ by have := (hB (a i) (haB i)).1; omega)
      (prod_lt_of_forall_mem_lt hk hlt haB)
      (Finset.prod_pos fun i _ ↦ by have := (hB (b i) (hbB i)).1; omega)
      (prod_lt_of_forall_mem_lt hk hlt hbB) hprod_zmod

/-- Concrete pairwise-coprime non-prime witness for `twoPowUnitLog5` at `r = 8`
(`2 ^ 8 = 256`, modulus `64`) and `k = 2`: the factor base `{5, 9}` maps to `{1, 6}`, forming
a size-`2` additive $B_2[1]$-sequence in `ZMod 64`, `ℕ`, and `ℤ`. -/
theorem isAddSidonOfOrder_twoPowUnitLog5_five_nine_witness :
    let B : Finset ℕ := {5, 9}
    B.image (natTwoPowUnitLog5 8) = {1, 6} ∧ ({1, 6} : Finset ℕ).card = 2 ∧
      Set.IsAddSidonOfOrder (({1, 6} : Finset (ZMod 64)) : Set (ZMod 64)) 2 1 ∧
      Set.IsAddSidonOfOrder (({1, 6} : Finset ℕ) : Set ℕ) 2 1 ∧
      Set.IsAddSidonOfOrder (({1, 6} : Finset ℤ) : Set ℤ) 2 1 := by
  let B : Finset ℕ := {5, 9}
  have hcop5 : Nat.Coprime 5 (2 ^ 8) := by decide
  have hcop9 : Nat.Coprime 9 (2 ^ 8) := by decide
  have h5 : (ZMod.unitFive (n := 8) : (ZMod (2 ^ 8))ˣ) = ZMod.unitOfCoprime 5 hcop5 := by
    ext; simp [ZMod.coe_unitFive, ZMod.coe_unitOfCoprime]
  have h9 : (ZMod.unitFive (n := 8) : (ZMod (2 ^ 8))ˣ) ^ 6 = ZMod.unitOfCoprime 9 hcop9 := by
    ext; push_cast; rw [ZMod.coe_unitFive, ZMod.coe_unitOfCoprime]
    have hc := (ZMod.natCast_eq_natCast_iff (5 ^ 6) 9 (2 ^ 8)).mpr (by norm_num [Nat.ModEq])
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc; exact hc
  have hlog5 : natTwoPowUnitLog5 8 5 = 1 := by
    rw [natTwoPowUnitLog5_of_coprime 8 hcop5, ← h5, twoPowUnitLog5_unitFive (by decide)]
  have hlog9 : natTwoPowUnitLog5 8 9 = 6 := by
    rw [natTwoPowUnitLog5_of_coprime 8 hcop9, ← h9, twoPowUnitLog5_unitFive_pow (by decide)]
  have himg : B.image (natTwoPowUnitLog5 8) = {1, 6} := image_pair_eq hlog5 hlog9
  have hw := addSidon_witness_of_image_pair himg
    (isAddSidonOfOrder_twoPowUnitLog5_of_pairwise_coprime (B := B) (r := 8) (k := 2)
      (by decide) (pairwise_coprime_pair (by decide)) (by decide) (by decide) (by decide))
  exact ⟨himg, by decide, hw.1, hw.2.1, hw.2.2⟩

end TwoPowCoprimeTransfer

/-! ### Density Non-Improvement for Pairwise Coprime Factor Bases -/

section DensityNonImprovement

private lemma minFac_image_spec {B : Finset ℕ} (hB : B.Nonempty)
    (hge : ∀ b ∈ B, 2 ≤ b) (hpair : (B : Set ℕ).Pairwise Nat.Coprime) :
    (B.image Nat.minFac).card = B.card ∧ (B.image Nat.minFac).Nonempty ∧
      (∀ q ∈ B.image Nat.minFac, q.Prime) ∧ (∀ q ∈ B.image Nat.minFac, q ≤ B.max' hB) := by
  have hinj : (B : Set ℕ).InjOn Nat.minFac := fun a ha b hb heq ↦ by
    by_contra hne
    have hp : (Nat.minFac a).Prime :=
      Nat.minFac_prime (by have := hge a (Finset.mem_coe.mp ha); omega)
    have hdvd := Nat.dvd_gcd (Nat.minFac_dvd a) (heq ▸ Nat.minFac_dvd b)
    rw [(hpair ha hb hne).gcd_eq_one] at hdvd
    exact hp.not_dvd_one hdvd
  refine ⟨Finset.card_image_of_injOn hinj, hB.image Nat.minFac, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.minFac_prime (by have := hge b hbB; omega)
  · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hq
    exact (Nat.minFac_le (by have := hge b hbB; omega)).trans (Finset.le_max' B b hbB)

private lemma nth_prime_le_of_finset_prime {S : Finset ℕ} {M : ℕ}
    (hS_ne : S.Nonempty) (hS_prime : ∀ q ∈ S, q.Prime) (hS_le : ∀ q ∈ S, q ≤ M) :
    Nat.nth Nat.Prime (S.card - 1) ≤ M := by
  let T : Finset ℕ := S.image (Nat.count Nat.Prime)
  have hT_card : T.card = S.card := Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ hcnt ↦ by
    rw [← Nat.nth_count (hS_prime q₁ (Finset.mem_coe.mp hq₁)),
      ← Nat.nth_count (hS_prime q₂ (Finset.mem_coe.mp hq₂)), hcnt]
  obtain ⟨m, hmT, hm_ge⟩ : ∃ m ∈ T, S.card - 1 ≤ m := by
    by_contra hnot
    push Not at hnot
    have hle := (Finset.card_le_card fun m hm ↦ Finset.mem_range.mpr (hnot m hm)).trans_eq
      (Finset.card_range (S.card - 1))
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    omega
  obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hmT
  have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime hm_ge
  rw [Nat.nth_count (hS_prime q hqS)] at hmono
  exact hmono.trans (hS_le q hqS)

/-- **General density non-improvement**: for any nonempty finite set `B : Finset ℕ` of pairwise
coprime integers `≥ 2`, the `(B.card - 1)`-th prime (0-indexed) satisfies
`Nat.nth Nat.Prime (B.card - 1) ≤ B.max' hB`. -/
theorem nth_prime_pred_le_max'_of_pairwise_coprime {B : Finset ℕ} (hB : B.Nonempty)
    (hge : ∀ b ∈ B, 2 ≤ b) (hpair : (B : Set ℕ).Pairwise Nat.Coprime) :
    Nat.nth Nat.Prime (B.card - 1) ≤ B.max' hB := by
  obtain ⟨hP_card, hP_ne, hP_prime, hP_le⟩ := minFac_image_spec hB hge hpair
  simpa [hP_card] using nth_prime_le_of_finset_prime hP_ne hP_prime hP_le

/-- **Odd factor-base density non-improvement**: for any nonempty finite set `B : Finset ℕ` of odd
pairwise coprime integers `≥ 2`, the `B.card`-th prime (i.e. the `B.card`-th odd prime, since
`Nat.nth Nat.Prime 0 = 2`) satisfies `Nat.nth Nat.Prime B.card ≤ B.max' hB`. -/
theorem nth_prime_le_max'_of_pairwise_coprime_odd {B : Finset ℕ} (hB : B.Nonempty)
    (hge : ∀ b ∈ B, 2 ≤ b) (hodd : ∀ b ∈ B, Odd b)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) :
    Nat.nth Nat.Prime B.card ≤ B.max' hB := by
  obtain ⟨hP_card, _, hP_prime, hP_le⟩ := minFac_image_spec hB hge hpair
  have h2_notMem : 2 ∉ B.image Nat.minFac := fun h2 ↦ by
    obtain ⟨b, hbB, hb2⟩ := Finset.mem_image.mp h2
    exact (Nat.not_even_iff_odd.mpr (hodd b hbB))
      (even_iff_two_dvd.mpr (hb2 ▸ Nat.minFac_dvd b))
  let S : Finset ℕ := insert 2 (B.image Nat.minFac)
  have hS_card : S.card = B.card + 1 := by
    rw [Finset.card_insert_of_notMem h2_notMem, hP_card]
  have hle := nth_prime_le_of_finset_prime ⟨2, Finset.mem_insert_self 2 _⟩
    (fun q hq ↦ (Finset.mem_insert.mp hq).elim (· ▸ Nat.prime_two) (hP_prime q))
    (fun q hq ↦ (Finset.mem_insert.mp hq).elim
      (fun h2 ↦ h2 ▸ by obtain ⟨b₀, hb₀⟩ := hB; exact (hge b₀ hb₀).trans (Finset.le_max' B b₀ hb₀))
      (hP_le q))
  rwa [hS_card, Nat.add_sub_cancel] at hle

/-- Power bound for odd pairwise coprime factor bases:
`(Nat.nth Nat.Prime B.card) ^ k ≤ (B.max' hB) ^ k`. -/
theorem nth_prime_pow_le_max'_pow_of_pairwise_coprime_odd {B : Finset ℕ} (hB : B.Nonempty)
    (hge : ∀ b ∈ B, 2 ≤ b) (hodd : ∀ b ∈ B, Odd b)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (k : ℕ) :
    Nat.nth Nat.Prime B.card ^ k ≤ (B.max' hB) ^ k :=
  Nat.pow_le_pow_left (nth_prime_le_max'_of_pairwise_coprime_odd hB hge hodd hpair) k

/-- Bit-length non-improvement for odd pairwise coprime factor bases:
`Nat.clog 2 (Nat.nth Nat.Prime B.card ^ k) ≤ Nat.clog 2 ((B.max' hB) ^ k)`. -/
theorem clog_nth_prime_pow_le_clog_max'_pow_of_pairwise_coprime_odd {B : Finset ℕ}
    (hB : B.Nonempty) (hge : ∀ b ∈ B, 2 ≤ b) (hodd : ∀ b ∈ B, Odd b)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (k : ℕ) :
    Nat.clog 2 (Nat.nth Nat.Prime B.card ^ k) ≤ Nat.clog 2 ((B.max' hB) ^ k) :=
  Nat.clog_mono_right 2
    (nth_prime_pow_le_max'_pow_of_pairwise_coprime_odd hB hge hodd hpair k)

/-- Concrete sharpness and comparison witness for density non-improvement:
* `{5, 9}` (odd, non-prime pairwise coprime, size `2`, max `9`) satisfies
  `Nat.nth Nat.Prime 2 = 5 ≤ 9` and `Nat.clog 2 (5 ^ 2) = 5 ≤ 7 = Nat.clog 2 (9 ^ 2)`;
* `{3}` achieves equality `Nat.nth Nat.Prime 1 = 3`;
* `{2}` (not odd) satisfies `Nat.nth Nat.Prime (({2} : Finset ℕ).card - 1) = 2 ≤ 2` while
  `¬ Nat.nth Nat.Prime ({2} : Finset ℕ).card ≤ 2`. -/
theorem density_nonimprovement_witness :
    Nat.nth Nat.Prime ({5, 9} : Finset ℕ).card ≤ ({5, 9} : Finset ℕ).max' (by decide) ∧
      Nat.clog 2 (Nat.nth Nat.Prime ({5, 9} : Finset ℕ).card ^ 2) ≤
        Nat.clog 2 ((({5, 9} : Finset ℕ).max' (by decide)) ^ 2) ∧
      Nat.nth Nat.Prime ({3} : Finset ℕ).card = ({3} : Finset ℕ).max' (by decide) ∧
      Nat.nth Nat.Prime (({2} : Finset ℕ).card - 1) ≤ ({2} : Finset ℕ).max' (by decide) ∧
      ¬ Nat.nth Nat.Prime ({2} : Finset ℕ).card ≤ ({2} : Finset ℕ).max' (by decide) := by
  have h59 := nth_prime_le_max'_of_pairwise_coprime_odd (B := {5, 9}) (by decide)
    (by decide) (by decide) (pairwise_coprime_pair (by decide))
  have h59_clog := clog_nth_prime_pow_le_clog_max'_pow_of_pairwise_coprime_odd (B := {5, 9})
    (by decide) (by decide) (by decide) (pairwise_coprime_pair (by decide)) 2
  have h3 : Nat.nth Nat.Prime ({3} : Finset ℕ).card = ({3} : Finset ℕ).max' (by decide) := by
    rw [show ({3} : Finset ℕ).card = 1 by decide, show ({3} : Finset ℕ).max' (by decide) = 3 by
      decide, Nat.nth_prime_one_eq_three]
  have h2_pred := nth_prime_pred_le_max'_of_pairwise_coprime (B := {2}) (by decide) (by decide)
    (by simp [Finset.coe_singleton])
  have h2_not : ¬ Nat.nth Nat.Prime ({2} : Finset ℕ).card ≤
      ({2} : Finset ℕ).max' (by decide) := by
    rw [show ({2} : Finset ℕ).card = 1 by decide, show ({2} : Finset ℕ).max' (by decide) = 2 by
      decide, Nat.nth_prime_one_eq_three]
    decide
  exact ⟨h59, h59_clog, h3, h2_pred, h2_not⟩

end DensityNonImprovement

end Papers.arxiv_2304_03988
