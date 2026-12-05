module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danielle Bowerman, Nicholas Fleece, Matt
   Insall, "Introducing n-Magic Groups and Characterizing 3-Magic Finitely Generated Abelian
   Groups", arXiv:2308.01858 (v1), https://arxiv.org/abs/2308.01858v1
   (DOI: 10.32037/agta-2025-014). Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01858.SylowTwoDecomposition

import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Classification of `3`-Magic Finitely Generated Abelian Groups

This module completes the proof of Theorem 3.1 of Danielle Bowerman, Nicholas Fleece, and Matt
Insall, *Introducing `n`-Magic Groups and Characterizing `3`-Magic Finitely Generated Abelian
Groups* (`arXiv:2308.01858v1`), establishing the even-order non-`2`-group classification
(Theorem 3.1(2)(b)) and assembling the full classification of `3`-magic finitely generated
abelian groups.

## Main declarations

* `isMagic_three_iff_of_even_not_isPGroup_two`: classification of `3`-magic finite abelian groups
  of even order that are not `2`-groups (Theorem 3.1(2)(b)).
* `isMagic_three_fg_abelian_characterization`: the full nested characterization of `3`-magic
  finitely generated abelian groups matching Theorem 3.1.
* `isMagic_three_fg_abelian_iff`: single closed-form biconditional characterization of `3`-magic
  finitely generated abelian groups.

## Source correspondence

* Theorem 3.1(2)(b): `isMagic_three_iff_of_even_not_isPGroup_two`.
* Theorem 3.1: `isMagic_three_fg_abelian_characterization`,
  `isMagic_three_fg_abelian_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01858

private def multZModCast' {m n : ℕ} (h : m = n) :
    Multiplicative (ZMod m) ≃* Multiplicative (ZMod n) :=
  h ▸ MulEquiv.refl _

private theorem multZModCast'_symm_apply {m n : ℕ} (h : m = n)
    (x : Multiplicative (ZMod m)) :
    multZModCast' h.symm (multZModCast' h x) = x := by
  cases h
  rfl

private theorem multZModCast'_apply_symm {m n : ℕ} (h : m = n)
    (y : Multiplicative (ZMod n)) :
    multZModCast' h (multZModCast' h.symm y) = y := by
  cases h
  rfl

private theorem mult_zmod_sq_eq_one_of_eq_two' {m : ℕ} (hm : m = 2)
    (z : Multiplicative (ZMod m)) : z ^ 2 = 1 := by
  subst hm
  apply Multiplicative.toAdd.injective
  have h2 : ∀ a : ZMod 2, 2 • a = 0 := by decide
  simpa using h2 z.toAdd

/-! ### Even-order non-`2`-group classification (Theorem 3.1(2)(b)) -/

private theorem exists_prime_dvd_card_ne_two {G : Type*} [Group G] [Finite G]
    (hnot2 : ¬ IsPGroup 2 G) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card G ∧ q ≠ 2 := by
  rw [isPGroup_iff_primeFactors_card_subset (by decide)] at hnot2
  obtain ⟨q, hq_mem, hq_not2⟩ := Finset.not_subset.mp hnot2
  refine ⟨q, Nat.prime_of_mem_primeFactors hq_mem, Nat.dvd_of_mem_primeFactors hq_mem, ?_⟩
  intro hq2
  subst hq2
  exact hq_not2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩)

private theorem isMagic_three_of_cyclic_order_ge_nine {G : Type*} [Group G] [Finite G]
    (x : G) (hx : 9 ≤ orderOf x) :
    IsMagic G 3 := by
  refine isMagic_of_subgroup (Subgroup.zpowers x) ?_
  rw [isMagic_three_iff_nine_le_card_of_isCyclic, Nat.card_zpowers]
  exact hx

/-- Classification of `3`-magic finite abelian groups of even order that are not `2`-groups
(Theorem 3.1(2)(b)). -/
theorem isMagic_three_iff_of_even_not_isPGroup_two {G : Type*} [CommGroup G] [Finite G]
    (heven : Even (Nat.card G)) (hnot2 : ¬ IsPGroup 2 G) {l : ℕ} {α : ℕ → ℕ}
    (hα : IsSylowTwoExponents G l α) :
    IsMagic G 3 ↔
      (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∨
      (∃ i : ℕ, 2 ≤ i ∧ α i ≠ 0) ∨
      9 ∣ Nat.card G := by
  classical
  obtain ⟨hα_zero, P, ⟨ψ⟩⟩ := (isSylowTwoExponents_def G l α).mp hα
  have h2_dvd : 2 ∣ Nat.card G := even_iff_two_dvd.mp heven
  constructor
  · intro hMagic
    by_cases hp5 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G
    · exact Or.inl hp5
    by_cases hα2 : ∃ i : ℕ, 2 ≤ i ∧ α i ≠ 0
    · exact Or.inr (Or.inl hα2)
    refine Or.inr (Or.inr ?_)
    by_contra hnot9
    have hα_le1 : ∀ i : ℕ, 2 ≤ i → α i = 0 := by
      intro i hi
      by_contra hne
      exact hα2 ⟨i, hi, hne⟩
    have hP_sq : ∀ y : (P : Type _), y ^ 2 = 1 := by
      intro y
      apply ψ.injective
      rw [map_pow, map_one]
      funext i j
      have hj := j.isLt
      have hi1 : i.val + 1 = 1 := by
        by_contra hne
        have := hα_le1 (i.val + 1) (by omega)
        omega
      exact mult_zmod_sq_eq_one_of_eq_two' (by rw [hi1]; norm_num) (ψ y i j)
    obtain ⟨ι, hι, p, hp, e, he, ⟨φ⟩⟩ := exists_mulEquiv_pi_primePow G
    have hcard_G : Nat.card G = ∏ j : ι, p j ^ e j := by
      rw [Nat.card_congr φ.toEquiv, Nat.card_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have : NeZero (p j ^ e j) := ⟨pow_ne_zero _ (hp j).ne_zero⟩
      rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod (p j ^ e j))), Nat.card_zmod]
    have hp_cases : ∀ j : ι, p j = 2 ∨ p j = 3 := by
      intro j
      have hdvd : p j ∣ Nat.card G := by
        rw [hcard_G]
        exact (dvd_pow_self (p j) (by have := he j; omega)).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      have hge := (hp j).two_le
      have hlt5 : p j < 5 := by
        by_contra hge5
        exact hp5 ⟨p j, hp j, by omega, hdvd⟩
      interval_cases hval : p j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (by simpa [hval] using hp j : Nat.Prime 4) (by decide)
    have he_eq_one : ∀ j : ι, e j = 1 := by
      intro j
      rcases hp_cases j with hp2 | hp3
      · by_contra hne1
        have he2 : 2 ≤ e j := by have := he j; omega
        have hne_pow : NeZero (2 ^ e j) := ⟨pow_ne_zero _ (by decide)⟩
        let x₀ : Multiplicative (ZMod (2 ^ e j)) := Multiplicative.ofAdd 1
        let y₀ : Multiplicative (ZMod (2 ^ e j)) := x₀ ^ (2 ^ (e j - 2))
        have hy4 : y₀ ^ 4 = 1 := by
          dsimp [y₀]
          rw [← pow_mul]
          have hexp : 2 ^ (e j - 2) * 4 = 2 ^ e j := by
            calc
              2 ^ (e j - 2) * 4 = 2 ^ (e j - 2) * 2 ^ 2 := by norm_num
              _ = 2 ^ (e j - 2 + 2) := (pow_add 2 _ _).symm
              _ = 2 ^ e j := by congr 1; omega
          rw [hexp]
          apply Multiplicative.toAdd.injective
          simp [x₀]
        have hy2 : y₀ ^ 2 ≠ 1 := by
          intro h2
          dsimp [y₀] at h2
          rw [← pow_mul] at h2
          have hexp : 2 ^ (e j - 2) * 2 = 2 ^ (e j - 1) := by
            calc
              2 ^ (e j - 2) * 2 = 2 ^ (e j - 2) * 2 ^ 1 := by ring
              _ = 2 ^ (e j - 2 + 1) := (pow_add 2 _ _).symm
              _ = 2 ^ (e j - 1) := by congr 1; omega
          rw [hexp] at h2
          have hadd : ((2 ^ (e j - 1) : ℕ) : ZMod (2 ^ e j)) = 0 := by
            have := congrArg Multiplicative.toAdd h2
            simpa [x₀] using this
          rw [ZMod.natCast_eq_zero_iff] at hadd
          have hlt : 2 ^ (e j - 1) < 2 ^ e j :=
            Nat.pow_lt_pow_right (by decide) (by omega)
          exact absurd (Nat.le_of_dvd (pow_pos (by decide) _) hadd) (by omega)
        let f : ∀ k : ι, Multiplicative (ZMod (p k ^ e k)) :=
          fun k ↦ if h : k = j then h ▸ multZModCast' (by rw [hp2]) y₀ else 1
        let g : G := φ.symm f
        have hg4 : g ^ 4 = 1 := by
          apply φ.injective
          rw [map_pow, map_one, φ.apply_symm_apply]
          funext k
          dsimp [f]
          split_ifs with h
          · subst h
            rw [← map_pow, hy4, map_one]
          · simp
        have hg2 : g ^ 2 ≠ 1 := by
          intro hg2
          have hf2 : f ^ 2 = 1 := by
            have := congrArg φ hg2
            simpa [g] using this
          have hkj := congrFun hf2 j
          simp only [Pi.pow_apply, Pi.one_apply] at hkj
          have hfj : f j = multZModCast' (by rw [hp2]) y₀ := by
            dsimp [f]
            split_ifs with h
            · rfl
            · exact absurd rfl h
          rw [hfj, ← map_pow] at hkj
          exact hy2 ((multZModCast' (by rw [hp2])).injective (hkj.trans (map_one _).symm))
        have hzp : IsPGroup 2 (Subgroup.zpowers g) := by
          rintro ⟨z, hz⟩
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
          refine ⟨2, Subtype.ext ?_⟩
          change (g ^ m) ^ 4 = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg4, one_zpow]
        have hleP : Subgroup.zpowers g ≤ P := hzp.le_sylow_of_normal P
        have hgP : g ∈ P := hleP (Subgroup.mem_zpowers g)
        exact hg2 (congrArg Subtype.val (hP_sq ⟨g, hgP⟩))
      · by_contra hne1
        have he2 : 2 ≤ e j := by have := he j; omega
        have hdvd9 : 9 ∣ Nat.card G := by
          rw [hcard_G]
          have h9 : 9 ∣ p j ^ e j := by
            rw [hp3]
            exact (by norm_num : 9 ∣ 3 ^ 2).trans (Nat.pow_dvd_pow 3 he2)
          exact h9.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
        exact hnot9 hdvd9
    obtain ⟨q, hq_prime, hq_dvd, hq_ne2⟩ := exists_prime_dvd_card_ne_two hnot2
    have hq_lt5 : q < 5 := by
      by_contra hge5
      exact hp5 ⟨q, hq_prime, by omega, hq_dvd⟩
    have hq3 : q = 3 := by
      have := hq_prime.two_le
      interval_cases q <;> first | rfl | contradiction
    have h3_dvd : 3 ∣ Nat.card G := hq3 ▸ hq_dvd
    have hex3 : ∃ j : ι, p j = 3 := by
      by_contra hno3
      have hprod_two : ∏ j : ι, p j ^ e j = 2 ^ Fintype.card ι := by
        have hterm : ∀ j : ι, p j ^ e j = 2 := by
          intro j
          have hp2j : p j = 2 := (hp_cases j).resolve_right (fun hp3 ↦ hno3 ⟨j, hp3⟩)
          rw [hp2j, he_eq_one j, pow_one]
        simp [hterm]
      rw [hcard_G, hprod_two] at h3_dvd
      have h3_dvd_2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_dvd
      exact absurd (Nat.le_of_dvd (by decide) h3_dvd_2) (by decide)
    obtain ⟨j₃, hj₃⟩ := hex3
    have hj₃_uniq : ∀ j : ι, p j = 3 → j = j₃ := by
      intro j hj
      by_contra hne
      have hdvd9 : 9 ∣ Nat.card G := by
        rw [hcard_G, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _
            (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₃⟩),
          hj, hj₃, he_eq_one j, he_eq_one j₃, ← mul_assoc]
        exact dvd_mul_right 9 _
      exact hnot9 hdvd9
    let ι₂ := {j : ι // j ≠ j₃}
    let e₂₃ : (∀ j : ι, Multiplicative (ZMod (p j ^ e j))) ≃*
        (∀ k : ι₂, Multiplicative (ZMod 2)) × Multiplicative (ZMod 3) :=
      { toFun := fun f ↦
          (fun k ↦
            have hpk : p k.1 = 2 := (hp_cases k.1).resolve_right (fun h ↦ k.2 (hj₃_uniq k.1 h))
            multZModCast' (by rw [hpk, he_eq_one k.1, pow_one]) (f k.1),
           multZModCast' (by rw [hj₃, he_eq_one j₃, pow_one]) (f j₃))
        invFun := fun q j ↦
          if h : j = j₃ then
            multZModCast' (by rw [h, hj₃, he_eq_one j₃, pow_one]) q.2
          else
            have hpj : p j = 2 := (hp_cases j).resolve_right (fun hp3 ↦ h (hj₃_uniq j hp3))
            multZModCast' (by rw [hpj, he_eq_one j, pow_one]) (q.1 ⟨j, h⟩)
        left_inv := fun f ↦ by
          funext j
          dsimp
          split_ifs with h
          · subst h
            exact multZModCast'_symm_apply _ _
          · exact multZModCast'_symm_apply _ _
        right_inv := fun ⟨g, z⟩ ↦ by
          refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) ?_
          · dsimp
            split_ifs with h
            · exact absurd h hj
            · exact multZModCast'_apply_symm _ _
          · dsimp
            split_ifs with h
            · exact multZModCast'_apply_symm _ _
            · exact absurd rfl h
        map_mul' := fun f₁ f₂ ↦ by
          refine Prod.ext (funext fun k ↦ ?_) ?_
          · exact map_mul (multZModCast' _) _ _
          · exact map_mul (multZModCast' _) _ _ }
    refine not_isMagic_three_prod_zmod_three_of_sq_eq_one (fun g ↦ ?_)
      (hMagic.of_mulEquiv (φ.trans e₂₃))
    funext k
    exact mult_zmod_sq_eq_one_of_eq_two' rfl (g k)
  · rintro (⟨p, hp, hp5, hp_dvd⟩ | ⟨i, hi2, hαi⟩ | hdvd9)
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2_dvd
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
      have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
        rw [hx, hy]
        exact Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
      have hord : orderOf (x * y) = 2 * p := by
        rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]
      exact isMagic_three_of_cyclic_order_ge_nine (x * y) (by omega)
    · obtain ⟨q, hq_prime, hq_dvd, hq_ne2⟩ := exists_prime_dvd_card_ne_two hnot2
      have hq3 : 3 ≤ q := by
        have := hq_prime.two_le
        omega
      have : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
      have hil : i ≤ l := by
        by_contra hlt
        exact hαi (hα_zero i (Or.inr (by omega)))
      let idx : Fin l := ⟨i - 1, by omega⟩
      have hidx : idx.val + 1 = i := by dsimp [idx]; omega
      have hα_pos : 0 < α (idx.val + 1) := by rw [hidx]; omega
      have hne_pow : NeZero (2 ^ (idx.val + 1)) := ⟨pow_ne_zero _ (by decide)⟩
      let f : ∀ k : Fin l, Fin (α (k.val + 1)) → Multiplicative (ZMod (2 ^ (k.val + 1))) :=
        fun k j ↦ if hk : k = idx then hk ▸ Multiplicative.ofAdd 1 else 1
      let xP : (P : Type _) := ψ.symm f
      let x : G := xP.1
      have hx_ord : orderOf x = 2 ^ i := by
        have hxP_ord : orderOf xP = orderOf f :=
          orderOf_injective ψ.symm.toMonoidHom ψ.symm.injective f
        have hx_eq : orderOf x = orderOf xP := Subgroup.orderOf_coe xP
        have hf_pow : f ^ (2 ^ (idx.val + 1)) = 1 := by
          funext k j
          dsimp [f]
          split_ifs with hk
          · subst hk
            apply Multiplicative.toAdd.injective
            simp
          · simp
        have hf_ord : orderOf f = 2 ^ (idx.val + 1) := by
          refine orderOf_eq_of_pow_and_pow_div_prime hf_pow ?_
          intro r hr hr_dvd hpow
          have hr2 : r = 2 := by
            have hle : r ≤ 2 := Nat.le_of_dvd (by decide) (hr.dvd_of_dvd_pow hr_dvd)
            have hge := hr.two_le
            omega
          subst hr2
          have h0 := congrFun (congrFun hpow idx) ⟨0, hα_pos⟩
          simp only [Pi.pow_apply, Pi.one_apply] at h0
          have hf_idx : f idx ⟨0, hα_pos⟩ = Multiplicative.ofAdd 1 := by
            dsimp [f]
            split_ifs with hk
            · rfl
            · exact absurd rfl hk
          rw [hf_idx] at h0
          have hadd : ((2 ^ (idx.val + 1) / 2 : ℕ) : ZMod (2 ^ (idx.val + 1))) = 0 := by
            have := congrArg Multiplicative.toAdd h0
            simpa using this
          rw [ZMod.natCast_eq_zero_iff] at hadd
          have hdiv_pos : 0 < 2 ^ (idx.val + 1) / 2 :=
            Nat.div_pos (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ idx.val + 1))
              (by decide)
          have hdiv_lt : 2 ^ (idx.val + 1) / 2 < 2 ^ (idx.val + 1) :=
            Nat.div_lt_self (pow_pos (by decide) _) (by decide)
          exact absurd (Nat.le_of_dvd hdiv_pos hadd) (by omega)
        rw [hx_eq, hxP_ord, hf_ord, hidx]
      have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
        rw [hx_ord, hy]
        exact (Nat.coprime_two_left.mpr (hq_prime.odd_of_ne_two hq_ne2)).pow_left i
      have hord : orderOf (x * y) = 2 ^ i * q := by
        rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx_ord, hy]
      have h4 : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi2
        omega
      exact isMagic_three_of_cyclic_order_ge_nine (x * y) (by rw [hord]; nlinarith)
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hdvd32 : 3 ^ 2 ∣ Nat.card G := by simpa using hdvd9
      obtain ⟨H, hH_card⟩ := Sylow.exists_subgroup_card_pow_prime 3 hdvd32
      exact isMagic_of_subgroup H
        (isMagic_three_of_odd_card (by rw [hH_card]; decide) (by rw [hH_card]; decide))

/-! ### Theorem 3.1: Main characterization of `3`-magic finitely generated abelian groups -/

/-- **Theorem 3.1**: Characterization of `3`-magic finitely
generated abelian groups.

Let `G` be a finitely generated abelian group:
* If `G` is infinite, then `G` is `3`-magic.
* If `G` is finite of order `n = Nat.card G`:
  1. If `n` is odd, `G` is `3`-magic if and only if `9 ≤ n`.
  2. If `n` is even and `C₂^{α₁} × C_{2²}^{α₂} × ⋯ × C_{2ˡ}^{αₗ}` is a Sylow `2`-subgroup of `G`:
     (a) If `G` is a `2`-group, then:
         (i) if `α i ≠ 0` for some `i ≥ 4`, `G` is `3`-magic; else
         (ii) if `α 2 ≥ 2` or `α 3 ≥ 2`, `G` is `3`-magic; else
         (iii) `G` is `3`-magic if and only if `(α 1 ≠ 0 ∨ α 2 = 1) ∧ α 3 = 1`.
     (b) If `G` is not a `2`-group, then:
         (i) if `p ∣ n` for some prime `p ≥ 5`, `G` is `3`-magic; else
         (ii) if no prime `p ≥ 5` divides `n`, then:
             (1) if `α i ≠ 0` for some `i ≥ 2`, `G` is `3`-magic; else
             (2) `G` is `3`-magic if and only if `9 ∣ n`. -/
theorem isMagic_three_fg_abelian_characterization (G : Type*) [CommGroup G] [Group.FG G] :
    (Infinite G → IsMagic G 3) ∧
    (∀ (_ : Finite G),
      (Odd (Nat.card G) → (IsMagic G 3 ↔ 9 ≤ Nat.card G)) ∧
      (Even (Nat.card G) → ∀ (l : ℕ) (α : ℕ → ℕ), IsSylowTwoExponents G l α →
        (IsPGroup 2 G →
          ((∃ i : ℕ, 4 ≤ i ∧ α i ≠ 0) → IsMagic G 3) ∧
          (¬ (∃ i : ℕ, 4 ≤ i ∧ α i ≠ 0) →
            ((2 ≤ α 2 ∨ 2 ≤ α 3) → IsMagic G 3) ∧
            (¬ (2 ≤ α 2 ∨ 2 ≤ α 3) → (IsMagic G 3 ↔ (α 1 ≠ 0 ∨ α 2 = 1) ∧ α 3 = 1)))) ∧
        (¬ IsPGroup 2 G →
          ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) → IsMagic G 3) ∧
          (¬ (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) →
            ((∃ i : ℕ, 2 ≤ i ∧ α i ≠ 0) → IsMagic G 3) ∧
            (¬ (∃ i : ℕ, 2 ≤ i ∧ α i ≠ 0) → (IsMagic G 3 ↔ 9 ∣ Nat.card G)))))) := by
  refine ⟨fun _ ↦ isMagic_three_of_fg_infinite, fun _ ↦ ⟨?_, ?_⟩⟩
  · intro hodd
    exact ⟨fun h ↦ pow_two_le_card_of_isMagic h, fun h9 ↦ isMagic_three_of_odd_card hodd h9⟩
  · intro heven l α hα
    refine ⟨fun h2 ↦ ?_, fun hnot2 ↦ ?_⟩
    · have hiff := isMagic_three_iff_of_isPGroup_two h2 hα
      refine ⟨fun hi ↦ hiff.mpr (Or.inl hi), fun hn4 ↦ ?_⟩
      refine ⟨fun h23 ↦ hiff.mpr (Or.inr (Or.inl h23)), fun hn23 ↦ ?_⟩
      simp [hiff, hn4, hn23]
    · have hiff := isMagic_three_iff_of_even_not_isPGroup_two heven hnot2 hα
      refine ⟨fun hp5 ↦ hiff.mpr (Or.inl hp5), fun hnp5 ↦ ?_⟩
      refine ⟨fun hi2 ↦ hiff.mpr (Or.inr (Or.inl hi2)), fun hni2 ↦ ?_⟩
      simp [hiff, hnp5, hni2]

/-- Closed-form biconditional characterization of `3`-magic finitely generated abelian groups. -/
theorem isMagic_three_fg_abelian_iff (G : Type*) [CommGroup G] [Group.FG G] :
    IsMagic G 3 ↔
      Infinite G ∨
      ∃ (_ : Finite G) (l : ℕ) (α : ℕ → ℕ),
        IsSylowTwoExponents G l α ∧
        ((Odd (Nat.card G) ∧ 9 ≤ Nat.card G) ∨
         (Even (Nat.card G) ∧
          ((IsPGroup 2 G ∧
            ((∃ i : ℕ, 4 ≤ i ∧ α i ≠ 0) ∨
             (2 ≤ α 2 ∨ 2 ≤ α 3) ∨
             ((α 1 ≠ 0 ∨ α 2 = 1) ∧ α 3 = 1))) ∨
           (¬ IsPGroup 2 G ∧
            ((∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.card G) ∨
             (∃ i : ℕ, 2 ≤ i ∧ α i ≠ 0) ∨
             9 ∣ Nat.card G))))) := by
  rcases finite_or_infinite G with hfin | hinf
  · obtain ⟨l, α, hα⟩ := exists_sylowTwoExponents G
    constructor
    · intro hMagic
      refine Or.inr ⟨hfin, l, α, hα, ?_⟩
      rcases Nat.even_or_odd (Nat.card G) with heven | hodd
      · refine Or.inr ⟨heven, ?_⟩
        by_cases h2 : IsPGroup 2 G
        · exact Or.inl ⟨h2, (isMagic_three_iff_of_isPGroup_two h2 hα).mp hMagic⟩
        · exact Or.inr ⟨h2, (isMagic_three_iff_of_even_not_isPGroup_two heven h2 hα).mp hMagic⟩
      · exact Or.inl ⟨hodd, pow_two_le_card_of_isMagic hMagic⟩
    · rintro (hinf' | ⟨_, l', α', hα', hcase⟩)
      · exact absurd hinf' (not_infinite_iff_finite.mpr hfin)
      · rcases hcase with ⟨hodd, h9⟩ | ⟨heven, ⟨h2, hcond⟩ | ⟨hnot2, hcond⟩⟩
        · exact isMagic_three_of_odd_card hodd h9
        · exact (isMagic_three_iff_of_isPGroup_two h2 hα').mpr hcond
        · exact (isMagic_three_iff_of_even_not_isPGroup_two heven hnot2 hα').mpr hcond
  · exact ⟨fun _ ↦ Or.inl hinf, fun _ ↦ isMagic_three_of_fg_infinite⟩

end Papers.arxiv_2308_01858

end
