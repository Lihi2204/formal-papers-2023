module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07580.HookLR
public import Papers.arxiv_2301_07580.SylowTwo

import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Linear Sylow Branching Coefficients for Hook Partitions and Decomposition of $\chi^{(2^n - 1, 1)}$

Formalization of Sections 3 and 4 of Eugenio Giannelli and Giada Volpato, *Sylow branching
coefficients and hook partitions* (`arXiv:2301.07580v1`, `main.tex` lines 224–251, 306–338):
1. **`[GJLMS, Lemma 3.1]`**: `odd_finrank_spechtModuleℂ_twoPow_iff_isHookPartition`,
   `oddDegree_irreducibleCharacters_twoPow_eq_hookCharacters`.
2. **Theorems 3.1 (`thm: GMcKay`) & 3.2 (`lem: unique_linear`)**: `hookLinearSeq`,
   `uniqueLinearHookChar`, `branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar`,
   `existsUnique_linearConstituent_sylow_twoPow_hookPartition`.
3. **Theorem 4.3 (`thm: 4.3`) & `[GN, Theorem 3.1]`**: `compLinearChar`, `binaryLinearChar`,
   `branchingCoeff_hookPartition_binaryLinearChar`, `exists_linear_constituent_of_isHookPartition`.
4. **Lemma 4.4 (`lem: hook-1`)**: `hookOneConstituent`, `branchingCoeff_sylowTwoPow_hookOne`,
   `character_res_sylowTwoPow_hookOne`, `exists_decomp_sylow_twoPow_hookOne`.
   (Source discrepancies: `main.tex:327` prints $P_n$ instead of $P_{2^n}$ and omits $n \ge 1$.)
-/

@[expose] public section

open CategoryTheory Finset
open TauCeti (spechtModuleℂ spechtChar littlewoodRichardsonCoeff
  irreducibleCharacters irreducibleConstituents)
open Nat.Partition (hookPartition)
open scoped BigOperators

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Odd-Degree Irreducible Characters of $\mathfrak{S}_{2^n}$ -/

private abbrev G2 (n : ℕ) := sylowTwoPowGroup n
private abbrev P2 (n : ℕ) := sylowTwoPowSubgroup n
private noncomputable abbrev e2 (n : ℕ) := sylowTwoPowMulEquiv n
private abbrev W2 (n : ℕ) :=
  TauCeti.PermutationWreathProduct (G2 n) (Multiplicative (ZMod 2)) (ZMod 2)
private abbrev toPerm (n : ℕ) : G2 n →* Equiv.Perm (Fin (2 ^ n)) :=
  TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n
private def w2EquivSucc (n : ℕ) : W2 n ≃* G2 (n + 1) := ⟨Equiv.refl _, fun _ _ ↦ rfl⟩
private noncomputable def w2ToSubgroup (n : ℕ) : W2 n ≃* P2 (n + 1) :=
  (w2EquivSucc n).trans (e2 (n + 1))
private theorem e2_symm_w2ToSubgroup (n : ℕ) (w : W2 n) :
    (e2 (n + 1)).symm (w2ToSubgroup n w) = w2EquivSucc n w := by simp [w2ToSubgroup]
private theorem zmodTwo_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert
private theorem two_le_two_pow_of_pos {n : ℕ} (hn : 1 ≤ n) : 2 ≤ 2 ^ n :=
  le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
private theorem two_pow_succ_eq_add (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [pow_succ, mul_two]
private theorem wreathLinearChar_apply (n : ℕ) (seq : Fin n → ZMod 2) (x : P2 n) :
    wreathLinearChar n seq x = wreathLinearCharGroup n seq ((e2 n).symm x) := rfl
private theorem equivCast_hookPartition {m n x : ℕ} (h : m = n) :
    Equiv.cast (congrArg Nat.Partition h) (hookPartition m x) = hookPartition n x := by subst h; rfl
private theorem fun_comp_mem_irr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {φ : H → ℂ} (hφ : φ ∈ irreducibleCharacters ℂ H) :
    (fun x ↦ φ (e x)) ∈ irreducibleCharacters ℂ G :=
  (comp_mem_irreducibleCharacters_mulEquiv_iff e).mpr hφ
private theorem character_spechtModuleℂ_inv {m : ℕ} (μ : m.Partition) (σ : Equiv.Perm (Fin m)) :
    (spechtModuleℂ μ).character σ⁻¹ = (spechtModuleℂ μ).character σ := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm)
  rw [← hτ, FDRep.char_conj]

private theorem even_sum_of_involution {α : Type*} (σ : α → α) (f : α → ℕ) :
    ∀ (s : Finset α), (∀ x ∈ s, σ x ∈ s) → (∀ x ∈ s, σ (σ x) = x) →
      (∀ x ∈ s, σ x ≠ x) → (∀ x ∈ s, f (σ x) = f x) → Even (∑ x ∈ s, f x) := by
  classical
  intro s; induction s using Finset.strongInduction with
  | H s ih =>
    intro hmem hinv hne hf
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · let s' : Finset α := (s.erase a).erase (σ a)
      have hss : s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (heq.symm ▸ ha)).2).1 rfl⟩
      obtain ⟨k, hk⟩ := ih s' hss (fun x hx ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx; obtain ⟨h3, hs⟩ := Finset.mem_erase.mp h2
        exact Finset.mem_erase.mpr ⟨fun h ↦ h3 (by rw [← hinv x hs, h, hinv a ha]),
          Finset.mem_erase.mpr ⟨fun h ↦ h1 (by rw [← hinv x hs, h]), hmem x hs⟩⟩)
        (fun x hx ↦ hinv x (hss.subset hx)) (fun x hx ↦ hne x (hss.subset hx))
        (fun x hx ↦ hf x (hss.subset hx))
      rw [← Finset.add_sum_erase s f ha,
        ← Finset.add_sum_erase (s.erase a) f (Finset.mem_erase.mpr ⟨hne a ha, hmem a ha⟩), hf a ha]
      exact ⟨f a + k, by change f a + (f a + ∑ x ∈ s', f x) = _; rw [hk]; omega⟩
private theorem sum_range_two_mul {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∀ n : ℕ, ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f n, Finset.sum_range_succ, add_assoc]
private theorem fullCycle_props (n : ℕ) :
    let g := toPerm (n + 1) (wreathFullCycle (n + 1))
    g.IsCycle ∧ g.support.card = 2 ^ (n + 1) ∧ orderOf g = 2 ^ (n + 1) := by
  set g := toPerm (n + 1) (wreathFullCycle (n + 1))
  have hct : g.cycleType = {2 ^ (n + 1)} := cycleType_wreathFullCycle (Nat.succ_pos n)
  have hcyc : g.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [hct]; simp)
  have hcard : g.support.card = 2 ^ (n + 1) := by
    have h1 := hcyc.cycleType; rw [hct] at h1; simpa using h1.symm
  exact ⟨hcyc, hcard, hcyc.orderOf.trans hcard⟩
private theorem parts_partition_pow_odd_fullCycle {n k : ℕ} (hk : Odd k) :
    ((toPerm (n + 1) (wreathFullCycle (n + 1))) ^ k).partition.parts = {2 ^ (n + 1)} := by
  set g := toPerm (n + 1) (wreathFullCycle (n + 1)); obtain ⟨hcyc, hcard, hord⟩ := fullCycle_props n
  have hsupp : g.support = Finset.univ :=
    Finset.eq_univ_of_card g.support (hcard.trans (Fintype.card_fin _).symm)
  let _ : Fact (1 < 2 ^ (n + 1)) :=
    ⟨lt_of_lt_of_le one_lt_two (two_le_two_pow_of_pos (Nat.succ_pos n))⟩
  let v : ℕ := (k : ZMod (2 ^ (n + 1)))⁻¹.val
  have hv : k * v % orderOf g = 1 := by
    rw [hord, ← ZMod.val_natCast (n := 2 ^ (n + 1)), Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime k _).mpr
        ((Nat.coprime_two_right.mpr hk).pow_right (n + 1))), ZMod.val_one]
  have hgv : (g ^ k) ^ v = g := calc
    (g ^ k) ^ v = g ^ (k * v) := (pow_mul g k v).symm
    _ = g ^ (k * v % orderOf g) := (pow_mod_orderOf g (k * v)).symm
    _ = g := by rw [hv, pow_one]
  rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_of_forall_sameCycle (g ^ k)
      (x := (⟨0, Nat.two_pow_pos (n + 1)⟩ : Fin (2 ^ (n + 1)))) fun y ↦ by
    obtain ⟨t, ht⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp (hsupp.symm ▸ Finset.mem_univ _))
      (Equiv.Perm.mem_support.mp (hsupp.symm ▸ Finset.mem_univ y))
    exact ⟨(v : ℤ) * t, by rw [zpow_mul, zpow_natCast, hgv]; exact ht⟩, Fintype.card_fin]
private theorem mem_hookPartitions_one (μ : (1 : ℕ).Partition) : μ ∈ hookPartitions 1 := by
  rw [mem_hookPartitions_iff, isHookPartition_iff_notMem]; intro h11
  have h00 := (YoungDiagram.ofPartition μ).up_left_mem (Nat.zero_le 1) (Nat.zero_le 1) h11
  have hle : 2 ≤ (YoungDiagram.ofPartition μ).card := by
    simpa [Finset.card_pair (by decide : ((0 : ℕ), 0) ≠ (1, 1))] using Finset.card_le_card
      (show ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)) ⊆ (YoungDiagram.ofPartition μ).cells from
        fun _ hc ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                      rcases hc with rfl | rfl <;> assumption)
  rw [YoungDiagram.card_ofPartition] at hle; omega
private theorem finrank_spechtModuleℂ_one (μ : (1 : ℕ).Partition) :
    Module.finrank ℂ (spechtModuleℂ μ) = 1 := by
  obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition le_rfl).mp
    (mem_hookPartitions_one μ)
  rw [show x = 0 by omega, Nat.Partition.hookPartition_zero le_rfl, TauCeti.finrank_spechtModuleℂ,
    TauCeti.finrank_spechtModule_indiscrete]

/-- **`[GJLMS, Lemma 3.1]` (`main.tex:224–225`)**: an irreducible complex Specht representation
$S_{\mathbb{C}}^\mu$ of $\mathfrak{S}_{2^n}$ has odd degree iff $\mu$ is a hook partition. -/
theorem odd_finrank_spechtModuleℂ_twoPow_iff_isHookPartition (n : ℕ) (μ : (2 ^ n).Partition) :
    Odd (Module.finrank ℂ (spechtModuleℂ μ)) ↔ μ ∈ hookPartitions (2 ^ n) := by
  classical
  cases n with
  | zero => simp [finrank_spechtModuleℂ_one μ, mem_hookPartitions_one μ]
  | succ n =>
    let m : ℕ := 2 ^ (n + 1); let g : Equiv.Perm (Fin m) := toPerm (n + 1) (wreathFullCycle (n + 1))
    let C : Subgroup (Equiv.Perm (Fin m)) := Subgroup.zpowers g
    let _ : Fintype C := Fintype.ofFinite C
    let _ : Invertible (Nat.card C : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have _ : IsMulCommutative C := ⟨⟨fun x y ↦ by
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp x.2
      obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp y.2
      exact Subtype.ext (by
        change (x : Equiv.Perm (Fin m)) * y = y * x
        rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm a b])⟩⟩
    have hirr_lin : ∀ χ ∈ irreducibleCharacters ℂ C, χ ∈ linearCharacters C := fun χ hχ ↦ by
      obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
      exact ⟨hχ, by rw [TauCeti.irreducibleCharacter_one,
        TauCeti.characterDegree_eq_one_of_isMulCommutative i, Nat.cast_one]⟩
    obtain ⟨hcyc, hcard_supp, hord⟩ := fullCycle_props n
    have hcardC : Nat.card C = m := by rw [Nat.card_zpowers, hord]
    have hsign_g : Equiv.Perm.sign g = -1 := by
      rw [hcyc.sign, hcard_supp, Even.neg_one_pow ⟨2 ^ n, by rw [pow_succ]; ring⟩]
    let eC : Fin m ≃ C := Equiv.ofBijective
      (fun k : Fin m ↦ (⟨g ^ k.1, ⟨(k.1 : ℤ), zpow_natCast g k.1⟩⟩ : C))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij ↦ Fin.ext <| pow_injOn_Iio_orderOf (hord.symm ▸ i.2) (hord.symm ▸ j.2)
          (congrArg Subtype.val hij),
         by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardC]⟩)
    let signHom : C →* ℂˣ :=
      (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Equiv.Perm.sign.comp C.subtype)
    let chiPos : C → ℂ := 1; let chiNeg : C → ℂ := fun x ↦ (signHom x : ℂ)
    have hPos_lin : chiPos ∈ linearCharacters C := one_mem_linearCharacters C
    have hNeg_lin : chiNeg ∈ linearCharacters C :=
      mem_linearCharacters_iff_exists_hom.mpr ⟨signHom, rfl⟩
    have hχ_ne : chiPos ≠ chiNeg := fun heq ↦ by
      have hg0 := congrFun heq ⟨g, Subgroup.mem_zpowers g⟩
      simp [chiPos, chiNeg, signHom, hsign_g] at hg0; norm_num at hg0
    have hfix : ∀ χ ∈ linearCharacters C, (fun x : C ↦ χ x⁻¹) = χ → χ = chiPos ∨ χ = chiNeg := by
      intro χ hχ hinv; obtain ⟨μ₀, rfl⟩ := mem_linearCharacters_iff_exists_hom.mp hχ
      let g₀ : C := ⟨g, Subgroup.mem_zpowers g⟩
      have hsq : (μ₀ g₀ : ℂ) ^ 2 = 1 :=
        (by rw [sq]; exact congrArg _ (congrFun hinv g₀).symm : (μ₀ g₀ : ℂ) ^ 2 =
          (μ₀ g₀ : ℂ) * (μ₀ g₀⁻¹ : ℂ)).trans (by
            rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one])
      have hpow : ∀ x : C, ∃ t : ℤ, x = g₀ ^ t := fun x ↦ by
        obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp x.2
        exact ⟨t, Subtype.ext (by simpa [g₀] using ht.symm)⟩
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · left; funext x; obtain ⟨t, rfl⟩ := hpow x
        simp [chiPos, show μ₀ g₀ = 1 from Units.ext (by simpa using h1)]
      · right; funext x; obtain ⟨t, rfl⟩ := hpow x
        simp only [chiNeg, map_zpow, Units.val_zpow_eq_zpow_val, h1,
          show (signHom g₀ : ℂ) = -1 by simp [signHom, g₀, hsign_g]]
    let V := spechtModuleℂ μ
    have hdiff : (branchingCoeff C V chiPos : ℤ) - (branchingCoeff C V chiNeg : ℤ) =
        spechtChar μ g := Int.cast_injective (α := ℂ) <| by
      push_cast; rw [cast_branchingCoeff C V hPos_lin.1, cast_branchingCoeff C V hNeg_lin.1,
        ← mul_sub, ← Finset.sum_sub_distrib, hcardC]
      have hsum : (∑ x : C, (V.character (x : Equiv.Perm (Fin m)) * chiPos x⁻¹ -
          V.character (x : Equiv.Perm (Fin m)) * chiNeg x⁻¹)) = (m : ℂ) * (spechtChar μ g : ℂ) := by
        rw [← Fintype.sum_equiv eC (fun k : Fin m ↦ V.character (g ^ k.1) *
            (1 - (-1 : ℂ) ^ k.1)) _ fun k ↦ by
          change _ = V.character (g ^ k.1) * 1 - V.character (g ^ k.1) * chiNeg (eC k)⁻¹
          rw [show chiNeg (eC k)⁻¹ = (-1 : ℂ) ^ k.1 by simp [chiNeg, signHom, eC, hsign_g]]; ring,
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ V.character (g ^ k) * (1 - (-1 : ℂ) ^ k)),
          show range m = range (2 * 2 ^ n) by congr 1; dsimp [m]; rw [pow_succ]; ring,
          sum_range_two_mul, Finset.sum_congr rfl fun j _ ↦ show
            V.character (g ^ (2 * j)) * (1 - (-1 : ℂ) ^ (2 * j)) +
              V.character (g ^ (2 * j + 1)) * (1 - (-1 : ℂ) ^ (2 * j + 1)) =
              2 * (spechtChar μ g : ℂ) by
            rw [Even.neg_one_pow ⟨j, by omega⟩, Odd.neg_one_pow ⟨j, rfl⟩,
              show V.character (g ^ (2 * j + 1)) = (spechtChar μ g : ℂ) by
                rw [TauCeti.character_spechtModuleℂ_intCast,
                  spechtChar_of_cycleType_singleton Nat.one_le_two_pow μ _
                    (parts_partition_pow_odd_fullCycle ⟨j, rfl⟩),
                  spechtChar_of_cycleType_singleton Nat.one_le_two_pow μ g
                    (parts_partition_wreathFullCycle (n + 1))]]; ring,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast [m]; ring
      rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos (n + 1)).ne')]
    let _ : Fintype (irreducibleCharacters ℂ C) := Fintype.ofFinite _
    have hfin_sum : Module.finrank ℂ V = ∑ χ : irreducibleCharacters ℂ C, branchingCoeff C V χ.1 :=
      Nat.cast_injective (R := ℂ) <| by
        rw [← FDRep.char_one V,
          show (1 : Equiv.Perm (Fin m)) = ((1 : C) : Equiv.Perm (Fin m)) from rfl,
          character_res_eq_sum_branchingCoeff C V 1, Nat.cast_sum]
        exact Finset.sum_congr rfl fun χ _ ↦ by rw [(hirr_lin χ.1 χ.2).2, mul_one]
    let σ : irreducibleCharacters ℂ C → irreducibleCharacters ℂ C :=
      fun χ ↦ ⟨fun x ↦ χ.1 x⁻¹, (inv_comp_mem_linearCharacters (hirr_lin χ.1 χ.2)).1⟩
    have hσ_inv : ∀ χ, σ (σ χ) = χ := fun χ ↦ Subtype.ext (funext fun x ↦ by simp [σ])
    let cPos : irreducibleCharacters ℂ C := ⟨chiPos, hPos_lin.1⟩
    let cNeg : irreducibleCharacters ℂ C := ⟨chiNeg, hNeg_lin.1⟩
    let S : Finset (irreducibleCharacters ℂ C) := (Finset.univ.erase cPos).erase cNeg
    obtain ⟨K, hK⟩ : Even (∑ χ ∈ S, branchingCoeff C V χ.1) :=
      even_sum_of_involution σ (fun χ ↦ branchingCoeff C V χ.1) S (fun χ hχ ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hχ
        have hσN : σ cNeg = cNeg := Subtype.ext (funext fun x ↦ by simp [σ, cNeg, chiNeg, signHom])
        exact Finset.mem_erase.mpr ⟨fun h ↦ h1 (by rw [← hσ_inv χ, h, hσN]), Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp h2).1
            (by rw [← hσ_inv χ, h, show σ cPos = cPos from Subtype.ext (funext fun _ ↦ rfl)]),
            Finset.mem_univ _⟩⟩)
        (fun χ _ ↦ hσ_inv χ) (fun χ hχ hfix_χ ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hχ
          rcases hfix χ.1 (hirr_lin χ.1 χ.2) (congrArg Subtype.val hfix_χ) with h | h
          · exact (Finset.mem_erase.mp h2).1 (Subtype.ext h)
          · exact h1 (Subtype.ext h))
        fun χ _ ↦ Nat.cast_injective (R := ℂ) (by
          rw [cast_branchingCoeff C V (σ χ).2, cast_branchingCoeff C V χ.2]; congr 1
          refine Fintype.sum_equiv (Equiv.inv C) _ _ fun x ↦ ?_
          change V.character (x : Equiv.Perm (Fin m)) * χ.1 (x⁻¹)⁻¹ =
            V.character ((x⁻¹ : C) : Equiv.Perm (Fin m)) * χ.1 (x⁻¹)⁻¹
          rw [Subgroup.coe_inv, character_spechtModuleℂ_inv])
    have hsplit : Module.finrank ℂ V =
        branchingCoeff C V chiPos + branchingCoeff C V chiNeg + 2 * K := by
      rw [hfin_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cPos),
        ← Finset.add_sum_erase (Finset.univ.erase cPos) _ (Finset.mem_erase.mpr
          ⟨fun (h : cNeg = cPos) ↦ hχ_ne (congrArg Subtype.val h).symm, Finset.mem_univ _⟩)]
      simp only [S, cPos, cNeg, hK, ← two_mul, add_assoc]
    have hmod : (Module.finrank ℂ (spechtModuleℂ μ) : ℤ) =
        spechtChar μ g + 2 * ((branchingCoeff C V chiNeg : ℤ) + (K : ℤ)) := by
      have : (Module.finrank ℂ (spechtModuleℂ μ) : ℤ) =
          (branchingCoeff C V chiPos : ℤ) + (branchingCoeff C V chiNeg : ℤ) + 2 * (K : ℤ) := by
        exact_mod_cast hsplit
      omega
    rw [spechtChar_of_cycleType_singleton Nat.one_le_two_pow μ g
      (parts_partition_wreathFullCycle (n + 1))] at hmod
    by_cases hhook : μ ∈ hookPartitions (2 ^ (n + 1))
    · rw [ite_eq_left hhook] at hmod; refine iff_of_true ?_ hhook
      rcases Nat.even_or_odd ((YoungDiagram.ofPartition μ).colLen 0 - 1) with he | ho
      · rw [he.neg_one_pow] at hmod; exact ⟨branchingCoeff C V chiNeg + K, by omega⟩
      · rw [ho.neg_one_pow] at hmod; exact ⟨branchingCoeff C V chiNeg + K - 1, by omega⟩
    · rw [ite_eq_right hhook, zero_add] at hmod
      exact iff_of_false (fun ⟨r, hr⟩ ↦ by
        have : (Module.finrank ℂ (spechtModuleℂ μ) : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
        omega) hhook

/-- Character-level form of **`[GJLMS, Lemma 3.1]` (`main.tex:224–225`)**:
$\mathrm{Irr}_{2'}(\mathfrak{S}_{2^n}) = \mathrm{Irr}_{\mathcal{H}}(\mathfrak{S}_{2^n})$. -/
theorem oddDegree_irreducibleCharacters_twoPow_eq_hookCharacters (n : ℕ) :
    {χ ∈ irreducibleCharacters ℂ (Equiv.Perm (Fin (2 ^ n))) |
        ∃ d : ℕ, Odd d ∧ χ 1 = (d : ℂ)} =
      (fun lam : (2 ^ n).Partition ↦ (spechtModuleℂ lam).character) '' hookPartitions (2 ^ n) := by
  ext χ; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
  · rintro ⟨hχ, d, hd_odd, hd_eq⟩
    obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hχ; let _ := hV
    obtain ⟨lam, ⟨e⟩, -⟩ := TauCeti.existsUnique_nonempty_iso_spechtModuleℂ V
    have hchar : (spechtModuleℂ lam).character = V.character := (FDRep.char_iso e).symm
    have hfin : Module.finrank ℂ (spechtModuleℂ lam) = d :=
      Nat.cast_injective (R := ℂ) (by rw [← FDRep.char_one, hchar, hd_eq])
    exact ⟨lam, (odd_finrank_spechtModuleℂ_twoPow_iff_isHookPartition n lam).mp (hfin ▸ hd_odd),
      hchar⟩
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨FDRep.character_mem_irreducibleCharacters _, Module.finrank ℂ (spechtModuleℂ lam),
      (odd_finrank_spechtModuleℂ_twoPow_iff_isHookPartition n lam).mpr hlam, FDRep.char_one _⟩

/-! ### Section 2: Wreath Branching Formulas, `hookLinearSeq`, Theorem 3.1, and Theorem 3.2 -/

private def wreathPairEquiv (n : ℕ) : (G2 n × G2 n) × Multiplicative (ZMod 2) ≃ W2 n where
  toFun p := ⟨fun b : ZMod 2 ↦ if b = 0 then p.1.1 else p.1.2, p.2⟩
  invFun w := ((w.left 0, w.left 1), w.right)
  left_inv p := by simp [show (1 : ZMod 2) ≠ 0 by decide]
  right_inv w := SemidirectProduct.ext
    (funext fun b ↦ by rcases zmodTwo_cases b with rfl | rfl <;> simp) rfl
private theorem inl_pair_inv (n : ℕ) (w₀ w₁ : G2 n) :
    (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁) : W2 n)⁻¹ =
      SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀⁻¹ else w₁⁻¹) := by
  rw [← map_inv SemidirectProduct.inl]; congr 1; funext b
  rcases zmodTwo_cases b with rfl | rfl <;> simp

private theorem character_spechtModuleℂ_twoPow_inl (n : ℕ) (lam : (2 ^ (n + 1)).Partition)
    (w₀ w₁ : G2 n) :
    (spechtModuleℂ lam).character (toPerm (n + 1) (w2EquivSucc n
        (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁) : W2 n))) =
      ∑ μ : (2 ^ n).Partition, ∑ ν : (2 ^ n).Partition,
        (littlewoodRichardsonCoeff μ ν
            (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n)) lam) : ℂ) *
          ((spechtModuleℂ μ).character (toPerm n w₀) *
            (spechtModuleℂ ν).character (toPerm n w₁)) := by
  change (spechtModuleℂ lam).character (toPerm (n + 1)
    (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁) : W2 n)) = _
  rw [iteratedCyclicWreathToPerm_two_succ_inl]
  simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
  change FDRep.character ((Action.res (FGModuleCat ℂ)
      (compPermHom ![2 ^ n, 2 ^ n] (sum_twoPowPair n))).obj (spechtModuleℂ lam))
      (twoBlockPerm (toPerm n w₀) (toPerm n w₁)) = _
  rw [character_res_compPermHom_spechtModuleℂ]
  let pairEquiv : ((2 ^ n).Partition × (2 ^ n).Partition) ≃
      (∀ i : Fin 2, (![2 ^ n, 2 ^ n] i).Partition) :=
    ⟨fun p ↦ Fin.cons (α := fun i : Fin 2 ↦ (![2 ^ n, 2 ^ n] i).Partition) p.1
      (Fin.cons (α := fun i : Fin 1 ↦ (![2 ^ n, 2 ^ n] i.succ).Partition) p.2 (fun i ↦ i.elim0)),
     fun f ↦ (f 0, f 1), fun _ ↦ Prod.ext rfl rfl, fun f ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show multiLR ![2 ^ n, 2 ^ n] (sum_twoPowPair n) lam (pairEquiv (μ, ν)) =
        littlewoodRichardsonCoeff μ ν
          (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n)) lam) by
      rw [← multiLR_cast ![2 ^ n, 2 ^ n] (sum_twoPowPair n) (two_pow_succ_eq_add n) lam]
      exact multiLR_two _ μ ν, Fin.prod_univ_two]; rfl

private theorem branchingCoeff_sylowTwoPow_sum_pair (n : ℕ) (lam : (2 ^ (n + 1)).Partition)
    {φ₁ φ₂ : G2 n → ℂ} (hφ₁ : φ₁ ∈ irreducibleCharacters ℂ (G2 n))
    (hφ₂ : φ₂ ∈ irreducibleCharacters ℂ (G2 n)) :
    let _ : Fintype (G2 n) := Fintype.ofFinite _
    (Nat.card (G2 n) : ℂ)⁻¹ * (Nat.card (G2 n) : ℂ)⁻¹ *
      ∑ w₀ : G2 n, ∑ w₁ : G2 n, (spechtModuleℂ lam).character (toPerm (n + 1) (w2EquivSucc n
        (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁) : W2 n))) *
          (φ₁ w₀⁻¹ * φ₂ w₁⁻¹) =
      ∑ μ : (2 ^ n).Partition, ∑ ν : (2 ^ n).Partition,
        (littlewoodRichardsonCoeff μ ν
            (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n)) lam) : ℂ) *
          (branchingCoeff (P2 n) (spechtModuleℂ μ) (fun x ↦ φ₁ ((e2 n).symm x)) : ℂ) *
          (branchingCoeff (P2 n) (spechtModuleℂ ν) (fun x ↦ φ₂ ((e2 n).symm x)) : ℂ) := by
  dsimp only; let _ : Fintype (G2 n) := Fintype.ofFinite _
  let _ : Fintype (P2 n) := Fintype.ofFinite _
  have hbc : ∀ (μ : (2 ^ n).Partition) {φ : G2 n → ℂ} (hφ : φ ∈ irreducibleCharacters ℂ (G2 n)),
      (branchingCoeff (P2 n) (spechtModuleℂ μ) (fun x ↦ φ ((e2 n).symm x)) : ℂ) =
        (Nat.card (G2 n) : ℂ)⁻¹ * ∑ w : G2 n, (spechtModuleℂ μ).character (toPerm n w) * φ w⁻¹ :=
    fun μ φ hφ ↦ by
      rw [cast_branchingCoeff (P2 n) (spechtModuleℂ μ) (fun_comp_mem_irr (e2 n).symm hφ),
        ← Nat.card_congr (e2 n).toEquiv]; congr 1
      exact (Fintype.sum_equiv (e2 n).toEquiv _ _ fun w ↦ by
        simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, coe_sylowTwoPowMulEquiv_apply,
          map_inv, MulEquiv.symm_apply_apply]).symm
  simp_rw [character_spechtModuleℂ_twoPow_inl, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (G2 n)))
    (t := (Finset.univ : Finset ((2 ^ n).Partition)))]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hbc μ hφ₁, hbc ν hφ₂, Finset.sum_comm (s := (Finset.univ : Finset (G2 n)))]
  let c : ℂ := littlewoodRichardsonCoeff μ ν
    (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n)) lam)
  have hfac : ∑ w₀ : G2 n, ∑ w₁ : G2 n,
      c * ((spechtModuleℂ μ).character (toPerm n w₀) * (spechtModuleℂ ν).character (toPerm n w₁)) *
        (φ₁ w₀⁻¹ * φ₂ w₁⁻¹) =
      c * ((∑ w₀ : G2 n, (spechtModuleℂ μ).character (toPerm n w₀) * φ₁ w₀⁻¹) *
           (∑ w₁ : G2 n, (spechtModuleℂ ν).character (toPerm n w₁) * φ₂ w₁⁻¹)) := by
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (Nat.card (G2 n) : ℂ)⁻¹ * (Nat.card (G2 n) : ℂ)⁻¹ * _ = _; rw [hfac]; ring

private theorem avg_sylowTwoPow_w2 (n : ℕ) (lam : (2 ^ (n + 1)).Partition) (f : W2 n → ℂ)
    [Fintype (P2 (n + 1))] [Fintype (G2 n)]
    (hzero : ∀ p : G2 n × G2 n, f (wreathPairEquiv n (p, Multiplicative.ofAdd 1))⁻¹ = 0) :
    (Nat.card (P2 (n + 1)) : ℂ)⁻¹ * ∑ x : P2 (n + 1),
        (spechtModuleℂ lam).character (x : Equiv.Perm (Fin (2 ^ (n + 1)))) *
          f ((w2ToSubgroup n).symm x)⁻¹ =
      (2 : ℂ)⁻¹ * ((Nat.card (G2 n) : ℂ)⁻¹ * (Nat.card (G2 n) : ℂ)⁻¹ *
        ∑ w₀ : G2 n, ∑ w₁ : G2 n, (spechtModuleℂ lam).character (toPerm (n + 1) (w2EquivSucc n
          (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁) : W2 n))) *
          f (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁))⁻¹) := by
  let _ : Fintype (W2 n) := Fintype.ofEquiv _ (wreathPairEquiv n)
  rw [← Nat.card_congr (e2 (n + 1)).toEquiv, ← Fintype.sum_equiv (w2ToSubgroup n).toEquiv
      (fun w : W2 n ↦ (spechtModuleℂ lam).character (toPerm (n + 1) (w2EquivSucc n w)) * f w⁻¹) _
      fun w ↦ by simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
        MulEquiv.symm_apply_apply]; rfl,
    ← Fintype.sum_equiv (wreathPairEquiv n) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp_rw [show (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} by
      decide, Finset.sum_pair (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1),
    hzero, mul_zero, add_zero, Fintype.sum_prod_type]
  have hcard : Nat.card (G2 (n + 1)) = 2 * Nat.card (G2 n) * Nat.card (G2 n) := by
    rw [natCard_sylowTwoPowGroup (n + 1), natCard_sylowTwoPowGroup n, mul_assoc, ← pow_add,
      ← pow_succ']
    have := Nat.one_le_two_pow (n := n); congr 1; rw [pow_succ]; omega
  rw [hcard, show ((2 * Nat.card (G2 n) * Nat.card (G2 n) : ℕ) : ℂ)⁻¹ =
      (2 : ℂ)⁻¹ * ((Nat.card (G2 n) : ℂ)⁻¹ * (Nat.card (G2 n) : ℂ)⁻¹) by push_cast; field_simp,
    mul_assoc]; rfl

/-- **Wreath-extension branching sum formula**: for $\lambda \vdash 2^{n + 1}$ and
$\varphi \in \mathrm{Irr}(W_{2, n})$, the sum of multiplicities of $\mathcal{X}(\varphi; \phi_0)$
and $\mathcal{X}(\varphi; \phi_1)$ expands via Littlewood–Richardson coefficients. -/
theorem branchingCoeff_sylowTwoPow_wreathExtend_sum (n : ℕ) (lam : (2 ^ (n + 1)).Partition)
    {φ : sylowTwoPowGroup n → ℂ} (hφ : φ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup n)) :
    branchingCoeff (sylowTwoPowSubgroup (n + 1)) (spechtModuleℂ lam)
        (fun x ↦ wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2))
          (X := ZMod 2) φ (phiTwo 0) ((sylowTwoPowMulEquiv (n + 1)).symm x)) +
      branchingCoeff (sylowTwoPowSubgroup (n + 1)) (spechtModuleℂ lam)
        (fun x ↦ wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2))
          (X := ZMod 2) φ (phiTwo 1) ((sylowTwoPowMulEquiv (n + 1)).symm x)) =
      ∑ μ : (2 ^ n).Partition, ∑ ν : (2 ^ n).Partition,
        littlewoodRichardsonCoeff μ ν
            (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) *
          branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ μ)
            (fun x ↦ φ ((sylowTwoPowMulEquiv n).symm x)) *
          branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ ν)
            (fun x ↦ φ ((sylowTwoPowMulEquiv n).symm x)) := by
  let _ : Fintype (G2 n) := Fintype.ofFinite _; let _ : Fintype (P2 (n + 1)) := Fintype.ofFinite _
  let _ : Finite (W2 n) := Finite.of_equiv _ (w2EquivSucc n).symm.toEquiv
  let f : W2 n → ℂ := fun w ↦ wreathExtendChar (G := G2 n) (X := ZMod 2) φ (phiTwo 0) w +
    wreathExtendChar (G := G2 n) (X := ZMod 2) φ (phiTwo 1) w
  have hirr : ∀ b : ZMod 2, (fun x ↦ wreathExtendChar (G := G2 n) (X := ZMod 2) φ (phiTwo b)
      ((w2ToSubgroup n).symm x)) ∈ irreducibleCharacters ℂ (P2 (n + 1)) := fun b ↦
    fun_comp_mem_irr (w2ToSubgroup n).symm (wreathExtendChar_mem_irreducibleCharacters
      (G := G2 n) hφ (phiTwo_mem_irreducibleCharacters b))
  apply Nat.cast_injective (R := ℂ); push_cast
  change (branchingCoeff (P2 (n + 1)) (spechtModuleℂ lam) (fun x ↦ wreathExtendChar (G := G2 n)
      (X := ZMod 2) φ (phiTwo 0) ((w2ToSubgroup n).symm x)) : ℂ) +
    (branchingCoeff (P2 (n + 1)) (spechtModuleℂ lam) (fun x ↦ wreathExtendChar (G := G2 n)
      (X := ZMod 2) φ (phiTwo 1) ((w2ToSubgroup n).symm x)) : ℂ) = _
  rw [cast_branchingCoeff (P2 (n + 1)) _ (hirr 0), cast_branchingCoeff (P2 (n + 1)) _ (hirr 1),
    ← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun (x : P2 (n + 1)) _ ↦
      show _ = (spechtModuleℂ lam).character (x : Equiv.Perm _) * f ((w2ToSubgroup n).symm x)⁻¹ by
        dsimp only [f]; rw [map_inv, ← mul_add], avg_sylowTwoPow_w2 n lam f fun p ↦ by
    have hr : (wreathPairEquiv n (p, Multiplicative.ofAdd 1))⁻¹.right = Multiplicative.ofAdd 1 := by
      change (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1; decide
    change wreathTensorExtChar φ _ * phiTwo 0 _ + wreathTensorExtChar φ _ * phiTwo 1 _ = 0
    rw [hr, phiTwo_apply_ofAdd_one, phiTwo_apply_ofAdd_one]; simp [show (1 : ZMod 2) ≠ 0 by decide]]
  simp_rw [fun w₀ w₁ : G2 n ↦ show
      f (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁))⁻¹ =
        2 * (φ w₀⁻¹ * φ w₁⁻¹) by
      rw [inl_pair_inv]
      change wreathTensorExtChar φ (SemidirectProduct.inl _) * phiTwo 0 1 +
        wreathTensorExtChar φ (SemidirectProduct.inl _) * phiTwo 1 1 = _
      rw [phiTwo_apply_one, phiTwo_apply_one, wreathTensorExtChar_inl,
        show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.prod_pair (by decide)]
      simp [show (1 : ZMod 2) ≠ 0 by decide]; ring,
    show ∀ a b : ℂ, a * (2 * b) = 2 * (a * b) from fun _ _ ↦ by ring, ← Finset.mul_sum]
  rw [← branchingCoeff_sylowTwoPow_sum_pair n lam hφ hφ]; ring

/-- **Induced-character wreath branching formula**: for $\lambda \vdash 2^{n + 1}$ and distinct
$\varphi_1 \ne \varphi_2 \in \mathrm{Irr}(W_{2, n})$, the multiplicity of
$(\varphi_1 \times \varphi_2)\uparrow^{P_{2^{n + 1}}}$ expands via Littlewood–Richardson. -/
theorem branchingCoeff_sylowTwoPow_wreathInd (n : ℕ) (lam : (2 ^ (n + 1)).Partition)
    {φ₁ φ₂ : sylowTwoPowGroup n → ℂ}
    (hφ₁ : φ₁ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup n))
    (hφ₂ : φ₂ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup n)) (hne : φ₁ ≠ φ₂) :
    branchingCoeff (sylowTwoPowSubgroup (n + 1)) (spechtModuleℂ lam)
        (fun x ↦ wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂
          ((sylowTwoPowMulEquiv (n + 1)).symm x)) =
      ∑ μ : (2 ^ n).Partition, ∑ ν : (2 ^ n).Partition,
        littlewoodRichardsonCoeff μ ν
            (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) *
          branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ μ)
            (fun x ↦ φ₁ ((sylowTwoPowMulEquiv n).symm x)) *
          branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ ν)
            (fun x ↦ φ₂ ((sylowTwoPowMulEquiv n).symm x)) := by
  let _ : Fintype (G2 n) := Fintype.ofFinite _; let _ : Fintype (P2 (n + 1)) := Fintype.ofFinite _
  let _ : Finite (W2 n) := Finite.of_equiv _ (w2EquivSucc n).symm.toEquiv
  have hirr : (fun x ↦ wreathIndChar (G := G2 n) φ₁ φ₂ ((w2ToSubgroup n).symm x)) ∈
      irreducibleCharacters ℂ (P2 (n + 1)) :=
    fun_comp_mem_irr (w2ToSubgroup n).symm
      (wreathIndChar_mem_irreducibleCharacters (G := G2 n) hφ₁ hφ₂ hne)
  apply Nat.cast_injective (R := ℂ); push_cast
  change (branchingCoeff (P2 (n + 1)) (spechtModuleℂ lam)
      (fun x ↦ wreathIndChar (G := G2 n) φ₁ φ₂ ((w2ToSubgroup n).symm x)) : ℂ) = _
  rw [cast_branchingCoeff (P2 (n + 1)) _ hirr]; simp_rw [map_inv]
  rw [avg_sylowTwoPow_w2 n lam (wreathIndChar (G := G2 n) φ₁ φ₂) fun _ ↦
    wreathIndChar_of_right_ne_one φ₁ φ₂ (by
      change (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ ≠ 1; decide)]
  simp_rw [fun w₀ w₁ : G2 n ↦ show
      wreathIndChar (G := G2 n) φ₁ φ₂
          (SemidirectProduct.inl (fun b : ZMod 2 ↦ if b = 0 then w₀ else w₁))⁻¹ =
        φ₁ w₀⁻¹ * φ₂ w₁⁻¹ + φ₂ w₀⁻¹ * φ₁ w₁⁻¹ by
      rw [inl_pair_inv, wreathIndChar_of_right_eq_one hφ₁ hφ₂ rfl]
      simp [show (1 : ZMod 2) ≠ 0 by decide]; ring, mul_add, Finset.sum_add_distrib]
  rw [mul_add, branchingCoeff_sylowTwoPow_sum_pair n lam hφ₁ hφ₂,
    branchingCoeff_sylowTwoPow_sum_pair n lam hφ₂ hφ₁]
  have hswap : (∑ μ : (2 ^ n).Partition, ∑ ν : (2 ^ n).Partition,
        (littlewoodRichardsonCoeff μ ν (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n))
            lam) : ℂ) *
          (branchingCoeff (P2 n) (spechtModuleℂ μ) (fun x ↦ φ₂ ((e2 n).symm x)) : ℂ) *
          (branchingCoeff (P2 n) (spechtModuleℂ ν) (fun x ↦ φ₁ ((e2 n).symm x)) : ℂ)) =
      ∑ μ : (2 ^ n).Partition, ∑ ν : (2 ^ n).Partition,
        (littlewoodRichardsonCoeff μ ν (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n))
            lam) : ℂ) *
          (branchingCoeff (P2 n) (spechtModuleℂ μ) (fun x ↦ φ₁ ((e2 n).symm x)) : ℂ) *
          (branchingCoeff (P2 n) (spechtModuleℂ ν) (fun x ↦ φ₂ ((e2 n).symm x)) : ℂ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    have hlr := littlewoodRichardsonCoeff_comm ν μ
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n)) lam)
    rw [show Equiv.cast (congrArg Nat.Partition (add_comm (2 ^ n) (2 ^ n)))
        (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n)) lam) =
        Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add n)) lam from rfl] at hlr
    rw [hlr]; ring
  rw [hswap]; ring

/-- The $\{0, 1\}$-sequence $([a_n + a_{n-1}], \dots, [a_1 + a_0]) \in (\mathbb{Z}/2\mathbb{Z})^n$
for $x = \sum_{k=0}^n a_k 2^k$ (Theorem 3.2, `lem: unique_linear`, `main.tex:234–236`). -/
def hookLinearSeq (n x : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ (((x / 2 ^ (n - i.1) + x / 2 ^ (n - 1 - i.1)) : ℕ) : ZMod 2)
/-- Defining equation for `hookLinearSeq`. -/
theorem hookLinearSeq_def (n x : ℕ) :
    hookLinearSeq n x =
      fun i : Fin n ↦ (((x / 2 ^ (n - i.1) + x / 2 ^ (n - 1 - i.1)) : ℕ) : ZMod 2) := rfl
/-- At $n = 0$, `hookLinearSeq 0 x` is `Fin.elim0`. -/
@[simp] theorem hookLinearSeq_zero (x : ℕ) : hookLinearSeq 0 x = Fin.elim0 := funext fun i ↦ i.elim0
/-- For $x = 0$, `hookLinearSeq n 0` is the all-zero sequence. -/
@[simp] theorem hookLinearSeq_zero_arg (n : ℕ) : hookLinearSeq n 0 = 0 :=
  funext fun _ ↦ by simp [hookLinearSeq_def]
/-- Initial prefix of `hookLinearSeq (n + 1) x` equals `hookLinearSeq n (x / 2)`. -/
@[simp] theorem hookLinearSeq_init (n x : ℕ) :
    Fin.init (hookLinearSeq (n + 1) x) = hookLinearSeq n (x / 2) := by
  funext i; simp only [Fin.init, hookLinearSeq_def, Fin.val_castSucc]
  rw [show n + 1 - i.1 = (n - i.1) + 1 by omega, show n + 1 - 1 - i.1 = (n - 1 - i.1) + 1 by omega,
    pow_succ', pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
/-- Last entry of `hookLinearSeq (n + 1) x` is $[x / 2 + x] \in \mathbb{Z}/2\mathbb{Z}$. -/
@[simp] theorem hookLinearSeq_last (n x : ℕ) :
    hookLinearSeq (n + 1) x (Fin.last n) = (((x / 2 + x : ℕ) : ZMod 2)) := by
  simp [hookLinearSeq_def]
/-- `hookLinearSeq n` is injective on $\{0, \dots, 2^n - 1\}$. -/
theorem hookLinearSeq_injOn :
    ∀ (n : ℕ) {x y : ℕ}, x < 2 ^ n → y < 2 ^ n → hookLinearSeq n x = hookLinearSeq n y → x = y
  | 0, _, _, hx, hy, _ => by simp at hx hy; omega
  | n + 1, x, y, hx, hy, heq => by
    have hdiv : x / 2 = y / 2 := hookLinearSeq_injOn n (by rw [pow_succ] at hx; omega)
      (by rw [pow_succ] at hy; omega) (by rw [← hookLinearSeq_init, ← hookLinearSeq_init, heq])
    have hlast : (((x / 2 + x : ℕ) : ZMod 2)) = (((y / 2 + y : ℕ) : ZMod 2)) := by
      rw [← hookLinearSeq_last, ← hookLinearSeq_last, heq]
    push_cast at hlast; rw [hdiv] at hlast
    have hv := congrArg ZMod.val (add_left_cancel hlast)
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv; omega

/-- The all-zero sequence labels the trivial character `1` of `sylowTwoPowGroup n`. -/
@[simp] theorem wreathLinearCharGroup_zero_seq : ∀ n : ℕ, wreathLinearCharGroup n 0 = 1
  | 0 => rfl
  | n + 1 => by
    rw [wreathLinearCharGroup_succ]
    change wreathExtendChar (G := G2 n) (X := ZMod 2) (wreathLinearCharGroup n 0) (phiTwo 0) = 1
    rw [wreathLinearCharGroup_zero_seq n, phiTwo_zero]
    funext w; change wreathTensorExtChar (1 : G2 n → ℂ) w * 1 = 1
    have h1 : (1 : G2 n → ℂ) = (FDRep.ofLinearCharacter (1 : G2 n →* ℂˣ)).character :=
      funext fun _ ↦ by simp [FDRep.char_ofLinearCharacter]
    rw [mul_one, h1, ← character_wreathTensorExt, character_wreathTensorExt_ofLinearCharacter]; simp

private theorem phiTwo_natCast_ofAdd_one (k : ℕ) :
    phiTwo (k : ZMod 2) (Multiplicative.ofAdd 1) = (-1 : ℂ) ^ k := by
  rw [phiTwo_apply_ofAdd_one]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_left (by push_cast; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]),
      Even.neg_one_pow ⟨m, rfl⟩]
  · have hnz : (((2 * m + 1 : ℕ) : ZMod 2)) ≠ 0 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]; decide
    rw [ite_eq_right hnz, Odd.neg_one_pow ⟨m, rfl⟩]

/-- Telescoping evaluation: $\mathcal{X}(\mathrm{hookLinearSeq}\,n\,x)(g_n) = (-1)^x$. -/
theorem wreathLinearCharGroup_hookLinearSeq_apply_wreathFullCycle :
    ∀ (n : ℕ) {x : ℕ}, x < 2 ^ n →
      wreathLinearCharGroup n (hookLinearSeq n x) (wreathFullCycle n) = (-1 : ℂ) ^ x
  | 0, x, hx => by rw [show x = 0 by simp at hx; omega]; simp
  | n + 1, x, hx => by
    rw [wreathLinearCharGroup_apply_wreathFullCycle_succ, hookLinearSeq_init, hookLinearSeq_last,
      wreathLinearCharGroup_hookLinearSeq_apply_wreathFullCycle n (by rw [pow_succ] at hx; omega),
      phiTwo_natCast_ofAdd_one, ← pow_add, show x / 2 + (x / 2 + x) = 2 * (x / 2) + x by omega,
      pow_add, Even.neg_one_pow ⟨x / 2, by omega⟩, one_mul]

/-- **Simultaneous induction for Theorems 3.1 and 3.2** (`thm: GMcKay`, `lem: unique_linear`,
`main.tex:227–251`): $[\chi^{(2^n - x, 1^x)}\downarrow_{P_{2^n}}, \mathcal{X}(\mathrm{seq})] = 1$
if `seq = hookLinearSeq n x` and $0$ otherwise. -/
theorem branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar :
    ∀ (n : ℕ) {x : ℕ}, x < 2 ^ n → ∀ (seq : Fin n → ZMod 2),
      branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ (hookPartition (2 ^ n) x))
        (wreathLinearChar n seq) = if seq = hookLinearSeq n x then 1 else 0
  | 0, x, hx, seq => by
    obtain rfl : x = 0 := by simp at hx; omega
    rw [ite_eq_left (Subsingleton.elim seq (hookLinearSeq 0 0))]
    let _ : Fintype (P2 0) := Fintype.ofFinite _
    have huniq : Unique (P2 0) :=
      ⟨⟨1⟩, fun a ↦ (e2 0).symm.injective (Subsingleton.elim (α := PUnit.{1}) _ _)⟩
    apply Nat.cast_injective (R := ℂ)
    rw [cast_branchingCoeff (P2 0) _ (wreathLinearChar_mem_linearCharacters 0 seq).1,
      natCard_sylowTwoPowSubgroup 0, Fintype.sum_unique, Subsingleton.elim (default : P2 0) 1,
      inv_one, Subgroup.coe_one, FDRep.char_one, finrank_spechtModuleℂ_one,
      (wreathLinearChar_mem_linearCharacters 0 seq).2]; simp
  | n + 1, x, hx, seq => by
    classical
    let lam := hookPartition (2 ^ (n + 1)) x
    let bc := branchingCoeff (P2 (n + 1)) (spechtModuleℂ lam)
    have hx_div : x / 2 < 2 ^ n := by rw [pow_succ] at hx; omega
    have hpair_sum : ∀ s₀ : Fin n → ZMod 2,
        bc (wreathLinearChar (n + 1) (Fin.snoc s₀ 0)) +
          bc (wreathLinearChar (n + 1) (Fin.snoc s₀ 1)) =
        if s₀ = hookLinearSeq n (x / 2) then 1 else 0 := fun s₀ ↦ by
      have hsnoc : ∀ b : ZMod 2, wreathLinearChar (n + 1) (Fin.snoc s₀ b) =
          fun y ↦ wreathExtendChar (G := G2 n) (X := ZMod 2)
            (wreathLinearCharGroup n s₀) (phiTwo b) ((e2 (n + 1)).symm y) := fun b ↦ funext fun y ↦
        by rw [wreathLinearChar_apply, wreathLinearCharGroup_succ, Fin.init_snoc, Fin.snoc_last]
      dsimp only [bc]; rw [hsnoc 0, hsnoc 1, branchingCoeff_sylowTwoPow_wreathExtend_sum n lam
        (wreathLinearCharGroup_mem_irreducibleCharacters n s₀),
        equivCast_hookPartition (two_pow_succ_eq_add n)]
      change ∑ μ, ∑ ν, _ * branchingCoeff (P2 n) (spechtModuleℂ μ) (wreathLinearChar n s₀) *
        branchingCoeff (P2 n) (spechtModuleℂ ν) (wreathLinearChar n s₀) = _
      let μ₀ := hookPartition (2 ^ n) (x / 2)
      have hterm0 : ∀ μ ν : (2 ^ n).Partition, (μ ≠ μ₀ ∨ ν ≠ μ₀) →
          littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ n + 2 ^ n) x) *
            branchingCoeff (P2 n) (spechtModuleℂ μ) (wreathLinearChar n s₀) *
            branchingCoeff (P2 n) (spechtModuleℂ ν) (wreathLinearChar n s₀) = 0 := fun μ ν hne ↦ by
        by_cases hlr : littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ n + 2 ^ n) x) = 0
        · simp [hlr]
        · obtain ⟨hμh, hνh⟩ := mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero
            (hookPartition_mem_hookPartitions (two_pow_succ_eq_add n ▸ hx)) hlr
          obtain ⟨a, ha, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition
            Nat.one_le_two_pow).mp hμh
          obtain ⟨b, hb, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition
            Nat.one_le_two_pow).mp hνh
          rw [branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar n ha s₀,
            branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar n hb s₀,
            littlewoodRichardsonCoeff_hookPartition (two_pow_succ_eq_add n ▸ hx) ha hb]
          split_ifs with h1 h2 h3
          · exfalso; obtain rfl : a = b := hookLinearSeq_injOn n ha hb (h2.symm.trans h3)
            obtain rfl : a = x / 2 := by omega
            exact hne.elim (· rfl) (· rfl)
          all_goals simp
      rw [Finset.sum_eq_single μ₀
        (fun μ _ hμne ↦ Finset.sum_eq_zero fun ν _ ↦ hterm0 μ ν (Or.inl hμne))
        (fun hm ↦ absurd (Finset.mem_univ μ₀) hm),
        Finset.sum_eq_single μ₀ (fun ν _ hνne ↦ hterm0 μ₀ ν (Or.inr hνne))
        (fun hm ↦ absurd (Finset.mem_univ μ₀) hm),
        littlewoodRichardsonCoeff_hookPartition (two_pow_succ_eq_add n ▸ hx) hx_div hx_div,
        ite_eq_left (by omega), one_mul,
        branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar n hx_div s₀]
      split_ifs <;> simp
    by_cases hinit_eq : Fin.init seq = hookLinearSeq n (x / 2)
    · let s₀ := hookLinearSeq n (x / 2)
      have hsum1 := hpair_sum s₀; rw [ite_eq_left rfl] at hsum1
      set b₀ := bc (wreathLinearChar (n + 1) (Fin.snoc s₀ 0))
      set b₁ := bc (wreathLinearChar (n + 1) (Fin.snoc s₀ 1))
      let _ : Fintype (irreducibleCharacters ℂ (P2 (n + 1))) := Fintype.ofFinite _
      let g_sub : P2 (n + 1) := e2 (n + 1) (wreathFullCycle (n + 1))
      have heval : (-1 : ℂ) ^ x =
          (b₀ : ℂ) * ((-1 : ℂ) ^ (x / 2)) + (b₁ : ℂ) * (-((-1 : ℂ) ^ (x / 2))) := by
        rw [← character_spechtModuleℂ_hookPartition_of_cycleType_singleton hx
            (g_sub : Equiv.Perm _) (parts_partition_wreathFullCycle (n + 1)),
          character_res_eq_sum_branchingCoeff (P2 (n + 1)) (spechtModuleℂ lam) g_sub]
        let c₀ : irreducibleCharacters ℂ (P2 (n + 1)) :=
          ⟨wreathLinearChar (n + 1) (Fin.snoc s₀ 0), (wreathLinearChar_mem_linearCharacters _ _).1⟩
        let c₁ : irreducibleCharacters ℂ (P2 (n + 1)) :=
          ⟨wreathLinearChar (n + 1) (Fin.snoc s₀ 1), (wreathLinearChar_mem_linearCharacters _ _).1⟩
        have hcne : c₀ ≠ c₁ := fun h ↦ by
          have hl := congrFun (wreathLinearChar_injective (n + 1) (congrArg Subtype.val h))
            (Fin.last n)
          simp [show (0 : ZMod 2) ≠ 1 by decide] at hl
        rw [← Finset.sum_subset (Finset.subset_univ {c₀, c₁}) fun χ _ hχ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hχ
          by_cases h1 : χ.1 1 = 1
          · obtain ⟨s, hs⟩ := mem_linearCharacters_sylowTwoPowSubgroup_iff.mp ⟨χ.2, h1⟩
            have hs_ne : Fin.init s ≠ s₀ := fun hsi ↦ by
              rcases zmodTwo_cases (s (Fin.last n)) with h0 | h1'
              · exact hχ.1 (Subtype.ext (by rw [hs, ← Fin.snoc_init_self s, hsi, h0]))
              · exact hχ.2 (Subtype.ext (by rw [hs, ← Fin.snoc_init_self s, hsi, h1']))
            have hps := hpair_sum (Fin.init s); rw [ite_eq_right hs_ne] at hps
            have hbc0 : bc (wreathLinearChar (n + 1) s) = 0 := by
              conv_lhs => rw [← Fin.snoc_init_self s]
              rcases zmodTwo_cases (s (Fin.last n)) with h0 | h1' <;>
                [rw [h0]; rw [h1']] <;> omega
            change (bc χ.1 : ℂ) * χ.1 g_sub = 0; rw [hs, hbc0]; simp
          · rw [apply_wreathFullCycle_subgroup_eq_zero_of_nonlinear χ.2 h1, mul_zero],
          Finset.sum_pair hcne]
        have hev : ∀ b : ZMod 2, wreathLinearChar (n + 1) (Fin.snoc s₀ b) g_sub =
            (-1 : ℂ) ^ (x / 2) * (if b = 0 then 1 else -1) := fun b ↦ by
          rw [wreathLinearChar_apply, MulEquiv.symm_apply_apply,
            wreathLinearCharGroup_apply_wreathFullCycle_succ, Fin.init_snoc, Fin.snoc_last,
            phiTwo_apply_ofAdd_one,
            wreathLinearCharGroup_hookLinearSeq_apply_wreathFullCycle n hx_div]
        change (b₀ : ℂ) * wreathLinearChar (n + 1) (Fin.snoc s₀ 0) g_sub +
          (b₁ : ℂ) * wreathLinearChar (n + 1) (Fin.snoc s₀ 1) g_sub = _
        rw [hev 0, hev 1]; simp [show (1 : ZMod 2) ≠ 0 by decide]
      have hsign_eq : (-1 : ℂ) ^ (x / 2 + x) = (b₀ : ℂ) - (b₁ : ℂ) := by
        have hmul := congrArg (((-1 : ℂ) ^ (x / 2)) * ·) heval; rw [← pow_add] at hmul
        have hsq : (-1 : ℂ) ^ (x / 2) * (-1 : ℂ) ^ (x / 2) = 1 := by
          rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨x / 2, by omega⟩
        linear_combination hmul + ((b₀ : ℂ) - (b₁ : ℂ)) * hsq
      have hlast_val : ∀ a : ZMod 2, bc (wreathLinearChar (n + 1) (Fin.snoc s₀ a)) =
          if a = hookLinearSeq (n + 1) x (Fin.last n) then 1 else 0 := fun a ↦ by
        rw [hookLinearSeq_last]
        have hph := phiTwo_natCast_ofAdd_one (x / 2 + x)
        rw [hsign_eq, phiTwo_apply_ofAdd_one] at hph
        rcases (show (b₀ = 1 ∧ b₁ = 0) ∨ (b₀ = 0 ∧ b₁ = 1) by omega) with
          ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
          rcases zmodTwo_cases (((x / 2 + x : ℕ) : ZMod 2)) with h | h <;>
          simp only [h, hb0, hb1, Nat.cast_one, Nat.cast_zero, sub_zero, zero_sub,
            ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide] at hph ⊢
        · rcases zmodTwo_cases a with rfl | rfl
          · rw [ite_eq_left rfl]; exact hb0
          · rw [ite_eq_right (by decide)]; exact hb1
        · norm_num at hph
        · norm_num at hph
        · rcases zmodTwo_cases a with rfl | rfl
          · rw [ite_eq_right (by decide)]; exact hb0
          · rw [ite_eq_left rfl]; exact hb1
      have hseq_eq : seq = Fin.snoc s₀ (seq (Fin.last n)) := by
        conv_lhs => rw [← Fin.snoc_init_self seq, hinit_eq]
      have htarget_eq : hookLinearSeq (n + 1) x =
          Fin.snoc s₀ (hookLinearSeq (n + 1) x (Fin.last n)) := by
        conv_lhs => rw [← Fin.snoc_init_self (hookLinearSeq (n + 1) x), hookLinearSeq_init]
      change bc (wreathLinearChar (n + 1) seq) = _; conv_lhs => rw [hseq_eq]
      rw [hlast_val (seq (Fin.last n))]
      by_cases hla : seq (Fin.last n) = hookLinearSeq (n + 1) x (Fin.last n)
      · rw [ite_eq_left hla, ite_eq_left (by rw [hseq_eq, htarget_eq, hla])]
      · rw [ite_eq_right hla, ite_eq_right fun heq ↦ hla (congrFun heq (Fin.last n))]
    · have hps := hpair_sum (Fin.init seq); rw [ite_eq_right hinit_eq] at hps
      rw [ite_eq_right (fun heq ↦ hinit_eq (by rw [heq, hookLinearSeq_init]))]
      change bc (wreathLinearChar (n + 1) seq) = _; conv_lhs => rw [← Fin.snoc_init_self seq]
      rcases zmodTwo_cases (seq (Fin.last n)) with h0 | h1 <;> [rw [h0]; rw [h1]] <;> omega

/-- Unique linear constituent $L_{(2^n - x, 1^x)} \in \mathrm{Lin}(P_{2^n})$ of
$\chi^{(2^n - x, 1^x)}\downarrow_{P_{2^n}}$ (Theorem 3.2, `lem: unique_linear`). -/
noncomputable def uniqueLinearHookChar (n x : ℕ) : sylowTwoPowSubgroup n → ℂ :=
  wreathLinearChar n (hookLinearSeq n x)
/-- Defining equation for `uniqueLinearHookChar`. -/
theorem uniqueLinearHookChar_def (n x : ℕ) :
    uniqueLinearHookChar n x = wreathLinearChar n (hookLinearSeq n x) := rfl
/-- `uniqueLinearHookChar n x` belongs to `linearCharacters (sylowTwoPowSubgroup n)`. -/
theorem uniqueLinearHookChar_mem_linearCharacters (n x : ℕ) :
    uniqueLinearHookChar n x ∈ linearCharacters (sylowTwoPowSubgroup n) :=
  wreathLinearChar_mem_linearCharacters n (hookLinearSeq n x)
/-- Evaluation of `uniqueLinearHookChar n x` at `1` equals `1`. -/
@[simp] theorem uniqueLinearHookChar_apply_one (n x : ℕ) : uniqueLinearHookChar n x 1 = 1 :=
  (uniqueLinearHookChar_mem_linearCharacters n x).2
/-- `uniqueLinearHookChar n` is injective on $\{0, \dots, 2^n - 1\}$. -/
theorem uniqueLinearHookChar_injOn (n : ℕ) {x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : uniqueLinearHookChar n x = uniqueLinearHookChar n y) : x = y :=
  hookLinearSeq_injOn n hx hy (wreathLinearChar_injective n h)
/-- Bijection `Fin (2 ^ n) ≃ linearCharacters (sylowTwoPowSubgroup n)` via $x \mapsto L_x$. -/
noncomputable def uniqueLinearHookCharEquiv (n : ℕ) :
    Fin (2 ^ n) ≃ linearCharacters (sylowTwoPowSubgroup n) :=
  let _ : Finite (linearCharacters (sylowTwoPowSubgroup n)) :=
    Finite.of_equiv _ (wreathLinearCharEquiv n)
  let _ : Fintype (linearCharacters (sylowTwoPowSubgroup n)) := Fintype.ofFinite _
  Equiv.ofBijective
    (fun x : Fin (2 ^ n) ↦
      ⟨uniqueLinearHookChar n x.1, uniqueLinearHookChar_mem_linearCharacters n x.1⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (uniqueLinearHookChar_injOn n i.2 j.2 (congrArg Subtype.val hij)),
       by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
            natCard_linearCharacters_sylowTwoPowSubgroup n]⟩)

/-- **Theorem 3.2 (`lem: unique_linear`, `main.tex:234–237`)**: for $x < 2^n$ and
$L \in \mathrm{Lin}(P_{2^n})$, $[\chi^{(2^n - x, 1^x)}\downarrow_{P_{2^n}}, L] = 1$ iff
$L = \mathcal{X}(\mathrm{hookLinearSeq}\,n\,x)$. -/
theorem branchingCoeff_sylowTwoPow_hookPartition_linear (n : ℕ) {x : ℕ} (hx : x < 2 ^ n)
    {L : sylowTwoPowSubgroup n → ℂ} (hL : L ∈ linearCharacters (sylowTwoPowSubgroup n))
    [Decidable (L = wreathLinearChar n (hookLinearSeq n x))] :
    branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ (hookPartition (2 ^ n) x)) L =
      if L = wreathLinearChar n (hookLinearSeq n x) then 1 else 0 := by
  obtain ⟨seq, rfl⟩ := mem_linearCharacters_sylowTwoPowSubgroup_iff.mp hL
  rw [branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar n hx seq]
  by_cases hs : seq = hookLinearSeq n x
  · rw [ite_eq_left hs, ite_eq_left (congrArg _ hs)]
  · rw [ite_eq_right hs, ite_eq_right fun h ↦ hs (wreathLinearChar_injective n h)]

/-- Constituent form of **Theorem 3.2 (`lem: unique_linear`)**:
`wreathLinearChar n (hookLinearSeq n x)` is the unique linear constituent of
$\chi^{(2^n - x, 1^x)}\downarrow_{P_{2^n}}$, with multiplicity $1$. -/
theorem uniqueLinearConstituent_sylowTwoPow_hookPartition (n : ℕ) {x : ℕ} (hx : x < 2 ^ n) :
    (∀ L ∈ linearCharacters (sylowTwoPowSubgroup n),
      L ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup n).resFDRep (spechtModuleℂ (hookPartition (2 ^ n) x))).character ↔
        L = wreathLinearChar n (hookLinearSeq n x)) ∧
    branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ (hookPartition (2 ^ n) x))
      (wreathLinearChar n (hookLinearSeq n x)) = 1 := by
  classical
  refine ⟨fun L hL ↦ ?_, by
    rw [branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar n hx, ite_eq_left rfl]⟩
  rw [← branchingCoeff_pos_iff, branchingCoeff_sylowTwoPow_hookPartition_linear n hx hL]
  split_ifs with h <;> simp [h]

/-- **Theorem 3.1 (`thm: GMcKay`, `[GJLMS, Theorem 1.1]`, `main.tex:227–229`)**: for any Sylow
$2$-subgroup $P \in \mathrm{Syl}_2(\mathfrak{S}_{2^n})$ and hook $\lambda \in \mathcal{H}(2^n)$,
$\chi^\lambda\downarrow_P$ admits a unique linear constituent, with multiplicity $1$. -/
theorem existsUnique_linearConstituent_sylow_twoPow_hookPartition (n : ℕ)
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n))))
    {lam : (2 ^ n).Partition} (hlam : lam ∈ hookPartitions (2 ^ n)) :
    let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
    (∃! L : P → ℂ, L ∈ linearCharacters P ∧
      L ∈ irreducibleConstituents ℂ (P.toSubgroup.resFDRep (spechtModuleℂ lam)).character) ∧
    (∀ L ∈ linearCharacters P,
      L ∈ irreducibleConstituents ℂ (P.toSubgroup.resFDRep (spechtModuleℂ lam)).character →
      branchingCoeff P.toSubgroup (spechtModuleℂ lam) L = 1) := by
  intro _
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hlam
  obtain ⟨g, e0, hcoe, _⟩ := exists_conj_mulEquiv_sylow P (sylowTwoPow n)
  let e : P.toSubgroup ≃* P2 n := e0.trans (MulEquiv.subgroupCongr (coe_sylowTwoPow n))
  let L₀ : P → ℂ := wreathLinearChar n (hookLinearSeq n x) ∘ e
  have hbc_e : ∀ L : P → ℂ, L ∈ linearCharacters P →
      branchingCoeff P.toSubgroup (spechtModuleℂ (hookPartition (2 ^ n) x)) L =
        if L = L₀ then 1 else 0 := fun L hL ↦ by
    have hL' := (comp_mem_linearCharacters_mulEquiv_iff e.symm).mpr hL
    have hcomp : (L ∘ e.symm) ∘ e = L := funext fun y ↦ congrArg L (e.symm_apply_apply y)
    have htr := branchingCoeff_conj_mulEquiv e g (fun y ↦ hcoe y)
      (spechtModuleℂ (hookPartition (2 ^ n) x)) (L ∘ e.symm)
    rw [hcomp] at htr; rw [htr, branchingCoeff_sylowTwoPow_hookPartition_linear n hx hL']
    by_cases h : L ∘ e.symm = wreathLinearChar n (hookLinearSeq n x)
    · rw [ite_eq_left h, ite_eq_left (by rw [← hcomp, h])]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (funext fun y ↦ by
        simpa [L₀] using congrFun h' (e.symm y))]
  have hL₀_lin : L₀ ∈ linearCharacters P := (comp_mem_linearCharacters_mulEquiv_iff e).mpr
    (wreathLinearChar_mem_linearCharacters n (hookLinearSeq n x))
  have huniq : ∀ L ∈ linearCharacters P,
      L ∈ irreducibleConstituents ℂ
        (P.toSubgroup.resFDRep (spechtModuleℂ (hookPartition (2 ^ n) x))).character → L = L₀ :=
    fun L hL hc ↦ by
      have hpos := (branchingCoeff_pos_iff P.toSubgroup _ L).mpr hc
      rw [hbc_e L hL] at hpos; by_contra hne
      rw [ite_eq_right hne] at hpos; exact Nat.lt_irrefl 0 hpos
  exact ⟨⟨L₀, ⟨hL₀_lin, (branchingCoeff_pos_iff P.toSubgroup _ L₀).mp
      (by rw [hbc_e L₀ hL₀_lin, ite_eq_left rfl]; exact Nat.one_pos)⟩,
    fun L ⟨hL, hc⟩ ↦ huniq L hL hc⟩,
    fun L hL hc ↦ by rw [hbc_e L hL, ite_eq_left (huniq L hL hc)]⟩

/-! ### Section 3: Theorem 4.3 (`thm: 4.3`) and `[GN, Theorem 3.1]` -/

/-- Canonical isomorphism $(\prod_i W_{2, k_i}) \simeq^* \mathrm{compSylowSubgroup}\,k\,hk$. -/
noncomputable def compSylowMulEquiv {t n : ℕ} (k : Fin t → ℕ) (hk : ∑ i, 2 ^ k i = n) :
    (∀ i : Fin t, sylowTwoPowGroup (k i)) ≃* compSylowSubgroup k hk :=
  MonoidHom.ofInjective (f := (compPermHom (fun i ↦ 2 ^ k i) hk).comp
    (MonoidHom.piMap fun i : Fin t ↦
      TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (k i))) <|
    (compPermHom_injective (fun i ↦ 2 ^ k i) hk).comp fun _ _ h ↦
      funext fun i ↦ TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2 (k i)
        (congrFun h i)
private theorem prod_hookLinear_mem_lin {t : ℕ} (k : Fin t → ℕ) (xs : Fin t → ℕ) :
    (fun g : ∀ i : Fin t, G2 (k i) ↦
      ∏ i : Fin t, wreathLinearCharGroup (k i) (hookLinearSeq (k i) (xs i)) (g i)) ∈
      linearCharacters (∀ i : Fin t, G2 (k i)) :=
  ⟨mem_irreducibleCharacters_depPi_iff.mpr
    ⟨fun i ↦ wreathLinearCharGroup (k i) (hookLinearSeq (k i) (xs i)),
     fun i ↦ wreathLinearCharGroup_mem_irreducibleCharacters (k i) _, rfl⟩, by simp⟩
/-- External product linear character $\phi(h_1, \dots, h_t)$ on `compSylowSubgroup k hk`. -/
noncomputable def compLinearChar {t n : ℕ} (k : Fin t → ℕ) (hk : ∑ i, 2 ^ k i = n)
    (xs : Fin t → ℕ) : compSylowSubgroup k hk → ℂ :=
  fun x ↦ ∏ i : Fin t, wreathLinearCharGroup (k i) (hookLinearSeq (k i) (xs i))
    ((compSylowMulEquiv k hk).symm x i)
/-- `compLinearChar k hk xs` belongs to `linearCharacters (compSylowSubgroup k hk)`. -/
theorem compLinearChar_mem_linearCharacters {t n : ℕ} (k : Fin t → ℕ) (hk : ∑ i, 2 ^ k i = n)
    (xs : Fin t → ℕ) : compLinearChar k hk xs ∈ linearCharacters (compSylowSubgroup k hk) :=
  (comp_mem_linearCharacters_mulEquiv_iff (compSylowMulEquiv k hk).symm).mpr
    (prod_hookLinear_mem_lin k xs)
/-- External product linear character $\phi(h_1, \dots, h_t)$ on `binarySylowSubgroup n`
(`main.tex:306–307`). -/
noncomputable def binaryLinearChar (n : ℕ)
    (xs : Fin (binaryExponents n).length → ℕ) : binarySylowSubgroup n → ℂ :=
  fun x ↦ ∏ i : Fin (binaryExponents n).length,
    wreathLinearCharGroup (binaryExponents n)[i]
      (hookLinearSeq (binaryExponents n)[i] (xs i)) ((binarySylowMulEquiv n).symm x i)
/-- Defining equation for `binaryLinearChar`. -/
theorem binaryLinearChar_def (n : ℕ) (xs : Fin (binaryExponents n).length → ℕ) :
    binaryLinearChar n xs = fun x ↦ ∏ i : Fin (binaryExponents n).length,
      wreathLinearCharGroup (binaryExponents n)[i]
        (hookLinearSeq (binaryExponents n)[i] (xs i)) ((binarySylowMulEquiv n).symm x i) := rfl
/-- `binaryLinearChar n xs` belongs to `linearCharacters (binarySylowSubgroup n)`. -/
theorem binaryLinearChar_mem_linearCharacters (n : ℕ)
    (xs : Fin (binaryExponents n).length → ℕ) :
    binaryLinearChar n xs ∈ linearCharacters (binarySylowSubgroup n) :=
  (comp_mem_linearCharacters_mulEquiv_iff (binarySylowMulEquiv n).symm).mpr
    (prod_hookLinear_mem_lin (fun i : Fin (binaryExponents n).length ↦ (binaryExponents n)[i]) xs)
/-- Evaluation of `binaryLinearChar n xs` at `1` equals `1`. -/
@[simp] theorem binaryLinearChar_apply_one (n : ℕ) (xs : Fin (binaryExponents n).length → ℕ) :
    binaryLinearChar n xs 1 = 1 := (binaryLinearChar_mem_linearCharacters n xs).2

/-- Bijection `(∀ i : Fin t, Fin (2 ^ k i)) ≃ linearCharacters (compSylowSubgroup k hk)`
(`main.tex:306–307`). -/
noncomputable def compLinearCharEquiv {t n : ℕ} (k : Fin t → ℕ) (hk : ∑ i, 2 ^ k i = n) :
    (∀ i : Fin t, Fin (2 ^ k i)) ≃ linearCharacters (compSylowSubgroup k hk) := by
  refine Equiv.ofBijective
    (fun xs ↦ ⟨compLinearChar k hk (fun i ↦ (xs i).1), compLinearChar_mem_linearCharacters k hk _⟩)
    ⟨fun xs₁ xs₂ h ↦ funext fun i ↦ Fin.ext ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · have hg : ∀ g : ∀ j : Fin t, sylowTwoPowGroup (k j),
        (∏ j : Fin t, wreathLinearCharGroup (k j) (hookLinearSeq (k j) (xs₁ j).1) (g j)) =
          ∏ j : Fin t, wreathLinearCharGroup (k j) (hookLinearSeq (k j) (xs₂ j).1) (g j) :=
      fun g ↦ by
        have hv := congrFun (congrArg Subtype.val h) (compSylowMulEquiv k hk g)
        simpa [compLinearChar] using hv
    exact hookLinearSeq_injOn (k i) (xs₁ i).2 (xs₂ i).2 (wreathLinearCharGroup_injective (k i)
      (eq_of_prod_depPi_irreducibleCharacters_eq
        (fun j ↦ wreathLinearCharGroup_mem_irreducibleCharacters (k j) _)
        (fun j ↦ wreathLinearCharGroup_mem_irreducibleCharacters (k j) _) hg i))
  · have hLg := (comp_mem_linearCharacters_mulEquiv_iff (compSylowMulEquiv k hk)).mpr hL
    obtain ⟨φ, hφirr, hφeq⟩ := mem_irreducibleCharacters_depPi_iff.mp hLg.1
    have hφlin : ∀ i : Fin t, φ i ∈ linearCharacters (sylowTwoPowGroup (k i)) := fun i ↦ by
      refine ⟨hφirr i, ?_⟩
      choose d _ hdeq using fun j ↦ exists_pos_degree_of_mem_irreducibleCharacters (hφirr j)
      have hprod1 : (∏ j : Fin t, d j : ℕ) = 1 := Nat.cast_injective (R := ℂ) (by
        rw [Nat.cast_prod, Nat.cast_one]; have h1 := congrFun hφeq 1
        simp only [Function.comp_apply, map_one, hL.2, Pi.one_apply, hdeq] at h1; exact h1.symm)
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)] at hprod1
      rw [hdeq i, Nat.eq_one_of_mul_eq_one_right hprod1, Nat.cast_one]
    have hex : ∀ i : Fin t, ∃ x : Fin (2 ^ k i),
        φ i = wreathLinearCharGroup (k i) (hookLinearSeq (k i) x.1) := fun i ↦ by
      let z : linearCharacters (sylowTwoPowSubgroup (k i)) :=
        ⟨fun u ↦ φ i ((sylowTwoPowMulEquiv (k i)).symm u),
          (comp_mem_linearCharacters_mulEquiv_iff (sylowTwoPowMulEquiv (k i)).symm).mpr (hφlin i)⟩
      refine ⟨(uniqueLinearHookCharEquiv (k i)).symm z, funext fun w ↦ ?_⟩
      have hy := congrFun (congrArg Subtype.val
        ((uniqueLinearHookCharEquiv (k i)).apply_symm_apply z)) (sylowTwoPowMulEquiv (k i) w)
      change wreathLinearCharGroup (k i) (hookLinearSeq (k i) _)
          ((sylowTwoPowMulEquiv (k i)).symm (sylowTwoPowMulEquiv (k i) w)) =
        φ i ((sylowTwoPowMulEquiv (k i)).symm (sylowTwoPowMulEquiv (k i) w)) at hy
      rw [MulEquiv.symm_apply_apply] at hy; exact hy.symm
    choose xs hxs using hex
    refine ⟨xs, Subtype.ext (funext fun x ↦ ?_)⟩
    have hx := congrFun hφeq ((compSylowMulEquiv k hk).symm x)
    simp only [Function.comp_apply, MulEquiv.apply_symm_apply] at hx
    change compLinearChar k hk (fun i ↦ (xs i).1) x = L x
    rw [hx, compLinearChar]; exact Finset.prod_congr rfl fun i _ ↦ (congrFun (hxs i) _).symm

/-- Complete classification of `linearCharacters (binarySylowSubgroup n)` (`main.tex:306–307`). -/
noncomputable def binaryLinearCharEquiv (n : ℕ) :
    (∀ i : Fin (binaryExponents n).length, Fin (2 ^ (binaryExponents n)[i])) ≃
      linearCharacters (binarySylowSubgroup n) :=
  (compLinearCharEquiv (fun i : Fin (binaryExponents n).length ↦ (binaryExponents n)[i])
    (sum_binaryBlockSizes n)).trans <| linearCharactersEquivOfMulEquiv <| MulEquiv.subgroupCongr
      (compSylowSubgroup_eq_binarySylowSubgroup (fun i j hij ↦
        List.pairwise_iff_getElem.mp (binaryExponents_sorted_gt n) i.1 j.1 i.2 j.2 hij)
        (sum_binaryBlockSizes n)).symm

/-- **Theorem 4.3 (`thm: 4.3`, `main.tex:310–320`) on `compSylowSubgroup k hk`**:
$[\chi^{(n - x, 1^x)}\downarrow_{P}, \phi(h_1, \dots, h_t)] = \binom{t - 1}{x - \sum_i x_i}$. -/
theorem branchingCoeff_hookPartition_compLinearChar {t n : ℕ} (ht : 1 ≤ t)
    (k : Fin t → ℕ) (hk : ∑ i, 2 ^ k i = n) {x : ℕ} (hx : x < n)
    {xs : Fin t → ℕ} (hxs : ∀ i, xs i < 2 ^ k i) :
    branchingCoeff (compSylowSubgroup k hk) (spechtModuleℂ (hookPartition n x))
      (compLinearChar k hk xs) = intBinom (t - 1) ((x : ℤ) - ∑ i : Fin t, (xs i : ℤ)) := by
  let _ : Fintype (compSylowSubgroup k hk) := Fintype.ofFinite _
  let _ : ∀ i : Fin t, Fintype (G2 (k i)) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ i : Fin t, Fintype (P2 (k i)) := fun _ ↦ Fintype.ofFinite _
  have hbc : branchingCoeff (compSylowSubgroup k hk) (spechtModuleℂ (hookPartition n x))
        (compLinearChar k hk xs) =
      ∑ mu : (∀ i : Fin t, (2 ^ k i).Partition), multiLR (fun i ↦ 2 ^ k i) hk (hookPartition n x) mu
        * ∏ i : Fin t, branchingCoeff (P2 (k i)) (spechtModuleℂ (mu i))
            (uniqueLinearHookChar (k i) (xs i)) := by
    apply Nat.cast_injective (R := ℂ)
    rw [cast_branchingCoeff (compSylowSubgroup k hk) _
      (compLinearChar_mem_linearCharacters k hk xs).1,
      ← Nat.card_congr (compSylowMulEquiv k hk).toEquiv, Nat.card_pi, Nat.cast_prod,
      ← Finset.prod_inv_distrib, ← Fintype.sum_equiv (compSylowMulEquiv k hk).toEquiv
      (fun g : ∀ i : Fin t, G2 (k i) ↦ (spechtModuleℂ (hookPartition n x)).character
          (compPermHom (fun i ↦ 2 ^ k i) hk (fun i ↦ toPerm (k i) (g i))) *
          ∏ i : Fin t, wreathLinearCharGroup (k i) (hookLinearSeq (k i) (xs i)) (g i)⁻¹) _
      fun g ↦ by simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, compLinearChar, map_inv,
        MulEquiv.symm_apply_apply]; rfl]
    simp_rw [fun g : ∀ i : Fin t, G2 (k i) ↦
      show (spechtModuleℂ (hookPartition n x)).character
          (compPermHom (fun i ↦ 2 ^ k i) hk (fun i ↦ toPerm (k i) (g i))) = _ from
        character_res_compPermHom_spechtModuleℂ (fun i ↦ 2 ^ k i) hk (hookPartition n x)
          (fun i ↦ toPerm (k i) (g i)), Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, mul_left_comm, Nat.cast_mul, Nat.cast_prod]
    congr 1; simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i w ↦ (spechtModuleℂ (mu i)).character (toPerm (k i) w) *
      wreathLinearCharGroup (k i) (hookLinearSeq (k i) (xs i)) w⁻¹), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [cast_branchingCoeff (P2 (k i)) (spechtModuleℂ (mu i))
      (uniqueLinearHookChar_mem_linearCharacters (k i) (xs i)).1,
      ← Nat.card_congr (e2 (k i)).toEquiv]; congr 1
    exact Fintype.sum_equiv (e2 (k i)).toEquiv _ _ fun w ↦ by
      simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, coe_sylowTwoPowMulEquiv_apply,
        uniqueLinearHookChar_def, wreathLinearChar_apply, map_inv, MulEquiv.symm_apply_apply]
  rw [hbc]; let mu₀ : ∀ i : Fin t, (2 ^ k i).Partition := fun i ↦ hookPartition (2 ^ k i) (xs i)
  rw [Finset.sum_eq_single mu₀]
  · rw [Finset.prod_eq_one fun i _ ↦ by
        rw [uniqueLinearHookChar_def,
          branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar (k i) (hxs i), ite_eq_left rfl],
      mul_one]
    exact multiLR_hookPartition_eq_intBinom ht (fun i ↦ 2 ^ k i) hk hx hxs
  · intro mu _ hne
    by_cases hmlr : multiLR (fun i ↦ 2 ^ k i) hk (hookPartition n x) mu = 0
    · simp [hmlr]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      obtain ⟨y, hy, hyeq⟩ := (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp
        (mem_hookPartitions_of_multiLR_ne_zero (fun i ↦ 2 ^ k i) hk
          (hookPartition_mem_hookPartitions hx) hmlr i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [hyeq, uniqueLinearHookChar_def,
          branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar (k i) hy]
        exact ite_eq_right fun heq ↦ hi (by rw [hyeq, ← hookLinearSeq_injOn (k i) (hxs i) hy heq])),
        mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ mu₀) hm

/-- **Theorem 4.3 (`thm: 4.3`, `main.tex:310–320`) on `binarySylowSubgroup n`**: for $1 \le n$,
$x < n$, and $x_i < 2^{k_i}$,
$[\chi^{(n - x, 1^x)}\downarrow_{P_n}, \phi(h_1, \dots, h_t)] = \binom{t - 1}{x - \sum_i x_i}$. -/
theorem branchingCoeff_hookPartition_binaryLinearChar {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < n)
    {xs : Fin (binaryExponents n).length → ℕ} (hxs : ∀ i, xs i < 2 ^ (binaryExponents n)[i]) :
    branchingCoeff (binarySylowSubgroup n) (spechtModuleℂ (hookPartition n x))
      (binaryLinearChar n xs) =
      intBinom ((binaryExponents n).length - 1) ((x : ℤ) - ∑ i, (xs i : ℤ)) := by
  have ht : 1 ≤ (binaryExponents n).length := by
    by_contra h0
    have : n = 0 := binaryExponents_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega))
    omega
  let e : binarySylowSubgroup n ≃*
      compSylowSubgroup (fun i : Fin (binaryExponents n).length ↦ (binaryExponents n)[i])
        (sum_binaryBlockSizes n) :=
    MulEquiv.subgroupCongr (compSylowSubgroup_eq_binarySylowSubgroup (fun i j hij ↦
      List.pairwise_iff_getElem.mp (binaryExponents_sorted_gt n) i.1 j.1 i.2 j.2 hij)
      (sum_binaryBlockSizes n)).symm
  have hcomp : binaryLinearChar n xs =
      compLinearChar (fun i : Fin (binaryExponents n).length ↦ (binaryExponents n)[i])
        (sum_binaryBlockSizes n) xs ∘ e := funext fun y ↦ by
    have hsymm : (compSylowMulEquiv _ (sum_binaryBlockSizes n)).symm (e y) =
        (binarySylowMulEquiv n).symm y := by
      apply binarySylowHom_injective n; rw [binarySylowHom_binarySylowMulEquiv_symm]
      exact MonoidHom.apply_ofInjective_symm _ (e y)
    simp only [Function.comp_apply, binaryLinearChar, compLinearChar, hsymm]
  rw [hcomp, branchingCoeff_conj_mulEquiv e 1 (fun _ ↦ by simp [e])]
  exact branchingCoeff_hookPartition_compLinearChar ht _ (sum_binaryBlockSizes n) hx hxs

/-- **Theorem 4.3 (`thm: 4.3`, `main.tex:306–320`)** for any Sylow $2$-subgroup $P$:
given $n = \sum_{i = 1}^t 2^{k_i}$ strictly decreasing ($1 \le n$), there is a bijection
`e : (∀ i : Fin t, Fin (2 ^ k i)) ≃ linearCharacters P` with
$[\chi^{(n - x, 1^x)}\downarrow_P, e(\mathrm{xs})] = \binom{t - 1}{x - \sum_i x_i}$. -/
theorem exists_sylow_linearChar_bijection_branchingCoeff {t n : ℕ} (hn : 1 ≤ n)
    (k : Fin t → ℕ) (hanti : StrictAnti k) (hk : ∑ i, 2 ^ k i = n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) :
    ∃ e : (∀ i : Fin t, Fin (2 ^ k i)) ≃ linearCharacters P,
      ∀ {x : ℕ}, x < n → ∀ (xs : ∀ i : Fin t, Fin (2 ^ k i)),
        branchingCoeff P.toSubgroup (spechtModuleℂ (hookPartition n x)) (e xs).1 =
          intBinom (t - 1) ((x : ℤ) - ∑ i : Fin t, ((xs i : ℕ) : ℤ)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht : 1 ≤ t := by
    by_contra h0; obtain rfl : t = 0 := by omega
    simp at hk; omega
  obtain ⟨g, eP, hcoe, _⟩ := exists_conj_mulEquiv_sylow P (binarySylow n)
  let eAll : P.toSubgroup ≃* compSylowSubgroup k hk :=
    eP.trans (MulEquiv.subgroupCongr (compSylowSubgroup_eq_binarySylowSubgroup hanti hk).symm)
  refine ⟨(compLinearCharEquiv k hk).trans (linearCharactersEquivOfMulEquiv eAll),
    fun {x} hx xs ↦ ?_⟩
  change branchingCoeff P.toSubgroup (spechtModuleℂ (hookPartition n x))
      (compLinearChar k hk (fun i ↦ (xs i).1) ∘ eAll) = _
  rw [branchingCoeff_conj_mulEquiv eAll g (fun y ↦ hcoe y)]
  exact branchingCoeff_hookPartition_compLinearChar ht k hk hx (fun i ↦ (xs i).2)

private theorem exists_tuple_le_sum_eq :
    ∀ {t : ℕ} (a : Fin t → ℕ) (m : ℕ), m ≤ ∑ i : Fin t, a i →
      ∃ xs : Fin t → ℕ, (∀ i, xs i ≤ a i) ∧ ∑ i : Fin t, xs i = m
  | 0, _, m, hm => by obtain rfl : m = 0 := by simp at hm; omega
                      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | t + 1, a, m, hm => by
    rw [Fin.sum_univ_succ] at hm; let x₀ := min m (a 0)
    obtain ⟨xs', hle', hsum'⟩ :=
      exists_tuple_le_sum_eq (fun j : Fin t ↦ a j.succ) (m - x₀) (by dsimp [x₀]; omega)
    refine ⟨Fin.cons x₀ xs', fun i ↦ Fin.cases (Nat.min_le_right m (a 0)) hle' i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hsum', x₀]; omega

/-- **`[GN, Theorem 3.1]` (`main.tex:322–323`)**: for $n \ge 1$, any Sylow $2$-subgroup
$P \in \mathrm{Syl}_2(\mathfrak{S}_n)$, and any hook partition $h \in \mathcal{H}(n)$,
$\chi^h\downarrow_P$ admits a linear constituent. -/
theorem exists_linear_constituent_of_isHookPartition {n : ℕ} (hn : 1 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) [Fintype P]
    {h : n.Partition} (hh : h ∈ hookPartitions n) :
    ∃ L ∈ linearCharacters P,
      L ∈ irreducibleConstituents ℂ (P.toSubgroup.resFDRep (spechtModuleℂ h)).character := by
  obtain ⟨x, hx, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition hn).mp hh
  set t := (binaryExponents n).length; let k : Fin t → ℕ := fun i ↦ (binaryExponents n)[i]
  have hk : ∑ i : Fin t, 2 ^ k i = n := sum_two_pow_binaryExponents n
  obtain ⟨e, he⟩ := exists_sylow_linearChar_bijection_branchingCoeff hn k
    (fun i j hij ↦ List.pairwise_iff_getElem.mp (binaryExponents_sorted_gt n) i.1 j.1 i.2 j.2 hij)
    hk P
  have ht : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by
    have : n = 0 := binaryExponents_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero h0); omega
  have hsum_a : ∑ i : Fin t, (2 ^ k i - 1) = n - t := by
    have hadd : (∑ i : Fin t, (2 ^ k i - 1)) + ∑ _i : Fin t, 1 = n := by
      rw [← hk, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel Nat.one_le_two_pow
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  let m : ℕ := min x (n - t)
  obtain ⟨xs_nat, hle, hsum⟩ := exists_tuple_le_sum_eq (fun i : Fin t ↦ 2 ^ k i - 1) m
    (by rw [hsum_a]; exact Nat.min_le_right x (n - t))
  let xs : ∀ i : Fin t, Fin (2 ^ k i) := fun i ↦
    ⟨xs_nat i, by have := hle i; have := Nat.one_le_two_pow (n := k i); omega⟩
  refine ⟨(e xs).1, (e xs).2, (branchingCoeff_pos_iff P.toSubgroup _ (e xs).1).mp ?_⟩
  rw [he hx xs, show (∑ i : Fin t, ((xs i : ℕ) : ℤ)) = (m : ℤ) by exact_mod_cast hsum,
    ← Int.natCast_sub (Nat.min_le_left x (n - t)), intBinom_natCast]
  exact Nat.choose_pos (by omega)

/-! ### Section 4: Decomposition of $\chi^{(2^n - 1, 1)}\downarrow_{P_{2^n}}$ (Lemma 4.4) -/

/-- Recursive irreducible constituents $\theta_0, \dots, \theta_{n - 1} \in \mathrm{Irr}(W_{2, n})$
of $\chi^{(2^n - 1, 1)}\downarrow_{P_{2^n}}$ (`main.tex:326–338`), with $\theta_0 = L_{(2^n-1, 1)}$
and $\theta_{k + 1} = (1_{W_{2, n - 1}} \times \theta_k)\uparrow^{W_{2, n}}$. -/
noncomputable def hookOneConstituentGroup : ∀ (n : ℕ), Fin n → sylowTwoPowGroup n → ℂ
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (wreathLinearCharGroup (n + 1) (hookLinearSeq (n + 1) 1))
      (fun j : Fin n ↦ wreathIndChar (G := sylowTwoPowGroup n) 1 (hookOneConstituentGroup n j)) i
/-- `hookOneConstituentGroup (n + 1) 0` is the linear constituent `L_{(2^{n+1} - 1, 1)}`. -/
@[simp] theorem hookOneConstituentGroup_zero (n : ℕ) :
    hookOneConstituentGroup (n + 1) 0 =
      wreathLinearCharGroup (n + 1) (hookLinearSeq (n + 1) 1) := rfl
/-- `hookOneConstituentGroup (n + 1) j.succ` is $(1 \times \theta_j)\uparrow^{W_{2, n+1}}$. -/
@[simp] theorem hookOneConstituentGroup_succ (n : ℕ) (j : Fin n) :
    hookOneConstituentGroup (n + 1) j.succ =
      wreathIndChar (G := sylowTwoPowGroup n) 1 (hookOneConstituentGroup n j) := rfl
/-- Degree of `hookOneConstituentGroup n k`: $\theta_k(1) = 2^k$. -/
@[simp] theorem hookOneConstituentGroup_apply_one :
    ∀ (n : ℕ) (k : Fin n), hookOneConstituentGroup n k 1 = (2 ^ k.1 : ℂ)
  | 0, k => k.elim0
  | n + 1, k => by
    cases k using Fin.cases with
    | zero => simp [wreathLinearCharGroup_apply_one]
    | succ j =>
      change wreathIndChar (G := G2 n) 1 (hookOneConstituentGroup n j) 1 = _
      rw [wreathIndChar_one, Pi.one_apply, mul_one, hookOneConstituentGroup_apply_one n j,
        Fin.val_succ, pow_succ']
/-- Every `hookOneConstituentGroup n k` is distinct from the trivial character `1`. -/
theorem hookOneConstituentGroup_ne_one :
    ∀ (n : ℕ) (k : Fin n), hookOneConstituentGroup n k ≠ 1
  | 0, k => k.elim0
  | n + 1, k => by
    cases k using Fin.cases with
    | zero =>
      intro heq
      rw [hookOneConstituentGroup_zero, ← wreathLinearCharGroup_zero_seq (n + 1),
        ← hookLinearSeq_zero_arg (n + 1)] at heq
      have := hookLinearSeq_injOn (n + 1)
        (lt_of_lt_of_le one_lt_two (two_le_two_pow_of_pos (Nat.succ_pos n)))
        (Nat.two_pow_pos (n + 1)) (wreathLinearCharGroup_injective (n + 1) heq); omega
    | succ j =>
      intro heq; have h1 := congrFun heq 1
      rw [hookOneConstituentGroup_apply_one, Pi.one_apply, Fin.val_succ] at h1
      have : 2 ^ (j.1 + 1) = 1 := by exact_mod_cast h1
      have := two_le_two_pow_of_pos (Nat.succ_pos j.1); omega
/-- Every `hookOneConstituentGroup n k` belongs to `TauCeti.irreducibleCharacters ℂ W_{2, n}`. -/
theorem hookOneConstituentGroup_mem_irreducibleCharacters :
    ∀ (n : ℕ) (k : Fin n),
      hookOneConstituentGroup n k ∈
        irreducibleCharacters ℂ (TauCeti.PermutationWreathProduct.iteratedCyclicWreath 2 n)
  | 0, k => k.elim0
  | n + 1, k => by
    cases k using Fin.cases with
    | zero => exact wreathLinearCharGroup_mem_irreducibleCharacters (n + 1) _
    | succ j =>
      exact wreathIndChar_mem_irreducibleCharacters (G := G2 n)
        (one_mem_linearCharacters _).1 (hookOneConstituentGroup_mem_irreducibleCharacters n j)
        (hookOneConstituentGroup_ne_one n j).symm
/-- Injectivity of `k ↦ hookOneConstituentGroup n k` (degrees $2^k$ are pairwise distinct). -/
theorem hookOneConstituentGroup_injective (n : ℕ) :
    Function.Injective (hookOneConstituentGroup n) := fun i j hij ↦ by
  have h1 := congrFun hij 1
  rw [hookOneConstituentGroup_apply_one, hookOneConstituentGroup_apply_one] at h1
  exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) (by exact_mod_cast h1))

/-- Explicit irreducible constituents $\theta_k \in \mathrm{Irr}(P_{2^n})$ of
$\chi^{(2^n - 1, 1)}\downarrow_{P_{2^n}}$ transported to `sylowTwoPowSubgroup n`. -/
noncomputable def hookOneConstituent (n : ℕ) (k : Fin n) : sylowTwoPowSubgroup n → ℂ :=
  fun x ↦ hookOneConstituentGroup n k ((sylowTwoPowMulEquiv n).symm x)
/-- Defining equation for `hookOneConstituent`. -/
theorem hookOneConstituent_def (n : ℕ) (k : Fin n) :
    hookOneConstituent n k =
      fun x ↦ hookOneConstituentGroup n k ((sylowTwoPowMulEquiv n).symm x) := rfl
/-- Every `hookOneConstituent n k` is an irreducible character of `sylowTwoPowSubgroup n`. -/
theorem hookOneConstituent_mem_irreducibleCharacters (n : ℕ) (k : Fin n) :
    hookOneConstituent n k ∈ irreducibleCharacters ℂ (sylowTwoPowSubgroup n) :=
  fun_comp_mem_irr (e2 n).symm (hookOneConstituentGroup_mem_irreducibleCharacters n k)
/-- Degree of `hookOneConstituent n k`: $\theta_k(1) = 2^k$. -/
@[simp] theorem hookOneConstituent_apply_one (n : ℕ) (k : Fin n) :
    hookOneConstituent n k 1 = (2 ^ k.1 : ℂ) := by simp [hookOneConstituent]
/-- Injectivity of `k ↦ hookOneConstituent n k`. -/
theorem hookOneConstituent_injective (n : ℕ) : Function.Injective (hookOneConstituent n) :=
  fun _ _ hij ↦ hookOneConstituentGroup_injective n (funext fun w ↦ by
    simpa [hookOneConstituent] using congrFun hij (e2 n w))

private theorem branchingCoeff_sylowTwoPow_hookZero (n : ℕ) {φ : G2 n → ℂ}
    (hφ : φ ∈ irreducibleCharacters ℂ (G2 n)) [Decidable (φ = 1)] :
    branchingCoeff (P2 n) (spechtModuleℂ (hookPartition (2 ^ n) 0))
      (fun x ↦ φ ((e2 n).symm x)) = if φ = 1 then 1 else 0 := by
  let _ : Fintype (G2 n) := Fintype.ofFinite _; let _ : Fintype (P2 n) := Fintype.ofFinite _
  let _ : Invertible (Nat.card (G2 n) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨U, hU, hUchar⟩ := exists_simple_fdRep_of_mem_irreducibleCharacters hφ; let _ := hU
  let T : FDRep ℂ (G2 n) := FDRep.ofLinearCharacter (1 : G2 n →* ℂˣ)
  have hTchar : T.character = (1 : G2 n → ℂ) :=
    funext fun _ ↦ by simp [T, FDRep.char_ofLinearCharacter]
  apply Nat.cast_injective (R := ℂ)
  rw [cast_branchingCoeff (P2 n) _ (fun_comp_mem_irr (e2 n).symm hφ),
    ← Nat.card_congr (e2 n).toEquiv, ← Fintype.sum_equiv (e2 n).toEquiv
      (fun w : G2 n ↦ T.character w * U.character w⁻¹) _ fun w ↦ by
        rw [hTchar, hUchar, Pi.one_apply, Nat.Partition.hookPartition_zero Nat.one_le_two_pow,
          TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_indiscrete]
        simp only [Int.cast_one, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_inv,
          MulEquiv.symm_apply_apply],
    ← TauCeti.ClassFunction.characterPairing_ofFDRep,
    TauCeti.ClassFunction.characterPairing_ofFDRep_orthonormal]
  by_cases h1 : φ = 1
  · simp [h1, FDRep.nonempty_iso_of_character_eq T U (hTchar.trans (h1.symm.trans hUchar.symm))]
  · simp [h1, show ¬ Nonempty (T ≅ U) from fun ⟨e⟩ ↦
      h1 (hUchar.symm.trans ((FDRep.char_iso e).symm.trans hTchar))]

private theorem sum_lr_hookOne {m : ℕ} (hm : 1 ≤ m) (f g : (2 ^ m).Partition → ℕ) :
    (∑ μ : (2 ^ m).Partition, ∑ ν : (2 ^ m).Partition,
      littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ m + 2 ^ m) 1) * f μ * g ν) =
      f (hookPartition (2 ^ m) 0) * g (hookPartition (2 ^ m) 0) +
      f (hookPartition (2 ^ m) 0) * g (hookPartition (2 ^ m) 1) +
      f (hookPartition (2 ^ m) 1) * g (hookPartition (2 ^ m) 0) := by
  classical
  have h1lt : 1 < 2 ^ m := lt_of_lt_of_le one_lt_two (two_le_two_pow_of_pos hm)
  let h0 := hookPartition (2 ^ m) 0; let h1 := hookPartition (2 ^ m) 1
  have h01 : h0 ≠ h1 := fun h ↦ by have := hookPartition_injective (Nat.two_pow_pos m) h1lt h; omega
  have hlr : ∀ μ ν : (2 ^ m).Partition,
      littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ m + 2 ^ m) 1) =
        if (μ = h0 ∧ ν = h0) ∨ (μ = h0 ∧ ν = h1) ∨ (μ = h1 ∧ ν = h0) then 1 else 0 := fun μ ν ↦ by
    by_cases hz : littlewoodRichardsonCoeff μ ν (hookPartition (2 ^ m + 2 ^ m) 1) = 0
    · rw [hz]; symm; refine ite_eq_right fun hc ↦ ?_
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rw [littlewoodRichardsonCoeff_hookPartition (by omega) (by omega) (by omega)] at hz
          simp at hz
    · obtain ⟨hμh, hνh⟩ := mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero
        (hookPartition_mem_hookPartitions (by omega : 1 < 2 ^ m + 2 ^ m)) hz
      obtain ⟨a, ha, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hμh
      obtain ⟨b, hb, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hνh
      rw [littlewoodRichardsonCoeff_hookPartition (by omega) ha hb] at hz ⊢
      have hab : a + b = 1 ∨ a + b + 1 = 1 := by
        by_contra hn; rw [ite_eq_right hn] at hz; exact hz rfl
      rw [ite_eq_left hab, ite_eq_left]
      rcases (show (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  simp_rw [hlr]
  rw [← Finset.sum_subset (Finset.subset_univ {h0, h1}) fun μ _ hμ ↦ Finset.sum_eq_zero fun ν _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ; simp [hμ.1, hμ.2],
    Finset.sum_pair h01, ← Finset.sum_subset (Finset.subset_univ {h0, h1}) fun ν _ hν ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hν; simp [hν.1, hν.2, h01],
    Finset.sum_pair h01, Finset.sum_eq_single h0 (fun ν _ hν ↦ by simp [h01.symm, hν])
      (fun hm ↦ absurd (Finset.mem_univ h0) hm)]
  simp [h01, h01.symm]; rfl

/-- **Exact branching multiplicity formula for Lemma 4.4 (`lem: hook-1`)**: for $n \ge 1$ and
$\chi \in \mathrm{Irr}(P_{2^n})$, $[\chi^{(2^n - 1, 1)}\downarrow_{P_{2^n}}, \chi] = 1$ if
$\chi = \theta_k$ for some $k : \mathrm{Fin}\,n$, and $0$ otherwise. -/
theorem branchingCoeff_sylowTwoPow_hookOne :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {χ : sylowTwoPowSubgroup n → ℂ},
      χ ∈ irreducibleCharacters ℂ (sylowTwoPowSubgroup n) →
      ∀ [Decidable (∃ k : Fin n, χ = hookOneConstituent n k)],
      branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ (hookPartition (2 ^ n) 1)) χ =
        if ∃ k : Fin n, χ = hookOneConstituent n k then 1 else 0
  | 0, hn, _, _, _ => absurd hn (by omega)
  | 1, _, χ, hχ, _ => by
    classical
    have hlin : χ ∈ linearCharacters (P2 1) := ⟨hχ, by
      let _ : Invertible (Nat.card (P2 1) : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
      have hsq := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := P2 1)
      rw [natCard_sylowTwoPowSubgroup 1] at hsq
      have hpos := TauCeti.characterDegree_pos ℂ i
      have hle := Finset.single_le_sum (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [TauCeti.irreducibleCharacter_one,
        show TauCeti.characterDegree ℂ i = 1 by norm_num at hsq; nlinarith, Nat.cast_one]⟩
    rw [branchingCoeff_sylowTwoPow_hookPartition_linear 1 (by decide : 1 < 2 ^ 1) hlin]
    by_cases h : χ = wreathLinearChar 1 (hookLinearSeq 1 1)
    · rw [ite_eq_left h, ite_eq_left ⟨0, h⟩]
    · rw [ite_eq_right h, ite_eq_right fun ⟨k, hk⟩ ↦ h (by fin_cases k; exact hk)]
  | n + 2, _, χ, hχ, _ => by
    classical
    let _ : Finite (W2 (n + 1)) := Finite.of_equiv _ (w2EquivSucc (n + 1)).symm.toEquiv
    have hm1 : 1 ≤ n + 1 := Nat.succ_pos n
    let lam := hookPartition (2 ^ (n + 2)) 1
    let bc := branchingCoeff (P2 (n + 2)) (spechtModuleℂ lam)
    have hχg : (fun w : W2 (n + 1) ↦ χ (w2ToSubgroup (n + 1) w)) ∈
        irreducibleCharacters ℂ (W2 (n + 1)) := fun_comp_mem_irr (w2ToSubgroup (n + 1)) hχ
    have hχ_rec : χ = fun y ↦ (fun w : W2 (n + 1) ↦ χ (w2ToSubgroup (n + 1) w))
        ((w2ToSubgroup (n + 1)).symm y) := funext fun y ↦ by simp
    rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := G2 (n + 1))).mp hχg with
      ⟨φ, hφ, α, hα, heq⟩ | ⟨φ₁, hφ₁, φ₂, hφ₂, hne, heq⟩
    · have hχ_eq : χ = fun y ↦ wreathExtendChar (G := G2 (n + 1)) (X := ZMod 2)
          φ α ((w2ToSubgroup (n + 1)).symm y) := by rw [hχ_rec, heq]
      by_cases hφ1 : φ = 1
      · subst hφ1
        have hlin : χ ∈ linearCharacters (P2 (n + 2)) := ⟨hχ, by
          rw [hχ_eq]; dsimp only
          rw [map_one, wreathExtendChar_one_zmodTwo (G := G2 (n + 1)) 1 hα]; simp⟩
        rw [branchingCoeff_sylowTwoPow_hookPartition_linear (n + 2)
          (lt_of_lt_of_le one_lt_two (two_le_two_pow_of_pos (Nat.succ_pos (n + 1)))) hlin]
        by_cases h : χ = wreathLinearChar (n + 2) (hookLinearSeq (n + 2) 1)
        · rw [ite_eq_left h, ite_eq_left ⟨0, h⟩]
        · rw [ite_eq_right h, ite_eq_right fun ⟨k, hk⟩ ↦ by
            cases k using Fin.cases with
            | zero => exact h hk
            | succ j =>
              have h1 := congrFun hk 1
              rw [hlin.2, hookOneConstituent_apply_one, Fin.val_succ] at h1
              have : 1 = 2 ^ (j.1 + 1) := by exact_mod_cast h1
              have := two_le_two_pow_of_pos (Nat.succ_pos j.1); omega]
      · have hsum_ext := branchingCoeff_sylowTwoPow_wreathExtend_sum (n + 1) lam hφ
        rw [equivCast_hookPartition (two_pow_succ_eq_add (n + 1)), sum_lr_hookOne hm1,
          branchingCoeff_sylowTwoPow_hookZero (n + 1) hφ, ite_eq_right hφ1] at hsum_ext
        simp only [zero_mul, mul_zero, add_zero] at hsum_ext
        have hbc0 : bc χ = 0 := by
          dsimp only [bc]; rw [hχ_eq]
          change branchingCoeff (P2 (n + 2)) (spechtModuleℂ lam) (fun y ↦ wreathExtendChar
            (G := G2 (n + 1)) (X := ZMod 2) φ α ((e2 (n + 2)).symm y)) = 0
          rcases mem_irreducibleCharacters_zmodTwo_iff.mp hα with rfl | rfl
          · exact (Nat.add_eq_zero_iff.mp hsum_ext).1
          · exact (Nat.add_eq_zero_iff.mp hsum_ext).2
        have hnot : ¬ ∃ k : Fin (n + 2), χ = hookOneConstituent (n + 2) k := fun ⟨k, hk⟩ ↦ by
          cases k using Fin.cases with
          | zero =>
            rw [hk] at hbc0
            have h1 : bc (hookOneConstituent (n + 2) 0) = 1 := by
              change branchingCoeff (P2 (n + 2)) (spechtModuleℂ lam)
                (wreathLinearChar (n + 2) (hookLinearSeq (n + 2) 1)) = 1
              rw [branchingCoeff_sylowTwoPow_hookPartition_wreathLinearChar (n + 2)
                (lt_of_lt_of_le one_lt_two (two_le_two_pow_of_pos (Nat.succ_pos (n + 1)))),
                ite_eq_left rfl]
            omega
          | succ j =>
            exact wreathExtendChar_ne_wreathIndChar hφ hα (one_mem_linearCharacters _).1
              (hookOneConstituentGroup_mem_irreducibleCharacters (n + 1) j)
              (hookOneConstituentGroup_ne_one (n + 1) j).symm (funext fun w ↦ by
                have hw := congrFun (hχ_eq.symm.trans hk) (w2ToSubgroup (n + 1) w)
                simp only [hookOneConstituent, hookOneConstituentGroup_succ,
                  e2_symm_w2ToSubgroup, MulEquiv.symm_apply_apply] at hw; exact hw)
        change bc χ = _; rw [hbc0, ite_eq_right hnot]
    · have hχ_eq : χ = fun y ↦ wreathIndChar (G := G2 (n + 1)) φ₁ φ₂ ((e2 (n + 2)).symm y) := by
        rw [hχ_rec, heq]; rfl
      have hbc_ind : bc χ = (if φ₁ = 1 then 1 else 0) * (if φ₂ = 1 then 1 else 0) +
          (if φ₁ = 1 then 1 else 0) * (if ∃ j : Fin (n + 1),
            φ₂ = hookOneConstituentGroup (n + 1) j then 1 else 0) +
          (if ∃ j : Fin (n + 1), φ₁ = hookOneConstituentGroup (n + 1) j then 1 else 0) *
            (if φ₂ = 1 then 1 else 0) := by
        dsimp only [bc]
        rw [hχ_eq, branchingCoeff_sylowTwoPow_wreathInd (n + 1) lam hφ₁ hφ₂ hne,
          equivCast_hookPartition (two_pow_succ_eq_add (n + 1)), sum_lr_hookOne hm1,
          branchingCoeff_sylowTwoPow_hookZero (n + 1) hφ₁,
          branchingCoeff_sylowTwoPow_hookZero (n + 1) hφ₂,
          branchingCoeff_sylowTwoPow_hookOne hm1 (fun_comp_mem_irr (e2 (n + 1)).symm hφ₁),
          branchingCoeff_sylowTwoPow_hookOne hm1 (fun_comp_mem_irr (e2 (n + 1)).symm hφ₂)]
        simp_rw [fun ψ : G2 (n + 1) → ℂ ↦ show
            (∃ j : Fin (n + 1), (fun y ↦ ψ ((e2 (n + 1)).symm y)) = hookOneConstituent (n + 1) j) ↔
              ∃ j : Fin (n + 1), ψ = hookOneConstituentGroup (n + 1) j from
          ⟨fun ⟨j, hj⟩ ↦ ⟨j, funext fun w ↦ by
            simpa [hookOneConstituent] using congrFun hj (e2 (n + 1) w)⟩,
           fun ⟨j, hj⟩ ↦ ⟨j, funext fun y ↦ by simp [hookOneConstituent, hj]⟩⟩]
      have htarget_iff : (∃ k : Fin (n + 2), χ = hookOneConstituent (n + 2) k) ↔
          (φ₁ = 1 ∧ ∃ j : Fin (n + 1), φ₂ = hookOneConstituentGroup (n + 1) j) ∨
          (φ₂ = 1 ∧ ∃ j : Fin (n + 1), φ₁ = hookOneConstituentGroup (n + 1) j) := by
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
        · cases k using Fin.cases with
          | zero =>
            exact absurd (funext fun w ↦ by
              have hw := congrFun (hk.symm.trans hχ_eq) (w2ToSubgroup (n + 1) w)
              simp only [hookOneConstituent, hookOneConstituentGroup_zero, e2_symm_w2ToSubgroup,
                wreathLinearCharGroup_succ] at hw; exact hw)
              (wreathExtendChar_ne_wreathIndChar
                (wreathLinearCharGroup_mem_irreducibleCharacters _ _)
                (phiTwo_mem_irreducibleCharacters _) hφ₁ hφ₂ hne)
          | succ j =>
            rcases (wreathIndChar_eq_iff hφ₁ hφ₂ (one_mem_linearCharacters _).1
              (hookOneConstituentGroup_mem_irreducibleCharacters (n + 1) j)).mp (funext fun w ↦ by
                have hw := congrFun (hχ_eq.symm.trans hk) (w2ToSubgroup (n + 1) w)
                simp only [hookOneConstituent, hookOneConstituentGroup_succ,
                  e2_symm_w2ToSubgroup] at hw; exact hw) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, j, h2⟩
            · exact Or.inr ⟨h2, j, h1⟩
        · rcases h with ⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩
          · exact ⟨j.succ, hχ_eq⟩
          · exact ⟨j.succ, by rw [hχ_eq]; funext y; simp [hookOneConstituent,
              wreathIndChar_symm hφ₁ (one_mem_linearCharacters _).1]⟩
      change bc χ = _; rw [hbc_ind, if_congr htarget_iff rfl rfl]
      by_cases h1 : φ₁ = 1 <;> by_cases h2 : φ₂ = 1 <;>
        first | exact absurd (h1.trans h2.symm) hne | simp [h1, h2]

/-- **Explicit character decomposition for Lemma 4.4 (`lem: hook-1`) on `sylowTwoPowSubgroup n`**:
$\chi^{(2^n - 1, 1)}\downarrow_{P_{2^n}} = \sum_{k = 0}^{n - 1} \theta_k$. -/
theorem character_res_sylowTwoPow_hookOne {n : ℕ} (hn : 1 ≤ n) :
    ((sylowTwoPowSubgroup n).resFDRep (spechtModuleℂ (hookPartition (2 ^ n) 1))).character =
      ∑ k : Fin n, hookOneConstituent n k := by
  classical
  let _ : Fintype (irreducibleCharacters ℂ (P2 n)) := Fintype.ofFinite _
  funext x; rw [Finset.sum_apply]
  change (spechtModuleℂ (hookPartition (2 ^ n) 1)).character (x : Equiv.Perm (Fin (2 ^ n))) = _
  rw [character_res_eq_sum_branchingCoeff (P2 n) _ x]
  simp_rw [fun χ : irreducibleCharacters ℂ (P2 n) ↦
    show (branchingCoeff (P2 n) (spechtModuleℂ (hookPartition (2 ^ n) 1)) χ.1 : ℂ) * χ.1 x =
        if ∃ k : Fin n, χ.1 = hookOneConstituent n k then χ.1 x else 0 by
      rw [branchingCoeff_sylowTwoPow_hookOne hn χ.2]; split_ifs <;> simp]
  rw [← Finset.sum_filter]
  exact (Finset.sum_nbij (fun k : Fin n ↦
      (⟨hookOneConstituent n k, hookOneConstituent_mem_irreducibleCharacters n k⟩ :
        irreducibleCharacters ℂ (P2 n)))
    (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ hookOneConstituent_injective n (congrArg Subtype.val h))
    (fun χ hχ ↦ let ⟨k, hk⟩ := (Finset.mem_filter.mp hχ).2
      ⟨k, Finset.mem_univ k, Subtype.ext hk.symm⟩) (fun _ _ ↦ rfl)).symm

/-- Uniqueness of each degree-$2^k$ irreducible constituent of
$\chi^{(2^n - 1, 1)}\downarrow_{P_{2^n}}$: `hookOneConstituent n k` is the unique irreducible
constituent of degree $2^k$, and it appears with multiplicity $1$. -/
theorem existsUnique_constituent_degree_sylowTwoPow_hookOne {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    [Fintype (sylowTwoPowSubgroup n)] :
    (∀ χ ∈ irreducibleConstituents ℂ
      ((sylowTwoPowSubgroup n).resFDRep (spechtModuleℂ (hookPartition (2 ^ n) 1))).character,
      χ 1 = (2 ^ k.1 : ℂ) ↔ χ = hookOneConstituent n k) ∧
    branchingCoeff (sylowTwoPowSubgroup n) (spechtModuleℂ (hookPartition (2 ^ n) 1))
      (hookOneConstituent n k) = 1 := by
  classical
  refine ⟨fun χ hχ ↦ ?_, by
    rw [branchingCoeff_sylowTwoPow_hookOne hn (hookOneConstituent_mem_irreducibleCharacters n k),
      ite_eq_left ⟨k, rfl⟩]⟩
  have hpos := (branchingCoeff_pos_iff (P2 n) _ χ).mpr hχ
  rw [branchingCoeff_sylowTwoPow_hookOne hn
    (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hχ)] at hpos
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, χ = hookOneConstituent n j := by
    by_contra hnot; rw [ite_eq_right hnot] at hpos; exact Nat.lt_irrefl 0 hpos
  rw [hookOneConstituent_apply_one]
  exact ⟨fun hd ↦ congrArg (hookOneConstituent n)
    (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) (by exact_mod_cast hd))),
    fun heq ↦ by rw [hookOneConstituent_injective n heq]⟩

/-- **Lemma 4.4 (`lem: hook-1`, `main.tex:326–338`)**: for $n \ge 1$ and any Sylow $2$-subgroup
$P \in \mathrm{Syl}_2(\mathfrak{S}_{2^n})$, there exist pairwise distinct irreducible characters
$\theta_0, \dots, \theta_{n - 1} \in \mathrm{Irr}(P)$ with $\theta_k(1) = 2^k$, multiplicity $1$,
and $\chi^{(2^n - 1, 1)}\downarrow_P = \sum_{k = 0}^{n - 1} \theta_k$. -/
theorem exists_decomp_sylow_twoPow_hookOne {n : ℕ} (hn : 1 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) :
    ∃ θ : Fin n → (P → ℂ),
      (∀ k : Fin n, θ k ∈ irreducibleCharacters ℂ P) ∧ (∀ k : Fin n, θ k 1 = (2 ^ k.1 : ℂ)) ∧
      Function.Injective θ ∧
      (∀ k : Fin n, branchingCoeff P.toSubgroup (spechtModuleℂ (hookPartition (2 ^ n) 1)) (θ k) = 1)
      ∧ (P.toSubgroup.resFDRep (spechtModuleℂ (hookPartition (2 ^ n) 1))).character =
        ∑ k : Fin n, θ k := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, e0, hcoe, hres⟩ := exists_conj_mulEquiv_sylow P (sylowTwoPow n)
  let e : P.toSubgroup ≃* P2 n := e0.trans (MulEquiv.subgroupCongr (coe_sylowTwoPow n))
  refine ⟨fun k ↦ hookOneConstituent n k ∘ e,
    fun k ↦ (comp_mem_irreducibleCharacters_mulEquiv_iff e).mpr
      (hookOneConstituent_mem_irreducibleCharacters n k),
    fun k ↦ by change hookOneConstituent n k (e 1) = _; rw [map_one, hookOneConstituent_apply_one],
    fun i j hij ↦ hookOneConstituent_injective n (funext fun y ↦ by
      simpa using congrFun hij (e.symm y)),
    fun k ↦ by
      rw [branchingCoeff_conj_mulEquiv e g (fun y ↦ hcoe y),
        branchingCoeff_sylowTwoPow_hookOne hn (hookOneConstituent_mem_irreducibleCharacters n k),
        ite_eq_left ⟨k, rfl⟩],
    funext fun x ↦ by
      have hres' : (P.toSubgroup.resFDRep (spechtModuleℂ (hookPartition (2 ^ n) 1))).character x =
          ((P2 n).resFDRep (spechtModuleℂ (hookPartition (2 ^ n) 1))).character (e x) :=
        hres (spechtModuleℂ (hookPartition (2 ^ n) 1)) x
      rw [hres', character_res_sylowTwoPow_hookOne hn, Finset.sum_apply, Finset.sum_apply]; rfl⟩

end Papers.arxiv_2301_07580
