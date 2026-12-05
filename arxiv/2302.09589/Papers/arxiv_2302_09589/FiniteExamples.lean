module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raimundo Bastos, Csaba Schneider, Danilo
   Silveira, "Generalized torsion elements in groups", arXiv:2302.09589 (v1),
   https://arxiv.org/abs/2302.09589v1, DOI: https://doi.org/10.1007/s00013-023-01931-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09589.Basic
public import Papers.arxiv_2302_09589.CharacterBounds

/-!
# Finite Group Examples, Alternating Group $A_5$, and the Order-$18$ Calculation

This module formalizes the finite-group verifications and conjugacy-class product-one tuple
calculations from Section 3 of Raimundo Bastos, Csaba Schneider, and Danilo
Silveira, *"Generalized torsion elements in groups"* (`arXiv:2302.09589v1`), built on the canonical
generalized exponent API in `PaperLib.GroupTheory.GeneralizedTorsion.Exponent` under standard
Lean axioms.

## Main declarations

* `isRealElem_alternating_fin_five`, `hasGenExponent_alternating_fin_five`,
  `genExponent_alternating_fin_five`, `simpleGroupGenExponentConjectureFor_alternating_fin_five`:
  verification that every element of $A_5$ is real, $\exp_{\bullet}(A_5) = 2$, and $A_5$
  satisfies `Group.SimpleGroupGenExponentConjectureFor` (Conjecture 3.6).
* `prodOneTupleCount_succ_le_pow`, `prodOneTupleCount_three_le_of_natCard_eq_eighteen`,
  `prodOneTupleCount_three_ne_243_of_natCard_eq_eighteen`,
  `not_exists_natCard_eq_eighteen_prodOneTupleCount_three_eq_243`: universal bound
  $\alpha_{C, 3} \le 81 < 243$ for every conjugacy class $C$ of any group $G$ of order $18$.
* `natCard_multiplicative_zmod_three_prod_perm_fin_three`,
  `natCard_conjClasses_multiplicative_zmod_three_prod_perm_fin_three`,
  `prodOneTupleCount_eq_zero_of_lt_six_zmod_three_prod_perm_fin_three`,
  `prodOneTupleCount_six_zmod_three_prod_perm_fin_three`,
  `generalizedOrder_mem_carrier_zmod_three_prod_perm_fin_three`: exact evaluation on
  $\mathrm{SmallGroup}(18, 3) \cong C_3 \times S_3$ showing $\alpha_{C, k} = 0$ for
  $1 \le k \le 5$, $\alpha_{C, 6} = 243$, and $o_{\bullet}(g) = 6$.

## Source correspondence and formalization notes

Citing `main.tex` (`arXiv:2302.09589v1`), Section 3: in `SmallGroup(18, 3)`, the paper states
$\alpha_{C, 3} = 243$ and $o_{\bullet}(g) = 3$, whereas every class $C$ in a group of order $18$ has
$|C| \le 9$ and hence $\alpha_{C, 3} \le 81 < 243$; in $C_3 \times S_3$, the class of $(1, (0\,1))$
has $\alpha_{C, k} = 0$ ($1 \le k \le 5$), $\alpha_{C, 6} = 243$, and $o_{\bullet}(g) = 6$.
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

section AlternatingGroupFive

private lemma two_mul_card_le_sum {L : Multiset ℕ} (hL : ∀ c ∈ L, 2 ≤ c) :
    2 * L.card ≤ L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    have ha := hL a (Multiset.mem_cons_self a L)
    have hih := ih fun c hc ↦ hL c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.card_cons, Multiset.sum_cons]; omega

private lemma swap_pair_zmod_five_apply {α : Type*} [DecidableEq α] (e : ZMod 5 ≃ α)
    (j : ZMod 5) :
    (Equiv.swap (e 1) (e 4) * Equiv.swap (e 2) (e 3)) (e j) = e (-j) := by
  have hne : ∀ {a b : ZMod 5}, a ≠ b → e a ≠ e b := fun h ↦ e.injective.ne h
  rcases (by revert j; decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
    rfl | rfl | rfl | rfl | rfl
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne (by decide)) (hne (by decide)),
      Equiv.swap_apply_of_ne_of_ne (hne (by decide)) (hne (by decide)), neg_zero]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne (by decide)) (hne (by decide)),
      Equiv.swap_apply_left, show (-1 : ZMod 5) = 4 by decide]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hne (by decide)) (hne (by decide)),
      show (-2 : ZMod 5) = 3 by decide]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (hne (by decide)) (hne (by decide)),
      show (-3 : ZMod 5) = 2 by decide]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne (by decide)) (hne (by decide)),
      Equiv.swap_apply_right, show (-4 : ZMod 5) = 1 by decide]

private lemma isRealElem_five_cycle_alternating (σ : Equiv.Perm (Fin 5))
    (hcyc : σ.IsCycle) (hord : orderOf σ = 5) (hsupp : σ.support.card = 5) :
    ∃ u ∈ alternatingGroup (Fin 5), u * σ * u⁻¹ = σ⁻¹ := by
  have : Fact (1 < 5) := ⟨by decide⟩
  have huniv : σ.support = Finset.univ := Finset.eq_univ_of_card σ.support hsupp
  have hmove : ∀ y : Fin 5, σ y ≠ y := fun y ↦ Equiv.Perm.mem_support.mp (huniv ▸ Finset.mem_univ y)
  let f : ZMod 5 → Fin 5 := fun i ↦ (σ ^ i.val) 0
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨k, hk, hky⟩ := (hcyc.sameCycle (hmove 0) (hmove y)).exists_pow_eq'
    rw [hord] at hk; refine ⟨(k : ZMod 5), ?_⟩
    dsimp only [f]; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  let e : ZMod 5 ≃ Fin 5 :=
    Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by decide⟩)
  have he_step : ∀ i : ZMod 5, σ (e i) = e (i + 1) := fun i ↦ by
    change σ ((σ ^ i.val) 0) = (σ ^ (i + 1).val) 0
    have hpow5 : σ ^ 5 = 1 := (congrArg (HPow.hPow σ) hord.symm).trans (pow_orderOf_eq_one σ)
    have hi : i.val < 5 := i.val_lt
    by_cases hi4 : i.val = 4
    · have hi_eq : i = 4 := by rw [← ZMod.natCast_zmod_val i, hi4]; rfl
      rw [hi4, hi_eq, show (4 + 1 : ZMod 5) = 0 by decide, ZMod.val_zero, pow_zero,
        ← Equiv.Perm.mul_apply, ← pow_succ', hpow5]
    · have hval : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
      rw [hval, pow_succ', Equiv.Perm.mul_apply]
  let u : Equiv.Perm (Fin 5) := Equiv.swap (e 1) (e 4) * Equiv.swap (e 2) (e 3)
  have hu_alt : u ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (e.injective.ne (by decide)),
      Equiv.Perm.sign_swap (e.injective.ne (by decide))]
    decide
  have hu_sq : u * u = 1 := by
    ext x; obtain ⟨j, rfl⟩ := e.surjective x; rw [Equiv.Perm.mul_apply]; dsimp only [u]
    rw [swap_pair_zmod_five_apply, swap_pair_zmod_five_apply, neg_neg]; rfl
  have hσ_inv : ∀ j : ZMod 5, σ⁻¹ (e j) = e (j - 1) := fun j ↦ by
    apply σ.injective; change (σ * σ⁻¹) (e j) = σ (e (j - 1))
    rw [mul_inv_cancel, Equiv.Perm.one_apply, he_step, sub_add_cancel]
  refine ⟨u, hu_alt, ?_⟩
  ext x; obtain ⟨i, rfl⟩ := e.surjective x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inv_eq_of_mul_eq_one_right hu_sq]
  dsimp only [u]; rw [swap_pair_zmod_five_apply, he_step, swap_pair_zmod_five_apply, hσ_inv]
  congr 2; ring

/-- Every element of the alternating group $A_5$ is a real element of $A_5$. -/
theorem isRealElem_alternating_fin_five (x : alternatingGroup (Fin 5)) :
    Group.IsRealElem x := by
  let σ : Equiv.Perm (Fin 5) := x.1
  have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
  have hcard_le : σ.support.card ≤ 5 := (Finset.card_le_univ σ.support).trans (by simp)
  rcases (by omega : σ.support.card = 0 ∨ σ.support.card = 1 ∨ σ.support.card = 2 ∨
      σ.support.card = 3 ∨ σ.support.card = 4 ∨ σ.support.card = 5) with
    h0 | h1 | h2 | h3 | h4 | h5
  · have hx1 : x = 1 := Subtype.ext (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h0))
    exact hx1 ▸ Group.isRealElem_one
  · exact absurd h1 (Equiv.Perm.card_support_ne_one σ)
  · obtain ⟨a, b, hab, hswap⟩ := Equiv.Perm.card_support_eq_two.mp h2
    rw [hswap, Equiv.Perm.sign_swap hab] at hsign; exact absurd hsign (by decide)
  · have hsdiff : (Finset.univ \ σ.support).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), h3]; decide
    obtain ⟨d, e, hde, hpair⟩ := Finset.card_eq_two.mp hsdiff
    have hd : σ d = d :=
      Equiv.Perm.notMem_support.mp (Finset.mem_sdiff.mp (hpair ▸ Finset.mem_insert_self d {e})).2
    have he : σ e = e := Equiv.Perm.notMem_support.mp
      (Finset.mem_sdiff.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e))).2
    have hdisj : Equiv.Perm.Disjoint (Equiv.swap d e) σ := fun z ↦
      if hz : Equiv.swap d e z = z then Or.inl hz
      else Or.inr ((Equiv.swap_apply_ne_self_iff.mp hz).2.elim (· ▸ hd) (· ▸ he))
    obtain ⟨τ, hτ⟩ := Group.isRealElem_iff.mp (isRealElem_perm_of_finite σ)
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ1 | hτm1
    · exact Group.isRealElem_iff.mpr ⟨⟨τ, Equiv.Perm.mem_alternatingGroup.mpr hτ1⟩, Subtype.ext hτ⟩
    · refine Group.isRealElem_iff.mpr ⟨⟨τ * Equiv.swap d e, ?_⟩, Subtype.ext ?_⟩
      · rw [Equiv.Perm.mem_alternatingGroup, map_mul, hτm1, Equiv.Perm.sign_swap hde]; decide
      · change (τ * Equiv.swap d e) * σ * (τ * Equiv.swap d e)⁻¹ = σ⁻¹
        have hcomm : Equiv.swap d e * σ * (Equiv.swap d e)⁻¹ = σ := by
          rw [hdisj.commute.eq, mul_inv_cancel_right]
        calc (τ * Equiv.swap d e) * σ * (τ * Equiv.swap d e)⁻¹
            = τ * (Equiv.swap d e * σ * (Equiv.swap d e)⁻¹) * τ⁻¹ := by group
          _ = σ⁻¹ := by rw [hcomm, hτ]
  · have hsum : σ.cycleType.sum = 4 := by rw [Equiv.Perm.sum_cycleType, h4]
    have hsign_ct := Equiv.Perm.sign_of_cycleType σ; rw [hsign, hsum] at hsign_ct
    have hcard_le2 : 2 * σ.cycleType.card ≤ 4 :=
      (two_mul_card_le_sum fun _ hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc).trans hsum.le
    have hcard_pos : 1 ≤ σ.cycleType.card :=
      Multiset.card_pos.mpr fun h0 ↦ by rw [h0] at hsum; simp at hsum
    have hcard_eq2 : σ.cycleType.card = 2 :=
      (by omega : σ.cycleType.card = 1 ∨ σ.cycleType.card = 2).resolve_left fun hc1 ↦ by
        rw [hc1] at hsign_ct; exact absurd hsign_ct (by decide)
    obtain ⟨c₁, hs₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < σ.cycleType.card)
    obtain ⟨a, t, ht⟩ : ∃ a t, σ.cycleType = a ::ₘ t := ⟨c₁, _, (Multiset.cons_erase hs₁).symm⟩
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp
      (by rw [ht, Multiset.card_cons] at hcard_eq2; omega : t.card = 1)
    rw [ht, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    have ha2 : 2 ≤ a := Equiv.Perm.two_le_of_mem_cycleType (ht ▸ Multiset.mem_cons_self a {b})
    have hb2 : 2 ≤ b := Equiv.Perm.two_le_of_mem_cycleType
      (ht ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))
    have hσ2 : σ ^ 2 = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, Multiset.lcm_dvd]
      intro c hc; rw [ht, Multiset.mem_cons, Multiset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> exact (show c = 2 by omega) ▸ dvd_rfl
    exact Group.isRealElem_of_sq_eq_one (Subtype.ext hσ2)
  · have hsum : σ.cycleType.sum = 5 := by rw [Equiv.Perm.sum_cycleType, h5]
    have hsign_ct := Equiv.Perm.sign_of_cycleType σ; rw [hsign, hsum] at hsign_ct
    have hcard_le2 : 2 * σ.cycleType.card ≤ 5 :=
      (two_mul_card_le_sum fun _ hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc).trans hsum.le
    have hcard_pos : 1 ≤ σ.cycleType.card :=
      Multiset.card_pos.mpr fun h0 ↦ by rw [h0] at hsum; simp at hsum
    have hcard_eq1 : σ.cycleType.card = 1 :=
      (by omega : σ.cycleType.card = 1 ∨ σ.cycleType.card = 2).resolve_right fun hc2 ↦ by
        rw [hc2] at hsign_ct; exact absurd hsign_ct (by decide)
    obtain ⟨c, hc⟩ := Multiset.card_eq_one.mp hcard_eq1
    rw [hc, Multiset.sum_singleton] at hsum
    have hord : orderOf σ = 5 := by
      rw [← Equiv.Perm.lcm_cycleType, hc, hsum, Multiset.lcm_singleton, normalize_eq]
    obtain ⟨u, huA, hu⟩ :=
      isRealElem_five_cycle_alternating σ (Equiv.Perm.card_cycleType_eq_one.mp hcard_eq1) hord h5
    exact Group.isRealElem_iff.mpr ⟨⟨u, huA⟩, Subtype.ext hu⟩

/-- The alternating group $A_5$ has generalized exponent $2$. -/
theorem hasGenExponent_alternating_fin_five :
    Group.HasGenExponent (alternatingGroup (Fin 5)) 2 := by
  have hall : ∀ x : alternatingGroup (Fin 5),
      Group.IsGeneralizedTorsion x ∧ Group.generalizedOrder x ≤ 2 := fun x ↦
    isRealElem_iff_isGeneralizedTorsion_and_generalizedOrder_le_two.mp
      (isRealElem_alternating_fin_five x)
  refine ⟨Set.eq_univ_of_forall fun x ↦ Group.mem_generalizedTorsion_iff.mpr (hall x).1,
    ⟨Nat.zero_lt_two, fun x ↦ (hall x).2⟩, fun m hm ↦ ?_⟩
  by_contra! hm2
  have hm1 : m = 1 := by have := hm.1; omega
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (alternatingGroup (Fin 5))
  have hnot_ne : ∀ z : alternatingGroup (Fin 5), z ≠ 1 → False := fun z hne ↦ by
    have hle := hm1 ▸ hm.2 z; have hpos := Group.generalizedOrder_pos_iff.mpr (hall z).1
    exact hne (Group.generalizedOrder_eq_one_iff.mp (by omega))
  by_cases hx : x = 1
  · exact hnot_ne y (hx ▸ hxy.symm)
  · exact hnot_ne x hx

/-- The generalized exponent of the alternating group $A_5$ equals $2$. -/
theorem genExponent_alternating_fin_five :
    Group.genExponent (alternatingGroup (Fin 5)) = 2 :=
  hasGenExponent_alternating_fin_five.genExponent_eq

/-- Unconditional verification of `Group.SimpleGroupGenExponentConjectureFor` on the alternating
group $A_5$ ($\exp_{\bullet}(A_5) = 2 \le 3$). -/
theorem simpleGroupGenExponentConjectureFor_alternating_fin_five :
    Group.SimpleGroupGenExponentConjectureFor (alternatingGroup (Fin 5)) := by
  rw [Group.simpleGroupGenExponentConjectureFor_iff, genExponent_alternating_fin_five]
  intro _ _; omega

end AlternatingGroupFive

section OrderEighteenAnalysis

/-- In any finite group $G$, the number $\alpha_{C, k + 1}$ of $(k + 1)$-tuples in $C^{k + 1}$
with product $1$ is at most $|C|^k$, since the first $k$ coordinates uniquely determine the
last coordinate. -/
theorem prodOneTupleCount_succ_le_pow {G : Type*} [Group G] [Finite G] (C : ConjClasses G)
    (k : ℕ) : prodOneTupleCount C (k + 1) ≤ Nat.card C.carrier ^ k := by
  let proj : {t : Fin (k + 1) → G // (∀ i, t i ∈ C.carrier) ∧ (List.ofFn t).prod = 1} →
      (Fin k → C.carrier) := fun t j ↦ ⟨t.1 j.castSucc, t.2.1 j.castSucc⟩
  have hinj : Function.Injective proj := by
    rintro ⟨t₁, _, hp₁⟩ ⟨t₂, _, hp₂⟩ h
    have hinit : Fin.init t₁ = Fin.init t₂ := funext fun j ↦
      congrArg Subtype.val (congrFun h j)
    rw [List.ofFn_succ', List.prod_concat] at hp₁ hp₂
    have hlast : t₁ (Fin.last k) = t₂ (Fin.last k) := by
      calc t₁ (Fin.last k) = (List.ofFn (Fin.init t₁)).prod⁻¹ := eq_inv_of_mul_eq_one_right hp₁
        _ = (List.ofFn (Fin.init t₂)).prod⁻¹ := by rw [hinit]
        _ = t₂ (Fin.last k) := (eq_inv_of_mul_eq_one_right hp₂).symm
    exact Subtype.ext (funext fun i ↦
      Fin.lastCases (motive := fun i ↦ t₁ i = t₂ i) hlast (fun j ↦ congrFun hinit j) i)
  rw [prodOneTupleCount_def]
  exact (Nat.card_le_card_of_injective proj hinj).trans_eq (by simp [Nat.card_fun])

/-- For every group $G$ of order $18$ and every conjugacy class $C$ of $G$,
$\alpha_{C, 3} \le 81$. -/
theorem prodOneTupleCount_three_le_of_natCard_eq_eighteen {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 18) (C : ConjClasses G) : prodOneTupleCount C 3 ≤ 81 := by
  have hdvd : Nat.card C.carrier ∣ 18 := hG ▸ C.card_carrier_dvd_card
  have hne18 : Nat.card C.carrier ≠ 18 := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    intro h18
    by_cases hg1 : g = 1
    · subst hg1; rw [ConjClasses.card_carrier_mk_one] at h18; omega
    · have hsub : (ConjClasses.mk g).carrier ⊆ {x : G | x ≠ 1} := by
        rintro x hx rfl
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx
        obtain ⟨c, hc⟩ := isConj_iff.mp hx
        simp only [mul_one, mul_inv_cancel] at hc; exact hg1 hc.symm
      have htot := Set.ncard_add_ncard_compl ({x : G | x ≠ 1} : Set G)
      rw [show ({x : G | x ≠ 1} : Set G)ᶜ = {(1 : G)} by ext x; simp,
        Set.ncard_singleton, hG] at htot
      have hle17 : Nat.card (ConjClasses.mk g).carrier ≤ {x : G | x ≠ 1}.ncard := by
        rw [Nat.card_coe_set_eq]; exact Set.ncard_le_ncard hsub
      omega
  have hle9 : Nat.card C.carrier ≤ 9 := by
    rcases hdvd with ⟨q, hq⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at hq
    · rcases eq_or_ne q 1 with rfl | hq1
      · rw [mul_one] at hq; exact absurd hq.symm hne18
      · have := Nat.mul_le_mul_left (Nat.card C.carrier) (show 2 ≤ q by omega); omega
  exact (prodOneTupleCount_succ_le_pow C 2).trans
    ((Nat.pow_le_pow_left hle9 2).trans_eq (by norm_num))

/-- No conjugacy class $C$ of any group $G$ of order $18$ satisfies $\alpha_{C, 3} = 243$. -/
theorem prodOneTupleCount_three_ne_243_of_natCard_eq_eighteen {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 18) (C : ConjClasses G) : prodOneTupleCount C 3 ≠ 243 := by
  have hle := prodOneTupleCount_three_le_of_natCard_eq_eighteen hG C; omega

/-- No finite group $G$ of order $18$ possesses a conjugacy class $C$ with $\alpha_{C, 3} = 243$. -/
theorem not_exists_natCard_eq_eighteen_prodOneTupleCount_three_eq_243 :
    ¬ ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nat.card G = 18 ∧ ∃ C : ConjClasses G, prodOneTupleCount C 3 = 243 := by
  rintro ⟨G, _, _, hG, C, hC⟩
  exact prodOneTupleCount_three_ne_243_of_natCard_eq_eighteen hG C hC

/-- The group $C_3 \times S_3$, modeled as `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)`,
has cardinality $18$. -/
theorem natCard_multiplicative_zmod_three_prod_perm_fin_three :
    Nat.card (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)) = 18 := by
  rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_perm,
    Nat.card_fin]
  norm_num

private def prodConjClassesEquiv (G H : Type*) [Group G] [Group H] :
    ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H where
  toFun := Quotient.lift (fun p ↦ (ConjClasses.mk p.1, ConjClasses.mk p.2)) fun p q hpq ↦ by
    obtain ⟨⟨u, v⟩, huv⟩ := isConj_iff.mp hpq
    exact Prod.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, congrArg Prod.fst huv⟩))
      (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨v, congrArg Prod.snd huv⟩))
  invFun := fun pq ↦
    Quotient.liftOn₂ pq.1 pq.2 (fun a b ↦ ConjClasses.mk (a, b)) fun a₁ b₁ a₂ b₂ ha hb ↦ by
      obtain ⟨u, hu⟩ := isConj_iff.mp ha; obtain ⟨v, hv⟩ := isConj_iff.mp hb
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(u, v), Prod.ext hu hv⟩)
  left_inv C := by obtain ⟨⟨a, b⟩, rfl⟩ := ConjClasses.exists_rep C; rfl
  right_inv := fun ⟨C₁, C₂⟩ ↦ by
    obtain ⟨a, rfl⟩ := ConjClasses.exists_rep C₁
    obtain ⟨b, rfl⟩ := ConjClasses.exists_rep C₂; rfl

/-- The group `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)` has $9$ conjugacy classes. -/
theorem natCard_conjClasses_multiplicative_zmod_three_prod_perm_fin_three :
    Nat.card (ConjClasses (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3))) = 9 := by
  rw [Nat.card_congr (prodConjClassesEquiv _ _), Nat.card_prod]
  have hc1 : Nat.card (ConjClasses (Multiplicative (ZMod 3))) = 3 := by
    have hbij : Function.Bijective (ConjClasses.mk : Multiplicative (ZMod 3) → _) :=
      ⟨fun a b h ↦ by
        obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
        simpa [mul_comm, mul_assoc] using hc, ConjClasses.exists_rep⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hc2 : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
    let f : ConjClasses (Equiv.Perm (Fin 3)) → Fin 3 :=
      Quotient.lift (fun σ ↦ if σ = 1 then 0 else if Equiv.Perm.sign σ = -1 then 1 else 2)
        (fun σ τ hστ ↦ by
          obtain ⟨c, rfl⟩ := isConj_iff.mp hστ
          have hs : Equiv.Perm.sign (c * σ * c⁻¹) = Equiv.Perm.sign σ := by
            rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
          have h1 : (c * σ * c⁻¹ = 1) ↔ σ = 1 :=
            ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun z ↦ c⁻¹ * z * c) h,
              fun h ↦ by simp [h]⟩
          simp only [h1, hs])
    have hbij : Function.Bijective f := by
      refine ⟨fun C₁ C₂ h ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C₁; obtain ⟨τ, rfl⟩ := ConjClasses.exists_rep C₂
        change (if σ = 1 then (0 : Fin 3) else if Equiv.Perm.sign σ = -1 then 1 else 2) =
          (if τ = 1 then 0 else if Equiv.Perm.sign τ = -1 then 1 else 2) at h
        rw [ConjClasses.mk_eq_mk_iff_isConj]; revert σ τ h; decide
      · fin_cases i
        · exact ⟨ConjClasses.mk 1, by simp [f]; rfl⟩
        · exact ⟨ConjClasses.mk (Equiv.swap 0 1), by
            change (if Equiv.swap (0 : Fin 3) 1 = 1 then (0 : Fin 3)
              else if Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 then 1 else 2) = 1; decide⟩
        · exact ⟨ConjClasses.mk (Equiv.swap 0 1 * Equiv.swap 1 2), by
            change (if Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = 1 then (0 : Fin 3)
              else if Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = -1
                then 1 else 2) = 2; decide⟩
    rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
  rw [hc1, hc2]

private lemma mem_carrier_zmod_three_prod_swap_iff
    {p : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)} :
    p ∈ (ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3), Equiv.swap (0 : Fin 3) 1)).carrier ↔
      p.1 = Multiplicative.ofAdd (1 : ZMod 3) ∧ Equiv.Perm.sign p.2 = -1 := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · intro h; obtain ⟨⟨u, v⟩, huv⟩ := isConj_iff.mp h
    refine ⟨by simpa [mul_comm, mul_assoc] using congrArg Prod.fst huv, ?_⟩
    have hs := congrArg Equiv.Perm.sign (congrArg Prod.snd huv)
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, map_mul, map_mul, map_inv, mul_right_comm,
      mul_inv_cancel, one_mul] at hs
    exact hs.trans (by decide : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1)
  · rintro ⟨hp1, hp2⟩
    obtain ⟨v, hv⟩ := isConj_iff.mp ((by decide : ∀ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ = -1 → IsConj σ (Equiv.swap 0 1)) p.2 hp2)
    exact isConj_iff.mpr ⟨(1, v), Prod.ext (by simp [hp1]) hv⟩

/-- In `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)`, the conjugacy class $C$ of
`(Multiplicative.ofAdd 1, Equiv.swap 0 1)` satisfies $\alpha_{C, k} = 0$ for every
$k \in \{1, 2, 3, 4, 5\}$. -/
theorem prodOneTupleCount_eq_zero_of_lt_six_zmod_three_prod_perm_fin_three
    {k : ℕ} (hk : k ∈ ({1, 2, 3, 4, 5} : Set ℕ)) :
    prodOneTupleCount (ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3),
      Equiv.swap (0 : Fin 3) 1)) k = 0 := by
  by_contra hne
  obtain ⟨t, ht, hprod⟩ := prodOneTupleCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
  let π₁ := MonoidHom.fst (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))
  let π₂ := MonoidHom.snd (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3))
  have hfst : ((List.ofFn t).map π₁).prod = 1 := by rw [← map_list_prod π₁, hprod, map_one]
  have hsnd : ((List.ofFn t).map (Equiv.Perm.sign.comp π₂)).prod = 1 := by
    rw [← map_list_prod (Equiv.Perm.sign.comp π₂), hprod, map_one]
  have hfst_val : ((List.ofFn t).map π₁).prod = Multiplicative.ofAdd (k : ZMod 3) := by
    rw [List.map_ofFn, show π₁ ∘ t = fun _ : Fin k ↦ Multiplicative.ofAdd (1 : ZMod 3) from
      funext fun i ↦ (mem_carrier_zmod_three_prod_swap_iff.mp (ht i)).1,
      List.ofFn_const, List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hsnd_val : ((List.ofFn t).map (Equiv.Perm.sign.comp π₂)).prod = (-1 : ℤˣ) ^ k := by
    rw [List.map_ofFn, show (Equiv.Perm.sign.comp π₂) ∘ t = fun _ : Fin k ↦ (-1 : ℤˣ) from
      funext fun i ↦ (mem_carrier_zmod_three_prod_swap_iff.mp (ht i)).2,
      List.ofFn_const, List.prod_replicate]
  rw [hfst_val] at hfst; rw [hsnd_val] at hsnd
  have hk_mod : (k : ZMod 3) = 0 := Multiplicative.ofAdd.injective hfst
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact absurd hk_mod (by decide)
  · exact absurd hk_mod (by decide)
  · exact absurd hsnd (by decide)
  · exact absurd hk_mod (by decide)
  · exact absurd hk_mod (by decide)

private lemma card_swap_pairs_mul_eq_of_sign_one (π : Equiv.Perm (Fin 3))
    (hπ : Equiv.Perm.sign π = 1) :
    Nat.card {p : {σ : Equiv.Perm (Fin 3) // Equiv.Perm.sign σ = -1} ×
        {σ : Equiv.Perm (Fin 3) // Equiv.Perm.sign σ = -1} // p.1.1 * p.2.1 = π} = 3 := by
  rw [Nat.card_eq_fintype_card]; revert π hπ; decide

private lemma list_ofFn_six_prod {M : Type*} [Monoid M] (f : Fin 6 → M) :
    (List.ofFn f).prod = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc]; rfl

/-- In `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)`, the conjugacy class $C$ of
`(Multiplicative.ofAdd 1, Equiv.swap 0 1)` satisfies $\alpha_{C, 6} = 243$. -/
theorem prodOneTupleCount_six_zmod_three_prod_perm_fin_three :
    prodOneTupleCount (ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3),
      Equiv.swap (0 : Fin 3) 1)) 6 = 243 := by
  let G := Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)
  let C : ConjClasses G :=
    ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3), Equiv.swap (0 : Fin 3) 1)
  let T := {σ : Equiv.Perm (Fin 3) // Equiv.Perm.sign σ = -1}
  have hT_card : Nat.card T = 3 := by rw [Nat.card_eq_fintype_card]; decide
  let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have ha6 : a * a * a * a * a * a = 1 := by decide
  let P : (Fin 4 → T) → Type := fun u ↦
    {p : T × T // p.1.1 * p.2.1 = ((u 0).1 * (u 1).1 * (u 2).1 * (u 3).1)⁻¹}
  let mkTuple : (Σ u : Fin 4 → T, P u) → (Fin 6 → G) := fun ⟨u, ⟨p1, p2⟩, _⟩ i ↦
    match i with
    | 0 => (a, (u 0).1) | 1 => (a, (u 1).1) | 2 => (a, (u 2).1)
    | 3 => (a, (u 3).1) | 4 => (a, p1.1) | 5 => (a, p2.1)
  let e : {t : Fin 6 → G // (∀ i, t i ∈ C.carrier) ∧ (List.ofFn t).prod = 1} ≃
      Σ u : Fin 4 → T, P u :=
    { toFun := fun ⟨t, htC, hprod⟩ ↦
        ⟨fun j ↦ ⟨(t (Fin.castAdd 2 j)).2,
            (mem_carrier_zmod_three_prod_swap_iff.mp (htC (Fin.castAdd 2 j))).2⟩,
          ⟨(⟨(t 4).2, (mem_carrier_zmod_three_prod_swap_iff.mp (htC 4)).2⟩,
            ⟨(t 5).2, (mem_carrier_zmod_three_prod_swap_iff.mp (htC 5)).2⟩), by
            have hp2 : ((List.ofFn t).prod).2 = 1 := congrArg Prod.snd hprod
            rw [list_ofFn_six_prod] at hp2
            change (t 0).2 * (t 1).2 * (t 2).2 * (t 3).2 * (t 4).2 * (t 5).2 = 1 at hp2
            exact eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hp2)⟩⟩
      invFun := fun s ↦ ⟨mkTuple s,
        ⟨fun i ↦ by
          rcases s with ⟨u, ⟨p1, p2⟩, _⟩; rw [mem_carrier_zmod_three_prod_swap_iff]
          fin_cases i <;> first | exact ⟨rfl, (u _).2⟩ | exact ⟨rfl, p1.2⟩ | exact ⟨rfl, p2.2⟩,
        by
          rcases s with ⟨u, ⟨p1, p2⟩, hp⟩; rw [list_ofFn_six_prod]; refine Prod.ext ha6 ?_
          change (u 0).1 * (u 1).1 * (u 2).1 * (u 3).1 * p1.1 * p2.1 = 1
          have hmul : (u 0).1 * (u 1).1 * (u 2).1 * (u 3).1 * (p1.1 * p2.1) = 1 := by
            rw [hp, mul_inv_cancel]
          simpa [mul_assoc] using hmul⟩⟩
      left_inv := fun ⟨t, htC, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        have ht1 := (mem_carrier_zmod_three_prod_swap_iff.mp (htC i)).1.symm
        fin_cases i <;> exact Prod.ext ht1 rfl)
      right_inv := fun ⟨u, ⟨p1, p2⟩, hp⟩ ↦ by
        refine Sigma.ext (funext fun j ↦ ?_) (heq_of_eq (Subtype.ext (Prod.ext rfl rfl)))
        fin_cases j <;> rfl }
  have hP_card : ∀ u : Fin 4 → T, Nat.card (P u) = 3 := fun u ↦
    card_swap_pairs_mul_eq_of_sign_one _ (by
      simp only [map_inv, map_mul, (u 0).2, (u 1).2, (u 2).2, (u 3).2]; decide)
  rw [prodOneTupleCount_def, Nat.card_congr e, Nat.card_sigma]; simp_rw [hP_card]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_fun,
    Nat.card_fin, hT_card]; norm_num

/-- In `Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)`, every element $g$ in the conjugacy class of
`(Multiplicative.ofAdd 1, Equiv.swap 0 1)` has generalized order $6$. -/
theorem generalizedOrder_mem_carrier_zmod_three_prod_perm_fin_three
    {g : Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)}
    (hg : g ∈ (ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3),
      Equiv.swap (0 : Fin 3) 1)).carrier) :
    Group.generalizedOrder g = 6 := by
  have hleast := isLeast_prodOneTupleCount_pos_generalizedOrder hg
  have hle6 : Group.generalizedOrder g ≤ 6 := hleast.2 ⟨by omega, by
    rw [prodOneTupleCount_six_zmod_three_prod_perm_fin_three]; omega⟩
  have hpos : 1 ≤ Group.generalizedOrder g := hleast.1.1
  have hcount_pos : 0 < prodOneTupleCount (ConjClasses.mk (Multiplicative.ofAdd (1 : ZMod 3),
      Equiv.swap (0 : Fin 3) 1)) (Group.generalizedOrder g) := hleast.1.2
  by_contra hne6
  have hmem : Group.generalizedOrder g ∈ ({1, 2, 3, 4, 5} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [prodOneTupleCount_eq_zero_of_lt_six_zmod_three_prod_perm_fin_three hmem] at hcount_pos
  omega

end OrderEighteenAnalysis

end Papers.arxiv_2302_09589
