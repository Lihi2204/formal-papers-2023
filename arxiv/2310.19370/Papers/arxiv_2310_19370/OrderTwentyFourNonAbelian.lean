module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.OrderTwentyFourSylowFour

/-!
# Twelve-Way Isomorphism Classification of Non-Abelian Groups of Order 24

Complete isomorphism classification of finite non-abelian groups of cardinality `24` into twelve
canonical representatives under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.19370».nonempty_mulEquiv_of_natCard_eq_twenty_four`: every finite non-abelian
  group of cardinality `24` is isomorphic to one of `DihedralGroup 6 × Multiplicative (ZMod 2)`,
  `QuaternionGroup 3 × Multiplicative (ZMod 2)`, `DihedralGroup 3 × Multiplicative (ZMod 4)`,
  `alternatingGroup (Fin 4) × Multiplicative (ZMod 2)`,
  `QuaternionGroup 2 × Multiplicative (ZMod 3)`, `DihedralGroup 12`, `QuaternionGroup 6`,
  `Equiv.Perm (Fin 4)`, `DihedralGroup 4 × Multiplicative (ZMod 3)`, `MetacyclicU24`,
  `SemidirectV24`, or `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v2`, Section 4, Case 6 (`|G| = 24`, lines 711–805).
-/

public section

namespace Papers.arxiv_2310_19370

/-! ### 1. Finite Group Identities and Auxiliary Product Isomorphisms -/

private theorem zmod3_units_cases : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide

private theorem zmod3_neg_one_pow_eight : (-1 : (ZMod 3)ˣ) ^ 8 = 1 := by decide

private theorem dihedral3_prod_zmod2_rels :
    let r₀ : DihedralGroup 3 × Multiplicative (ZMod 2) := (.r 1, Multiplicative.ofAdd 1)
    let s₀ : DihedralGroup 3 × Multiplicative (ZMod 2) := (.sr 0, 1)
    r₀ ^ 6 = 1 ∧ r₀ ≠ 1 ∧ r₀ ^ 2 ≠ 1 ∧ r₀ ^ 3 ≠ 1 ∧
      s₀ * s₀ = 1 ∧ s₀ ≠ 1 ∧ s₀ * r₀ * s₀⁻¹ = r₀⁻¹ := by decide

private noncomputable def dihedral3ProdZMod2Equiv :
    DihedralGroup 3 × Multiplicative (ZMod 2) ≃* DihedralGroup 6 := by
  let r₀ : DihedralGroup 3 × Multiplicative (ZMod 2) := (.r 1, Multiplicative.ofAdd 1)
  let s₀ : DihedralGroup 3 × Multiplicative (ZMod 2) := (.sr 0, 1)
  obtain ⟨hr6, hr1, hr2, hr3, hs_sq, hs1, hconj⟩ := dihedral3_prod_zmod2_rels
  have hr_ord : orderOf r₀ = 6 := by
    have hdvd : orderOf r₀ ∣ 6 := orderOf_dvd_of_pow_eq_one hr6
    have hpos : 0 < orderOf r₀ := orderOf_pos r₀
    have hle : orderOf r₀ ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf r₀ ≠ 1 := fun h ↦ hr1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf r₀ ≠ 2 := fun h ↦
      hr2 ((congrArg (r₀ ^ ·) h).symm.trans (pow_orderOf_eq_one r₀))
    have hne3 : orderOf r₀ ≠ 3 := fun h ↦
      hr3 ((congrArg (r₀ ^ ·) h).symm.trans (pow_orderOf_eq_one r₀))
    interval_cases orderOf r₀ <;> omega
  have hcard : Nat.card (DihedralGroup 3 × Multiplicative (ZMod 2)) = 2 * 6 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, DihedralGroup.card,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact dihedralMulEquivOfInvConj (by decide : 2 < 6) hr_ord hs_sq hs1 hconj hcard

private theorem kleinFourMulEquivProd {K : Type*} [Group K] [Finite K]
    (hcard : Nat.card K = 4) (hexp : ∀ x : K, x ^ 2 = 1) :
    Nonempty (K ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have : IsMulCommutative K := isMulCommutative_of_forall_sq_eq_one hexp
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu_ne1⟩ := exists_ne (1 : K)
  have hu_ord : orderOf u = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp u))).resolve_left
      fun h ↦ hu_ne1 (orderOf_eq_one_iff.mp h)
  let U := Subgroup.zpowers u
  have hU_card : Nat.card U = 2 := by rw [Nat.card_zpowers, hu_ord]
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
    have := hU_card; rw [htop, Subgroup.card_top, hcard] at this; omega
  obtain ⟨v, hv_notMem⟩ : ∃ v : K, v ∉ U := by
    by_contra hall; push Not at hall
    exact hU_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hv_ne1 : v ≠ 1 := fun h ↦ hv_notMem (h ▸ U.one_mem)
  have hv_ord : orderOf v = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp v))).resolve_left
      fun h ↦ hv_ne1 (orderOf_eq_one_iff.mp h)
  let V := Subgroup.zpowers v
  have hV_card : Nat.card V = 2 := by rw [Nat.card_zpowers, hv_ord]
  have hdisj : U ⊓ V = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x ⟨hxU, hxV⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxV
    have hk_mod : v ^ k = v ^ (k : ZMod 2).val := by
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hv_ord, ← ZMod.intCast_eq_intCast_iff]; simp
    rw [hk_mod] at hxU ⊢
    have hlt : (k : ZMod 2).val < 2 := ZMod.val_lt _
    interval_cases (k : ZMod 2).val
    · exact pow_zero v
    · rw [pow_one] at hxU; exact absurd hxU hv_notMem
  let eUV := mulEquivProdOfCentralizing U V (fun a _ d _ ↦ mul_comm' a d) hdisj
    (by rw [hU_card, hV_card, hcard])
  let u' : U := ⟨u, Subgroup.mem_zpowers u⟩
  have hu'_top : ∀ x : U, x ∈ Subgroup.zpowers u' := fun ⟨x, hx⟩ ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx; exact ⟨m, Subtype.ext rfl⟩
  let v' : V := ⟨v, Subgroup.mem_zpowers v⟩
  have hv'_top : ∀ x : V, x ∈ Subgroup.zpowers v' := fun ⟨x, hx⟩ ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx; exact ⟨m, Subtype.ext rfl⟩
  exact ⟨eUV.trans (MulEquiv.prodCongr
    (zmodMulEquivOfGenerator hu'_top hU_card).symm
    (zmodMulEquivOfGenerator hv'_top hV_card).symm)⟩

private theorem dihedral4_gen_rels :
    (.r 1 : DihedralGroup 4) ^ 4 = 1 ∧ (.r 1 : DihedralGroup 4) ≠ 1 ∧
      (.r 1 : DihedralGroup 4) ^ 2 ≠ 1 ∧
      (.sr 0 : DihedralGroup 4) * .sr 0 = 1 ∧ (.sr 0 : DihedralGroup 4) ≠ 1 ∧
      (.sr 0 : DihedralGroup 4) * .r 1 * (.sr 0)⁻¹ = (.r 1)⁻¹ ∧
      (.sr 1 : DihedralGroup 4) = .sr 0 * .r 1 ∧
      (.sr 1 : DihedralGroup 4) * .sr 1 = 1 ∧ (.sr 1 : DihedralGroup 4) ≠ 1 ∧
      (.sr 1 : DihedralGroup 4) * .r 1 * (.sr 1)⁻¹ = (.r 1)⁻¹ ∧
      (∀ d : DihedralGroup 4, ∃ i : Fin 4,
        d = (.r 1) ^ (i : ℕ) ∨ d = .sr 0 * (.r 1) ^ (i : ℕ)) := by decide

private theorem q8_gen_decomp :
    ∀ q : QuaternionGroup 2, ∃ i : Fin 4,
      q = (.a 1) ^ (i : ℕ) ∨ q = .xa 0 * (.a 1) ^ (i : ℕ) := by decide

private theorem q8_pair_rels :
    let checkPair (x₀ y₀ : QuaternionGroup 2) : Prop :=
      x₀ ^ 4 = 1 ∧ x₀ ≠ 1 ∧ x₀ ^ 2 ≠ 1 ∧ y₀ ^ 2 = x₀ ^ 2 ∧ y₀ * x₀ * y₀⁻¹ = x₀⁻¹
    (.xa 1 : QuaternionGroup 2) = .xa 0 * .a 1 ∧
      checkPair (.a 1) (.xa 0) ∧ checkPair (.xa 0) (.a 1) ∧ checkPair (.xa 1) (.a 1) := by decide

private theorem orderOf_eq_four_of_pow {M : Type*} [Group M] [Finite M] {x : M}
    (hx4 : x ^ 4 = 1) (hx1 : x ≠ 1) (hx2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
  have hpos : 0 < orderOf x := orderOf_pos x
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : orderOf x ≠ 1 := fun h ↦ hx1 (orderOf_eq_one_iff.mp h)
  have hne2 : orderOf x ≠ 2 := fun h ↦
    hx2 ((congrArg (x ^ ·) h).symm.trans (pow_orderOf_eq_one x))
  interval_cases orderOf x <;> omega

private theorem orderOf_coe_map_eq_four {A G : Type*} [Group A] [Finite A] [Group G]
    {P : Subgroup G} (e : A ≃* P) {a : A} (ha4 : a ^ 4 = 1) (ha1 : a ≠ 1) (ha2 : a ^ 2 ≠ 1) :
    orderOf (e a).1 = 4 :=
  (Subgroup.orderOf_coe (e a)).trans
    ((MulEquiv.orderOf_eq e a).trans (orderOf_eq_four_of_pow ha4 ha1 ha2))

/-! ### 2. Normal Sylow-3 Action by an Abelian Group of Order 8 -/

private theorem order_twenty_four_abelian_sylow_two {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 24) {b : G} (hb : orderOf b = 3)
    (hb_norm : (Subgroup.zpowers b).Normal) (P₂ : Subgroup G) (hP₂_card : Nat.card P₂ = 8)
    [IsMulCommutative P₂]
    (hex_neg : ∃ s₀ : P₂, conjZPowersHom (by decide : 1 < 3) hb hb_norm s₀.1 = -1) :
    Nonempty (G ≃* MetacyclicU24) ∨
      Nonempty (G ≃* DihedralGroup 3 × Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* DihedralGroup 6 × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* QuaternionGroup 3 × Multiplicative (ZMod 2)) := by
  let φ₀ := conjZPowersHom (by decide : 1 < 3) hb hb_norm
  let φ : P₂ →* (ZMod 3)ˣ := φ₀.comp P₂.subtype
  obtain ⟨s₀, hs₀_neg⟩ := hex_neg
  have hφ_s₀ : φ s₀ = -1 := hs₀_neg
  have hdisj_Pb : P₂ ⊓ Subgroup.zpowers b = ⊥ :=
    inf_eq_bot_of_coprime _ _ (by rw [hP₂_card, Nat.card_zpowers, hb]; decide)
  by_cases hex8 : ∃ a : P₂, orderOf a = 8
  · obtain ⟨a, ha_ord⟩ := hex8
    have ha_top : Subgroup.zpowers a = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ha_ord, hP₂_card])
    have hφa_ne1 : φ a ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha_top ▸ Subgroup.mem_top s₀)
      have : φ s₀ = 1 := by rw [← hk, map_zpow, h1, one_zpow]
      exact absurd (this.symm.trans hφ_s₀) (by decide)
    have hφa_neg : φ a = -1 := (zmod3_units_cases (φ a)).resolve_left hφa_ne1
    have ha1_ord : orderOf a.1 = 8 := (Subgroup.orderOf_coe a).trans ha_ord
    have ha8 : a.1 ^ 8 = 1 := ha1_ord ▸ pow_orderOf_eq_one a.1
    have hconj_a : a.1 * b * a.1⁻¹ = b ^ ((-1 : (ZMod 3)ˣ) : ZMod 3).val := by
      have hspec := conjZPowersHom_spec (by decide : 1 < 3) hb hb_norm a.1
      have heq : conjZPowersHom (by decide : 1 < 3) hb hb_norm a.1 = -1 := hφa_neg
      rwa [heq] at hspec
    have hdisj_a : ∀ j : Fin 8, a.1 ^ (j : ℕ) ∈ Subgroup.zpowers b → (j : ℕ) = 0 := fun j hj ↦ by
      have hmem : a.1 ^ (j : ℕ) ∈ P₂ ⊓ Subgroup.zpowers b := ⟨P₂.pow_mem a.2 _, hj⟩
      rw [hdisj_Pb, Subgroup.mem_bot] at hmem
      have hdvd : 8 ∣ (j : ℕ) := (dvd_of_eq ha1_ord.symm).trans (orderOf_dvd_of_pow_eq_one hmem)
      exact Nat.eq_zero_of_dvd_of_lt hdvd j.isLt
    exact Or.inl ⟨(splitMetacyclicMulEquiv 3 8 (-1) zmod3_neg_one_pow_eight hb ha8 hconj_a
      hdisj_a hcard).symm⟩
  · have hexp4 : ∀ x : P₂, x ^ 4 = 1 := fun x ↦ by
      push Not at hex8
      refine orderOf_dvd_iff_pow_eq_one.mp ?_
      have hdvd : orderOf x ∣ 8 := hP₂_card ▸ orderOf_dvd_natCard x
      have hpos : 0 < orderOf x := orderOf_pos x
      have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      have hne8 : orderOf x ≠ 8 := hex8 x
      interval_cases orderOf x <;> omega
    let K₀ : Subgroup P₂ := φ.ker
    have hrange_card : Nat.card φ.range = 2 := by
      have htop : φ.range = ⊤ := eq_top_iff.mpr fun u _ ↦ by
        rcases zmod3_units_cases u with rfl | rfl
        · exact φ.range.one_mem
        · exact ⟨s₀, hφ_s₀⟩
      rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card]; decide
    have hK₀_card : Nat.card K₀ = 4 := by
      have hmul := K₀.index_mul_card
      rw [Subgroup.index_ker, hrange_card, hP₂_card] at hmul; omega
    by_cases hex_inv : ∃ s : P₂, φ s = -1 ∧ orderOf s = 2
    · obtain ⟨s, hφs, hs_ord⟩ := hex_inv
      have hs1_ord : orderOf s.1 = 2 := (Subgroup.orderOf_coe s).trans hs_ord
      have hs_sq : s.1 * s.1 = 1 := by rw [← sq, ← hs1_ord, pow_orderOf_eq_one]
      have hs1_ne1 : s.1 ≠ 1 := fun h1 ↦ by
        rw [h1, orderOf_one] at hs1_ord; exact absurd hs1_ord (by decide)
      have hsb_inv : s.1 * b * s.1⁻¹ = b⁻¹ :=
        (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) hb hb_norm).mp hφs
      let H₁ : Subgroup G := Subgroup.zpowers b ⊔ Subgroup.zpowers s.1
      have hnorm_s : Subgroup.zpowers s.1 ≤ Subgroup.normalizer (Subgroup.zpowers b : Set G) := by
        rw [Subgroup.normalizer_eq_top_iff.mpr hb_norm]; exact le_top
      have hdisj_bs : Subgroup.zpowers b ⊓ Subgroup.zpowers s.1 = ⊥ :=
        inf_eq_bot_of_coprime _ _
          (by rw [Nat.card_zpowers, hb, Nat.card_zpowers, hs1_ord]; decide)
      obtain ⟨hH₁_mem, hH₁_card_fn⟩ := mem_sup_and_natCard_of_le_normalizer _ _ hnorm_s
      have hH₁_card : Nat.card H₁ = 6 := by
        rw [hH₁_card_fn hdisj_bs, Nat.card_zpowers, hb, Nat.card_zpowers, hs1_ord]
      let K₁ : Subgroup G := K₀.map P₂.subtype
      have hK₁_card : Nat.card K₁ = 4 :=
        (Subgroup.card_map_of_injective P₂.subtype_injective).trans hK₀_card
      have hH₁K₁_comm : ∀ h ∈ H₁, ∀ k ∈ K₁, h * k = k * h := by
        have hcomm_sub : H₁ ≤ Subgroup.centralizer (K₁ : Set G) := sup_le
          (Subgroup.zpowers_le.mpr fun k hk ↦ by
            rcases hk with ⟨x, hxK₀, rfl⟩
            have hxb : x.1 * b * x.1⁻¹ = b :=
              (conjZPowersHom_eq_one_iff (by decide : 1 < 3) hb hb_norm).mp
                (MonoidHom.mem_ker.mp hxK₀)
            calc x.1 * b = (x.1 * b * x.1⁻¹) * x.1 := by group
              _ = b * x.1 := by rw [hxb])
          (Subgroup.zpowers_le.mpr fun k hk ↦ by
            rcases hk with ⟨x, _, rfl⟩
            exact congrArg Subtype.val (mul_comm' x s))
        exact fun h hh k hk ↦ (hcomm_sub hh k hk).symm
      have hH₁K₁_disj : H₁ ⊓ K₁ = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro g ⟨hgH, hgK⟩
        rcases hgK with ⟨x, hxK₀, rfl⟩
        obtain ⟨n, hn_b, u, hu_s, hx_eq⟩ := hH₁_mem x.1 hgH
        have hu_P₂ : u ∈ P₂ := by
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu_s
          exact P₂.zpow_mem s.2 m
        have hn_eq : n = x.1 * u⁻¹ := eq_mul_inv_of_mul_eq hx_eq.symm
        have hn_mem : n ∈ P₂ ⊓ Subgroup.zpowers b :=
          ⟨hn_eq ▸ P₂.mul_mem x.2 (P₂.inv_mem hu_P₂), hn_b⟩
        rw [hdisj_Pb, Subgroup.mem_bot] at hn_mem
        rw [hn_mem, one_mul] at hx_eq
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu_s
        have hm_mod : s.1 ^ m = s.1 ^ (m : ZMod 2).val := by
          rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hs1_ord, ← ZMod.intCast_eq_intCast_iff]; simp
        rw [hm_mod] at hx_eq
        have hlt : (m : ZMod 2).val < 2 := ZMod.val_lt _
        interval_cases (m : ZMod 2).val
        · rw [pow_zero] at hx_eq; exact hx_eq
        · exfalso
          rw [pow_one] at hx_eq
          have hxs : x = s := Subtype.ext hx_eq
          have h1 : φ s = 1 := hxs ▸ MonoidHom.mem_ker.mp hxK₀
          exact absurd (h1.symm.trans hφs) (by decide)
      let eG := mulEquivProdOfCentralizing H₁ K₁ hH₁K₁_comm hH₁K₁_disj
        (by rw [hH₁_card, hK₁_card, hcard])
      let b' : H₁ := ⟨b, (le_sup_left : Subgroup.zpowers b ≤ H₁) (Subgroup.mem_zpowers b)⟩
      let s' : H₁ := ⟨s.1, (le_sup_right : Subgroup.zpowers s.1 ≤ H₁) (Subgroup.mem_zpowers s.1)⟩
      have hb'_ord : orderOf b' = 3 := (Subgroup.orderOf_coe b').symm.trans hb
      let eH₁ : H₁ ≃* DihedralGroup 3 :=
        dihedralMulEquivOfInvConj (r := b') (s := s') (by decide : 2 < 3) hb'_ord
          (Subtype.ext hs_sq) (fun h ↦ hs1_ne1 (congrArg Subtype.val h))
          (Subtype.ext hsb_inv) hH₁_card
      rcases order_four_dichotomy hK₁_card with ⟨w, _, hw_top⟩ | hK₁_exp
      · have hw_gen : ∀ x : K₁, x ∈ Subgroup.zpowers w := fun x ↦ hw_top ▸ Subgroup.mem_top x
        let eK₁ : K₁ ≃* Multiplicative (ZMod 4) :=
          (zmodMulEquivOfGenerator hw_gen hK₁_card).symm
        exact Or.inr (Or.inl ⟨eG.trans (MulEquiv.prodCongr eH₁ eK₁)⟩)
      · obtain ⟨eK₁⟩ := kleinFourMulEquivProd hK₁_card hK₁_exp
        let eTot := (eG.trans (MulEquiv.prodCongr eH₁ eK₁)).trans
          (MulEquiv.prodAssoc.symm.trans
            (MulEquiv.prodCongr dihedral3ProdZMod2Equiv (MulEquiv.refl _)))
        exact Or.inr (Or.inr (Or.inl ⟨eTot⟩))
    · push Not at hex_inv
      have hs₀_ne1 : s₀ ≠ 1 := fun h1 ↦ by
        rw [h1, map_one] at hφ_s₀; exact absurd hφ_s₀ (by decide)
      have hs₀_ord : orderOf s₀ = 4 :=
        orderOf_eq_four_of_pow (hexp4 s₀) hs₀_ne1 fun hs2 ↦
          hex_inv s₀ hφ_s₀
            ((Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hs2)).resolve_left
              fun h1 ↦ hs₀_ne1 (orderOf_eq_one_iff.mp h1))
      have hs₀1_ord : orderOf s₀.1 = 4 := (Subgroup.orderOf_coe s₀).trans hs₀_ord
      have hv2_mem_K₀ : s₀ ^ 2 ∈ K₀ := MonoidHom.mem_ker.mpr <| by
        rw [map_pow, hφ_s₀]; decide
      let z₂ : K₀ := ⟨s₀ ^ 2, hv2_mem_K₀⟩
      have hz₂_ord : orderOf z₂ = 2 := by
        have h1 : orderOf (s₀ ^ 2) = 2 := by
          rw [orderOf_pow' s₀ (by decide : 2 ≠ 0), hs₀_ord]; decide
        exact (Subgroup.orderOf_coe z₂).symm.trans h1
      have hK₀_exp : ∀ k : K₀, k ^ 2 = 1 := by
        rcases order_four_dichotomy hK₀_card with ⟨u, hu_ord, hu_top⟩ | hexp
        · exfalso
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hu_top ▸ Subgroup.mem_top z₂)
          have hm_mod : u ^ m = u ^ (m : ZMod 4).val := by
            rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hu_ord, ← ZMod.intCast_eq_intCast_iff]
            simp
          rw [hm_mod] at hm
          have hlt : (m : ZMod 4).val < 4 := ZMod.val_lt _
          have hu2_eq : z₂ = u ^ 2 := by
            interval_cases (m : ZMod 4).val
            · rw [pow_zero] at hm; rw [← hm, orderOf_one] at hz₂_ord
              exact absurd hz₂_ord (by decide)
            · rw [pow_one] at hm; rw [← hm, hu_ord] at hz₂_ord
              exact absurd hz₂_ord (by decide)
            · exact hm.symm
            · have hu3_ord : orderOf (u ^ 3) = 4 := by
                rw [orderOf_pow' u (by decide : 3 ≠ 0), hu_ord]; decide
              rw [← hm, hu3_ord] at hz₂_ord; exact absurd hz₂_ord (by decide)
          have hu2_P₂ : s₀ ^ 2 = u.1 ^ 2 := congrArg Subtype.val hu2_eq
          let w : P₂ := u.1 * s₀
          have hw_φ : φ w = -1 := by
            rw [map_mul, MonoidHom.mem_ker.mp u.2, hφ_s₀, one_mul]
          have hw_ne1 : w ≠ 1 := fun h1 ↦ by
            rw [h1, map_one] at hw_φ; exact absurd hw_φ (by decide)
          have hw_sq : w ^ 2 = 1 := by
            calc (u.1 * s₀) ^ 2 = u.1 * (s₀ * u.1) * s₀ := by simp only [sq]; group
              _ = u.1 ^ 2 * s₀ ^ 2 := by rw [mul_comm' s₀ u.1]; simp only [sq]; group
              _ = s₀ ^ 4 := by rw [← hu2_P₂]; group
              _ = 1 := hexp4 s₀
          have hw_ord : orderOf w = 2 :=
            (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hw_sq)).resolve_left
              fun h1 ↦ hw_ne1 (orderOf_eq_one_iff.mp h1)
          exact hex_inv w hw_φ hw_ord
        · exact hexp
      let Z₂ := Subgroup.zpowers z₂
      have hZ₂_card : Nat.card Z₂ = 2 := by rw [Nat.card_zpowers, hz₂_ord]
      obtain ⟨u, hu_notMem⟩ : ∃ u : K₀, u ∉ Z₂ := by
        by_contra hall; push Not at hall
        have htop : Z₂ = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
        rw [htop, Subgroup.card_top, hK₀_card] at hZ₂_card; omega
      have hu_ne1 : u ≠ 1 := fun h1 ↦ hu_notMem (h1 ▸ Z₂.one_mem)
      have hu_ord : orderOf u = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hK₀_exp u))).resolve_left
          fun h1 ↦ hu_ne1 (orderOf_eq_one_iff.mp h1)
      have hu1_ord : orderOf u.1.1 = 2 :=
        (Subgroup.orderOf_coe u.1).trans ((Subgroup.orderOf_coe u).trans hu_ord)
      let HQ : Subgroup G := Subgroup.zpowers b ⊔ Subgroup.zpowers s₀.1
      have hnorm_s₀ : Subgroup.zpowers s₀.1 ≤ Subgroup.normalizer (Subgroup.zpowers b : Set G) := by
        rw [Subgroup.normalizer_eq_top_iff.mpr hb_norm]; exact le_top
      have hdisj_bs₀ : Subgroup.zpowers b ⊓ Subgroup.zpowers s₀.1 = ⊥ :=
        inf_eq_bot_of_coprime _ _
          (by rw [Nat.card_zpowers, hb, Nat.card_zpowers, hs₀1_ord]; decide)
      obtain ⟨hHQ_mem, hHQ_card_fn⟩ := mem_sup_and_natCard_of_le_normalizer _ _ hnorm_s₀
      have hHQ_card : Nat.card HQ = 12 := by
        rw [hHQ_card_fn hdisj_bs₀, Nat.card_zpowers, hb, Nat.card_zpowers, hs₀1_ord]
      let U₁ : Subgroup G := Subgroup.zpowers u.1.1
      have hU₁_card : Nat.card U₁ = 2 := by rw [Nat.card_zpowers, hu1_ord]
      have hHQU₁_comm : ∀ h ∈ HQ, ∀ k ∈ U₁, h * k = k * h := by
        have hub : Commute b u.1.1 := by
          change b * u.1.1 = u.1.1 * b
          have h1 : u.1.1 * b * u.1.1⁻¹ = b :=
            (conjZPowersHom_eq_one_iff (by decide : 1 < 3) hb hb_norm).mp
              (MonoidHom.mem_ker.mp u.2)
          calc b * u.1.1 = (u.1.1 * b * u.1.1⁻¹) * u.1.1 := by rw [h1]
            _ = u.1.1 * b := by group
        have hus₀ : Commute s₀.1 u.1.1 := congrArg Subtype.val (mul_comm' s₀ u.1)
        have hsub : HQ ≤ Subgroup.centralizer (U₁ : Set G) := sup_le
          (Subgroup.zpowers_le.mpr fun k hk ↦ by
            obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk; exact (hub.symm.zpow_left m).eq)
          (Subgroup.zpowers_le.mpr fun k hk ↦ by
            obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk; exact (hus₀.symm.zpow_left m).eq)
        exact fun h hh k hk ↦ (hsub hh k hk).symm
      have hHQU₁_disj : HQ ⊓ U₁ = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro g ⟨hgHQ, hgU⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgU
        have hk_mod : u.1.1 ^ k = u.1.1 ^ (k : ZMod 2).val := by
          rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hu1_ord, ← ZMod.intCast_eq_intCast_iff]; simp
        rw [hk_mod] at hgHQ ⊢
        have hlt : (k : ZMod 2).val < 2 := ZMod.val_lt _
        interval_cases (k : ZMod 2).val
        · exact pow_zero u.1.1
        · exfalso
          rw [pow_one] at hgHQ
          obtain ⟨n, hn_b, v', hv'_s₀, hu_eq⟩ := hHQ_mem u.1.1 hgHQ
          have hv'_P₂ : v' ∈ P₂ := by
            obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv'_s₀
            exact P₂.zpow_mem s₀.2 m
          have hn_eq : n = u.1.1 * v'⁻¹ := eq_mul_inv_of_mul_eq hu_eq.symm
          have hn_mem : n ∈ P₂ ⊓ Subgroup.zpowers b :=
            ⟨hn_eq ▸ P₂.mul_mem u.1.2 (P₂.inv_mem hv'_P₂), hn_b⟩
          rw [hdisj_Pb, Subgroup.mem_bot] at hn_mem
          rw [hn_mem, one_mul] at hu_eq
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv'_s₀
          have hm_mod : s₀.1 ^ m = s₀.1 ^ (m : ZMod 4).val := by
            rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hs₀1_ord, ← ZMod.intCast_eq_intCast_iff]
            simp
          rw [hm_mod] at hu_eq
          have hu_P₂ : u.1 = s₀ ^ (m : ZMod 4).val := Subtype.ext hu_eq
          have hlt4 : (m : ZMod 4).val < 4 := ZMod.val_lt _
          interval_cases (m : ZMod 4).val
          · rw [pow_zero] at hu_P₂
            exact hu_ne1 (Subtype.ext hu_P₂)
          · rw [pow_one] at hu_P₂
            have h1 : φ s₀ = 1 := hu_P₂ ▸ MonoidHom.mem_ker.mp u.2
            exact absurd (h1.symm.trans hφ_s₀) (by decide)
          · have huz : u = z₂ := Subtype.ext hu_P₂
            exact hu_notMem (huz ▸ Subgroup.mem_zpowers z₂)
          · have hs3_φ : φ (s₀ ^ 3) = -1 := by rw [map_pow, hφ_s₀]; decide
            have h1 : φ (s₀ ^ 3) = 1 := hu_P₂ ▸ MonoidHom.mem_ker.mp u.2
            exact absurd (h1.symm.trans hs3_φ) (by decide)
      let eG := mulEquivProdOfCentralizing HQ U₁ hHQU₁_comm hHQU₁_disj
        (by rw [hHQ_card, hU₁_card, hcard])
      let b' : HQ := ⟨b, (le_sup_left : Subgroup.zpowers b ≤ HQ) (Subgroup.mem_zpowers b)⟩
      let s₀' : HQ :=
        ⟨s₀.1, (le_sup_right : Subgroup.zpowers s₀.1 ≤ HQ) (Subgroup.mem_zpowers s₀.1)⟩
      have hb'_ord : orderOf b' = 3 := (Subgroup.orderOf_coe b').symm.trans hb
      have hs₀'_ord : orderOf s₀' = 4 := (Subgroup.orderOf_coe s₀').symm.trans hs₀1_ord
      have hs₀b_inv : s₀.1 * b * s₀.1⁻¹ = b⁻¹ :=
        (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) hb hb_norm).mp hφ_s₀
      let eHQ : HQ ≃* QuaternionGroup 3 :=
        quaternion_of_order_four_inv_action (by decide) (by decide) hb'_ord hs₀'_ord
          (Subtype.ext hs₀b_inv) hHQ_card
      let u' : U₁ := ⟨u.1.1, Subgroup.mem_zpowers u.1.1⟩
      have hu'_top : ∀ x : U₁, x ∈ Subgroup.zpowers u' := fun ⟨x, hx⟩ ↦ by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx; exact ⟨m, Subtype.ext rfl⟩
      let eU₁ : U₁ ≃* Multiplicative (ZMod 2) :=
        (zmodMulEquivOfGenerator hu'_top hU₁_card).symm
      exact Or.inr (Or.inr (Or.inr ⟨eG.trans (MulEquiv.prodCongr eHQ eU₁)⟩))

/-! ### 3. Twelve-Way Classification of Non-Abelian Groups of Order 24 -/

/-- Every finite non-abelian group of cardinality `24` is isomorphic to one of the twelve canonical
non-abelian groups of order `24`. -/
theorem nonempty_mulEquiv_of_natCard_eq_twenty_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 24) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 6 × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* QuaternionGroup 3 × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* DihedralGroup 3 × Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* QuaternionGroup 2 × Multiplicative (ZMod 3)) ∨
      Nonempty (G ≃* DihedralGroup 12) ∨
      Nonempty (G ≃* QuaternionGroup 6) ∨
      Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (G ≃* DihedralGroup 4 × Multiplicative (ZMod 3)) ∨
      Nonempty (G ≃* MetacyclicU24) ∨
      Nonempty (G ≃* SemidirectV24) ∨
      Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₃ : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
  obtain ⟨hP₃_card, _, hn3_dvd, hn3_mod, hn3_pos⟩ :=
    sylow_card_and_index (k := 1) (m := 8) P₃ (by simpa using hcard) (by decide)
  have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have hle := Nat.le_of_dvd (by decide) hn3_dvd
    interval_cases Nat.card (Sylow 3 G) <;> omega
  rcases hn3_cases with hn3_one | hn3_four
  · obtain ⟨b, hb, _, hb_norm⟩ :=
      exists_normal_zpowers_of_sylow_unique P₃ (by simpa using hP₃_card) hn3_one
    let P₂ : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
    have hP₂_card : Nat.card P₂.1 = 8 := by
      simpa using
        (sylow_card_and_index (k := 3) (m := 3) P₂ (by simpa using hcard) (by decide)).1
    let φ₀ := conjZPowersHom (by decide : 1 < 3) hb hb_norm
    by_cases htriv : ∀ x : P₂.1, φ₀ x.1 = 1
    · let B := Subgroup.zpowers b
      have hB_card : Nat.card B = 3 := by rw [Nat.card_zpowers, hb]
      have hcomm : ∀ x ∈ P₂.1, ∀ n ∈ B, x * n = n * x := fun x hx n hn ↦ by
        have h1 : x * b * x⁻¹ = b :=
          (conjZPowersHom_eq_one_iff (by decide : 1 < 3) hb hb_norm).mp (htriv ⟨x, hx⟩)
        have hxb : Commute x b := show x * b = b * x by
          calc x * b = (x * b * x⁻¹) * x := by group
            _ = b * x := by rw [h1]
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
        exact (hxb.zpow_right m).eq
      let eG := mulEquivProdOfCentralizing P₂.1 B hcomm
        (inf_eq_bot_of_coprime _ _ (by rw [hP₂_card, hB_card]; decide))
        (by rw [hP₂_card, hB_card, hcard])
      let b' : B := ⟨b, Subgroup.mem_zpowers b⟩
      have hb'_top : ∀ y : B, y ∈ Subgroup.zpowers b' := fun ⟨y, hy⟩ ↦ by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy; exact ⟨m, Subtype.ext rfl⟩
      let eB : B ≃* Multiplicative (ZMod 3) := (zmodMulEquivOfGenerator hb'_top hB_card).symm
      have hP₂_nc : ¬ IsMulCommutative P₂.1 := fun _ ↦
        hnc (isMulCommutative_of_mulEquiv (eG.trans (MulEquiv.prodCongr (MulEquiv.refl _) eB)))
      rcases nonempty_mulEquiv_of_natCard_eq_eight hP₂_card hP₂_nc with hD | hQ
      · obtain ⟨eD⟩ := hD
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨eG.trans (MulEquiv.prodCongr eD eB)⟩))))))))
      · obtain ⟨eQ⟩ := hQ
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨eG.trans (MulEquiv.prodCongr eQ eB)⟩))))
    · push Not at htriv
      obtain ⟨s₀, hs₀_ne1⟩ := htriv
      have hs₀_neg : φ₀ s₀.1 = -1 := (zmod3_units_cases (φ₀ s₀.1)).resolve_left hs₀_ne1
      by_cases hP₂_comm : IsMulCommutative P₂.1
      · rcases order_twenty_four_abelian_sylow_two hcard hb hb_norm P₂.1 hP₂_card ⟨s₀, hs₀_neg⟩
          with hU24 | hD3Z4 | hD6Z2 | hQ3Z2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl hU24)))))))))
        · exact Or.inr (Or.inr (Or.inl hD3Z4))
        · exact Or.inl hD6Z2
        · exact Or.inr (Or.inl hQ3Z2)
      · rcases nonempty_mulEquiv_of_natCard_eq_eight hP₂_card hP₂_comm with hD | hQ
        · obtain ⟨eD₀⟩ := hD
          let eD : DihedralGroup 4 ≃* P₂.1 := eD₀.symm
          obtain ⟨hr4, hr1, hr2, hs0_sq, hs0_1, hsr0, hsr1_eq, hs1_sq, hs1_1, hsr1, hd_gen⟩ :=
            dihedral4_gen_rels
          let r : G := (eD (.r 1)).1
          let s : G := (eD (.sr 0)).1
          have hr_ord : orderOf r = 4 := orderOf_coe_map_eq_four eD hr4 hr1 hr2
          have hs_sq : s * s = 1 :=
            congrArg Subtype.val ((map_mul eD (.sr 0) (.sr 0)).symm.trans
              (by rw [hs0_sq, map_one]))
          have hs_ne1 : s ≠ 1 := fun h ↦
            hs0_1 (eD.injective ((Subtype.ext h).trans (map_one eD).symm))
          have hsr_inv : s * r * s⁻¹ = r⁻¹ := by
            have h1 := congrArg Subtype.val (congrArg eD hsr0)
            rwa [map_mul, map_mul, map_inv, map_inv] at h1
          rcases zmod3_units_cases (φ₀ r) with hφr | hφr <;>
            rcases zmod3_units_cases (φ₀ s) with hφs | hφs
          · exfalso
            obtain ⟨i, hi_cases⟩ := hd_gen (eD.symm s₀)
            have hs₀_eq : s₀ = eD (eD.symm s₀) := (eD.apply_symm_apply s₀).symm
            have hφ_one : φ₀ s₀.1 = 1 := by
              rcases hi_cases with hi | hi
              · have hval : s₀.1 = r ^ (i : ℕ) :=
                  (congrArg Subtype.val hs₀_eq).trans
                    (by rw [hi, map_pow]; rfl)
                rw [hval, map_pow, hφr, one_pow]
              · have hval : s₀.1 = s * r ^ (i : ℕ) :=
                  (congrArg Subtype.val hs₀_eq).trans
                    (by rw [hi, map_mul, map_pow]; rfl)
                rw [hval, map_mul, map_pow, hφs, hφr, one_pow, mul_one]
            exact hs₀_ne1 hφ_one
          · have hrb : Commute b r := by
              change b * r = r * b
              have h1 : r * b * r⁻¹ = b :=
                (conjZPowersHom_eq_one_iff (by decide : 1 < 3) hb hb_norm).mp hφr
              calc b * r = (r * b * r⁻¹) * r := by rw [h1]
                _ = r * b := by group
            have hc_ord : orderOf (b * r) = 12 := by
              rw [hrb.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hb, hr_ord]; decide),
                hb, hr_ord]
            have hsb : s * b * s⁻¹ = b⁻¹ :=
              (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) hb hb_norm).mp hφs
            have hsc : s * (b * r) * s⁻¹ = (b * r)⁻¹ := by
              calc s * (b * r) * s⁻¹ = (s * b * s⁻¹) * (s * r * s⁻¹) := by group
                _ = b⁻¹ * r⁻¹ := by rw [hsb, hsr_inv]
                _ = (b * r)⁻¹ := by rw [← mul_inv_rev, hrb.eq]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨dihedralMulEquivOfInvConj (by decide : 2 < 12) hc_ord hs_sq hs_ne1
                hsc (by omega)⟩)))))
          · have hrb : r * b * r⁻¹ = b⁻¹ :=
              (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) hb hb_norm).mp hφr
            have hsb : s * b * s⁻¹ = b :=
              (conjZPowersHom_eq_one_iff (by decide : 1 < 3) hb hb_norm).mp hφs
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨(semidirectV24MulEquiv hb hr_ord hs_sq hs_ne1 hsr_inv hrb hsb
                hcard).symm⟩))))))))))
          · let s₁ : G := (eD (.sr 1)).1
            have hs₁_eq : s₁ = s * r := by
              change (eD (.sr 1)).1 = (eD (.sr 0)).1 * (eD (.r 1)).1
              rw [hsr1_eq, map_mul]; rfl
            have hs₁_sq : s₁ * s₁ = 1 :=
              congrArg Subtype.val ((map_mul eD (.sr 1) (.sr 1)).symm.trans
                (by rw [hs1_sq, map_one]))
            have hs₁_ne1 : s₁ ≠ 1 := fun h ↦
              hs1_1 (eD.injective ((Subtype.ext h).trans (map_one eD).symm))
            have hs₁r_inv : s₁ * r * s₁⁻¹ = r⁻¹ := by
              have h1 := congrArg Subtype.val (congrArg eD hsr1)
              rwa [map_mul, map_mul, map_inv, map_inv] at h1
            have hrb : r * b * r⁻¹ = b⁻¹ :=
              (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) hb hb_norm).mp hφr
            have hφs₁ : φ₀ s₁ = 1 := by rw [hs₁_eq, map_mul, hφs, hφr]; decide
            have hs₁b : s₁ * b * s₁⁻¹ = b :=
              (conjZPowersHom_eq_one_iff (by decide : 1 < 3) hb hb_norm).mp hφs₁
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨(semidirectV24MulEquiv hb hr_ord hs₁_sq hs₁_ne1 hs₁r_inv hrb
                hs₁b hcard).symm⟩))))))))))
        · obtain ⟨eQ₀⟩ := hQ
          let eQ : QuaternionGroup 2 ≃* P₂.1 := eQ₀.symm
          obtain ⟨hxa1_eq, hp1, hp2, hp3⟩ := q8_pair_rels
          have hex_pair : ∃ x₀ y₀ : QuaternionGroup 2,
              (x₀ ^ 4 = 1 ∧ x₀ ≠ 1 ∧ x₀ ^ 2 ≠ 1 ∧ y₀ ^ 2 = x₀ ^ 2 ∧ y₀ * x₀ * y₀⁻¹ = x₀⁻¹) ∧
              φ₀ (eQ x₀).1 = 1 ∧ φ₀ (eQ y₀).1 = -1 := by
            rcases zmod3_units_cases (φ₀ (eQ (.a 1)).1) with ha | ha <;>
              rcases zmod3_units_cases (φ₀ (eQ (.xa 0)).1) with hxa | hxa
            · exfalso
              obtain ⟨i, hi_cases⟩ := q8_gen_decomp (eQ.symm s₀)
              have hs₀_eq : s₀ = eQ (eQ.symm s₀) := (eQ.apply_symm_apply s₀).symm
              have hφ_one : φ₀ s₀.1 = 1 := by
                rcases hi_cases with hi | hi
                · have hval : s₀.1 = ((eQ (.a 1)).1) ^ (i : ℕ) :=
                    (congrArg Subtype.val hs₀_eq).trans (by rw [hi, map_pow]; rfl)
                  rw [hval, map_pow, ha, one_pow]
                · have hval : s₀.1 = (eQ (.xa 0)).1 * ((eQ (.a 1)).1) ^ (i : ℕ) :=
                    (congrArg Subtype.val hs₀_eq).trans (by rw [hi, map_mul, map_pow]; rfl)
                  rw [hval, map_mul, map_pow, hxa, ha, one_pow, mul_one]
              exact hs₀_ne1 hφ_one
            · exact ⟨.a 1, .xa 0, hp1, ha, hxa⟩
            · exact ⟨.xa 0, .a 1, hp2, hxa, ha⟩
            · refine ⟨.xa 1, .a 1, hp3, ?_, ha⟩
              have hval : (eQ (.xa 1)).1 = (eQ (.xa 0)).1 * (eQ (.a 1)).1 := by
                rw [hxa1_eq, map_mul]; rfl
              rw [hval, map_mul, hxa, ha]; decide
          obtain ⟨x₀, y₀, ⟨hx₀4, hx₀1, hx₀2, hy₀_sq, hy₀x₀⟩, hφx, hφy⟩ := hex_pair
          let x : G := (eQ x₀).1
          let y : G := (eQ y₀).1
          have hx_ord : orderOf x = 4 := orderOf_coe_map_eq_four eQ hx₀4 hx₀1 hx₀2
          have hy_sq : y ^ 2 = x ^ 2 := by
            simpa [x, y, Subgroup.coe_pow] using congrArg Subtype.val (congrArg eQ hy₀_sq)
          have hyx_inv : y * x * y⁻¹ = x⁻¹ := by
            simpa [x, y, map_mul, map_inv] using congrArg Subtype.val (congrArg eQ hy₀x₀)
          have hbx : Commute b x := by
            change b * x = x * b
            have h1 : x * b * x⁻¹ = b :=
              (conjZPowersHom_eq_one_iff (by decide : 1 < 3) hb hb_norm).mp hφx
            calc b * x = (x * b * x⁻¹) * x := by rw [h1]
              _ = x * b := by group
          have hc_ord : orderOf (b * x) = 2 * 6 := by
            rw [hbx.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hb, hx_ord]; decide),
              hb, hx_ord]
          have hb3 : b ^ 3 = 1 := hb ▸ pow_orderOf_eq_one b
          have hx4 : x ^ 4 = 1 := hx_ord ▸ pow_orderOf_eq_one x
          have hc6 : y ^ 2 = (b * x) ^ 6 := by
            rw [hbx.mul_pow, show (6 : ℕ) = 3 * 2 by rfl, pow_mul b 3 2, hb3, one_pow, one_mul,
              show 3 * 2 = 4 + 2 by rfl, pow_add, hx4, one_mul, hy_sq]
          have hyb : y * b * y⁻¹ = b⁻¹ :=
            (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) hb hb_norm).mp hφy
          have hyc : y * (b * x) * y⁻¹ = (b * x)⁻¹ := by
            calc y * (b * x) * y⁻¹ = (y * b * y⁻¹) * (y * x * y⁻¹) := by group
              _ = b⁻¹ * x⁻¹ := by rw [hyb, hyx_inv]
              _ = (b * x)⁻¹ := by rw [← mul_inv_rev, hbx.eq]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨quaternionMulEquivOfInvConj (by decide : 2 ≤ 6) hc_ord hc6 hyc
              (by omega)⟩))))))
  · rcases nonempty_mulEquiv_of_natCard_eq_twenty_four_sylow_four hcard hn3_four with
      hS4 | hA4Z2 | hSL23
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS4)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hA4Z2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr hSL23))))))))))

end Papers.arxiv_2310_19370
