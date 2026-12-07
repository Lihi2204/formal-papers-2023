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

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2310_19370.SmallOrderNonAbelian
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Order-24 Groups with Four Sylow 3-Subgroups

Classification of finite groups `G` of cardinality `24` having `Nat.card (Sylow 3 G) = 4` into
`Equiv.Perm (Fin 4)`, `alternatingGroup (Fin 4) × Multiplicative (ZMod 2)`, and
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.19370».nonempty_mulEquiv_of_natCard_eq_twenty_four_sylow_four`: every finite
  group of cardinality `24` with four Sylow `3`-subgroups is isomorphic to `Equiv.Perm (Fin 4)`,
  `alternatingGroup (Fin 4) × Multiplicative (ZMod 2)`, or
  `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v2`, Section 4, non-normal Sylow `3`-subgroup branch of Case 6 (`|G| = 24`).
-/

public section

namespace Papers.arxiv_2310_19370

/-! ### 1. Finite Group Computations in `alternatingGroup (Fin 4)`, `DihedralGroup 4`, `Q₈`, and
`SL(2, ZMod 3)` -/

private theorem alt4_fixed_of_sq_eq_one :
    ∀ γ v : alternatingGroup (Fin 4),
      γ ^ 3 = 1 → γ ≠ 1 → v ^ 2 = 1 → γ * v * γ⁻¹ = v → v = 1 := by decide

private theorem comm_norm_mul {M : Type*} [Group M] [IsMulCommutative M] (a b c d e f : M) :
    (a * b) * (c * d) * (e * f) = (a * c * e) * (b * d * f) := by
  calc (a * b) * (c * d) * (e * f)
      = a * (b * (c * d)) * (e * f) := by group
    _ = a * ((c * d) * b) * (e * f) := by rw [mul_comm' b (c * d)]
    _ = a * c * (d * b) * (e * f) := by group
    _ = a * c * (b * d) * (e * f) := by rw [mul_comm' d b]
    _ = a * c * ((b * d) * e) * f := by group
    _ = a * c * (e * (b * d)) * f := by rw [mul_comm' (b * d) e]
    _ = (a * c * e) * (b * d * f) := by group

private theorem alt4_norm_of_kleinFour (γ v : alternatingGroup (Fin 4))
    (hγ3 : γ ^ 3 = 1) (hγ1 : γ ≠ 1) (hv : v ∈ alternatingGroup.kleinFour (Fin 4)) :
    v * (γ * v * γ⁻¹) * (γ ^ 2 * v * (γ ^ 2)⁻¹) = 1 := by
  let V₄ := alternatingGroup.kleinFour (Fin 4)
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hV_norm : V₄.Normal := alternatingGroup.normal_kleinFour h4
  have hV_sq : ∀ x : V₄, x ^ 2 = 1 := fun x ↦
    (alternatingGroup.exponent_kleinFour_of_card_eq_four h4) ▸ Monoid.pow_exponent_eq_one x
  have : IsMulCommutative V₄ := isMulCommutative_of_forall_sq_eq_one hV_sq
  let a : V₄ := ⟨v, hv⟩
  let b : V₄ := ⟨γ * v * γ⁻¹, hV_norm.conj_mem v hv γ⟩
  let d : V₄ := ⟨γ ^ 2 * v * (γ ^ 2)⁻¹, hV_norm.conj_mem v hv (γ ^ 2)⟩
  let u : V₄ := a * b * d
  have hγ3_mul : γ * γ * γ = 1 := by simpa [pow_three, mul_assoc] using hγ3
  have hγb : γ * b.1 * γ⁻¹ = d.1 := by simp [b, d, sq]; group
  have hγd : γ * d.1 * γ⁻¹ = a.1 := by
    calc γ * (γ ^ 2 * v * (γ ^ 2)⁻¹) * γ⁻¹ = (γ * γ * γ) * v * (γ * γ * γ)⁻¹ := by
          simp only [sq]; group
      _ = v := by rw [hγ3_mul]; group
  have hu_fix : γ * u.1 * γ⁻¹ = u.1 := by
    have hcomm : b.1 * d.1 * a.1 = a.1 * b.1 * d.1 :=
      congrArg Subtype.val (show b * d * a = a * b * d by rw [mul_comm' (b * d) a, mul_assoc])
    calc γ * (a.1 * b.1 * d.1) * γ⁻¹
        = (γ * a.1 * γ⁻¹) * (γ * b.1 * γ⁻¹) * (γ * d.1 * γ⁻¹) := by group
      _ = b.1 * d.1 * a.1 := by rw [hγb, hγd]
      _ = u.1 := hcomm
  exact alt4_fixed_of_sq_eq_one γ u.1 hγ3 hγ1 (congrArg Subtype.val (hV_sq u)) hu_fix

private theorem natCard_subgroupOf_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card (A.subgroupOf B) = Nat.card A :=
  Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun a ↦ ⟨⟨a.1, h a.2⟩, a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem dihedral4_exists_sq_ne_one :
    ∃ x : DihedralGroup 4, x ^ 2 ≠ 1 := by decide

private theorem dihedral4_sq_ne_one_eq_or_inv :
    ∀ x y : DihedralGroup 4,
      x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y = x ∨ y = x⁻¹ := by decide

private theorem q8_sq_eq_one_cases :
    ∀ q : QuaternionGroup 2, q ^ 2 = 1 → q = 1 ∨ q = .a 2 := by decide

private theorem q8_a2_props :
    (.a 2 : QuaternionGroup 2) ≠ 1 ∧ (.a 2 : QuaternionGroup 2) ^ 2 = 1 ∧
      ∀ q : QuaternionGroup 2, .a 2 * q = q * .a 2 := by decide

private theorem q8_a1_sq : (.a 1 : QuaternionGroup 2) ^ 2 = .a 2 := by decide

private theorem q8_a3_eq : (.a 3 : QuaternionGroup 2) = .a 1 * .a 2 := by decide

private theorem q8_aut_rels :
    (.xa 0 : QuaternionGroup 2) ^ (2 * 2) = 1 ∧
      (.a 1 * .xa 0 : QuaternionGroup 2) ^ 2 = (.xa 0) ^ 2 ∧
      (.a 1 * .xa 0 : QuaternionGroup 2) * .xa 0 * (.a 1 * .xa 0)⁻¹ = (.xa 0)⁻¹ := by decide

private noncomputable def q8OrderThreeEnd : QuaternionGroup 2 →* QuaternionGroup 2 :=
  QuaternionGroup.liftHom q8_aut_rels.1 q8_aut_rels.2.1 q8_aut_rels.2.2

private theorem q8_gen_cases :
    ∀ v w : QuaternionGroup 2,
      v ≠ 1 → v ≠ .a 2 → v ≠ .a 1 → v ≠ .a 3 →
      ((.a 1 : QuaternionGroup 2) * v * w = 1 ∨ (.a 1 : QuaternionGroup 2) * v * w = .a 2) →
      (∃ i₀ j₀ : QuaternionGroup 2,
        ((i₀ = .a 1 ∧ j₀ = v ∧ w = i₀ * j₀) ∨
          (i₀ = .a 2 * .a 1 ∧ j₀ = .a 2 * v ∧ .a 2 * w = i₀ * j₀)) ∧
        i₀ ^ 4 = 1 ∧ i₀ ^ 2 = .a 2 ∧ j₀ ^ 2 = i₀ ^ 2 ∧
        j₀ * i₀ * j₀⁻¹ = i₀⁻¹ ∧ (∀ k : Fin 4, j₀ ≠ i₀ ^ (k : ℕ))) := by decide

private def sl23MatI : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![0, 2; 1, 0], by decide⟩

private def sl23MatJ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![1, 1; 1, 2], by decide⟩

private def sl23MatC : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![1, 1; 0, 1], by decide⟩

private theorem sl23_rels :
    sl23MatI ^ 4 = 1 ∧ sl23MatI ≠ 1 ∧ sl23MatI ^ 2 ≠ 1 ∧
      sl23MatJ ^ 2 = sl23MatI ^ 2 ∧ sl23MatJ * sl23MatI * sl23MatJ⁻¹ = sl23MatI⁻¹ ∧
      (∀ k : Fin 4, sl23MatJ ≠ sl23MatI ^ (k : ℕ)) ∧
      sl23MatC ^ 3 = 1 ∧ sl23MatC ≠ 1 ∧
      sl23MatC * sl23MatI * sl23MatC⁻¹ = sl23MatJ ∧
      sl23MatC * sl23MatJ * sl23MatC⁻¹ = sl23MatI * sl23MatJ := by decide

/-! ### 2. Parameterization of Binary Tetrahedral Presentations `Q₈ ⋊ C₃` -/

private noncomputable def q8SemidirectEquiv {M : Type*} [Group M] [Finite M]
    (hcard : Nat.card M = 24) {i₁ j₁ c : M} (hi_ord : orderOf i₁ = 4)
    (hj_sq : j₁ ^ 2 = i₁ ^ 2) (hji : j₁ * i₁ * j₁⁻¹ = i₁⁻¹)
    (hj_notMem : j₁ ∉ Subgroup.zpowers i₁) (hc_ord : orderOf c = 3)
    (hci : c * i₁ * c⁻¹ = j₁) (hcj : c * j₁ * c⁻¹ = i₁ * j₁) :
    { e : QuaternionGroup 2 × ZMod 3 ≃ M //
      ∀ p₁ p₂ : QuaternionGroup 2 × ZMod 3,
        e p₁ * e p₂ = e (p₁.1 * (q8OrderThreeEnd^[p₁.2.val]) p₂.1, p₁.2 + p₂.2) } := by
  have hi4 : i₁ ^ (2 * 2) = 1 := by
    rw [show 2 * 2 = orderOf i₁ from hi_ord.symm, pow_orderOf_eq_one]
  let φ : QuaternionGroup 2 →* M := QuaternionGroup.liftHom (n := 2) hi4 hj_sq hji
  have hφ_inj : Function.Injective φ :=
    QuaternionGroup.liftHom_injective hi_ord hj_sq hji hj_notMem
  have hφ_a1 : φ (.a 1) = i₁ := QuaternionGroup.liftHom_a_one hi4 hj_sq hji
  have hφ_xa0 : φ (.xa 0) = j₁ := QuaternionGroup.liftHom_xa_zero hi4 hj_sq hji
  have hf_a1 : q8OrderThreeEnd (.a 1) = .xa 0 :=
    QuaternionGroup.liftHom_a_one q8_aut_rels.1 q8_aut_rels.2.1 q8_aut_rels.2.2
  have hf_xa0 : q8OrderThreeEnd (.xa 0) = .a 1 * .xa 0 :=
    QuaternionGroup.liftHom_xa_zero q8_aut_rels.1 q8_aut_rels.2.1 q8_aut_rels.2.2
  have hconj_hom : (MulAut.conj c).toMonoidHom.comp φ = φ.comp q8OrderThreeEnd :=
    QuaternionGroup.hom_ext
      (by change c * φ (.a 1) * c⁻¹ = φ (q8OrderThreeEnd (.a 1))
          rw [hφ_a1, hf_a1, hφ_xa0, hci])
      (by change c * φ (.xa 0) * c⁻¹ = φ (q8OrderThreeEnd (.xa 0))
          rw [hφ_xa0, hf_xa0, map_mul, hφ_a1, hφ_xa0, hcj])
  have hconj_iter : ∀ (n : ℕ) (q : QuaternionGroup 2),
      c ^ n * φ q * (c ^ n)⁻¹ = φ ((q8OrderThreeEnd^[n]) q) := by
    intro n
    induction n with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      have h1 : c * φ ((q8OrderThreeEnd^[n]) q) * c⁻¹ =
          φ (q8OrderThreeEnd ((q8OrderThreeEnd^[n]) q)) :=
        DFunLike.congr_fun hconj_hom ((q8OrderThreeEnd^[n]) q)
      calc c ^ (n + 1) * φ q * (c ^ (n + 1))⁻¹
          = c * (c ^ n * φ q * (c ^ n)⁻¹) * c⁻¹ := by rw [pow_succ']; group
        _ = φ ((q8OrderThreeEnd^[n + 1]) q) := by
          rw [ih q, h1, Function.iterate_succ_apply']
  have hrange_card : Nat.card φ.range = 8 :=
    (Nat.card_range_of_injective hφ_inj).trans (QuaternionGroup.nat_card 2)
  have hdisj : φ.range ⊓ Subgroup.zpowers c = ⊥ :=
    inf_eq_bot_of_coprime _ _ (by rw [hrange_card, Nat.card_zpowers, hc_ord]; decide)
  let toM : QuaternionGroup 2 × ZMod 3 → M := fun p ↦ φ p.1 * c ^ p.2.val
  have htoM_inj : Function.Injective toM := by
    rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ heq
    change φ q₁ * c ^ k₁.val = φ q₂ * c ^ k₂.val at heq
    have hmem_eq : (φ q₂)⁻¹ * φ q₁ = c ^ k₂.val * (c ^ k₁.val)⁻¹ := by
      calc (φ q₂)⁻¹ * φ q₁ = (φ q₂)⁻¹ * (φ q₁ * c ^ k₁.val) * (c ^ k₁.val)⁻¹ := by group
        _ = c ^ k₂.val * (c ^ k₁.val)⁻¹ := by rw [heq]; group
    have hmem : (φ q₂)⁻¹ * φ q₁ ∈ φ.range ⊓ Subgroup.zpowers c :=
      ⟨φ.range.mul_mem (φ.range.inv_mem ⟨q₂, rfl⟩) ⟨q₁, rfl⟩,
        hmem_eq ▸ (Subgroup.zpowers c).mul_mem
          ((Subgroup.zpowers c).pow_mem (Subgroup.mem_zpowers c) _)
          ((Subgroup.zpowers c).inv_mem
            ((Subgroup.zpowers c).pow_mem (Subgroup.mem_zpowers c) _))⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hq : q₁ = q₂ := hφ_inj (eq_of_inv_mul_eq_one hmem).symm
    subst hq
    have hc_eq : c ^ k₁.val = c ^ k₂.val := mul_left_cancel heq
    rw [pow_eq_pow_iff_modEq, hc_ord, Nat.ModEq,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hc_eq
    exact Prod.ext rfl (ZMod.val_injective 3 hc_eq)
  have : Fintype M := Fintype.ofFinite M
  let e : QuaternionGroup 2 × ZMod 3 ≃ M := Equiv.ofBijective toM
    ((Fintype.bijective_iff_injective_and_card toM).mpr ⟨htoM_inj, by
      rw [Fintype.card_prod, QuaternionGroup.card, ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩)
  refine ⟨e, fun p₁ p₂ ↦ ?_⟩
  change φ p₁.1 * c ^ p₁.2.val * (φ p₂.1 * c ^ p₂.2.val) =
    φ (p₁.1 * (q8OrderThreeEnd^[p₁.2.val]) p₂.1) * c ^ (p₁.2 + p₂.2).val
  have hc_mod : c ^ (p₁.2.val + p₂.2.val) = c ^ (p₁.2 + p₂.2).val := by
    have hmod := (pow_mod_orderOf c (p₁.2.val + p₂.2.val)).symm
    rw [hc_ord] at hmod
    rw [ZMod.val_add, ← hmod]
  calc φ p₁.1 * c ^ p₁.2.val * (φ p₂.1 * c ^ p₂.2.val)
      = φ p₁.1 * (c ^ p₁.2.val * φ p₂.1 * (c ^ p₁.2.val)⁻¹) * c ^ (p₁.2.val + p₂.2.val) := by
        rw [pow_add]; group
    _ = φ (p₁.1 * (q8OrderThreeEnd^[p₁.2.val]) p₂.1) * c ^ (p₁.2 + p₂.2).val := by
        rw [hconj_iter, ← map_mul, hc_mod]

private noncomputable def mulEquivSl2ZMod3OfQ8Action {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 24) {i₁ j₁ c : G} (hi_ord : orderOf i₁ = 4)
    (hj_sq : j₁ ^ 2 = i₁ ^ 2) (hji : j₁ * i₁ * j₁⁻¹ = i₁⁻¹)
    (hj_notMem : j₁ ∉ Subgroup.zpowers i₁) (hc_ord : orderOf c = 3)
    (hci : c * i₁ * c⁻¹ = j₁) (hcj : c * j₁ * c⁻¹ = i₁ * j₁) :
    G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := by
  obtain ⟨hI4, hI1, hI2, hJ_sq, hJI, hJ_pow, hC3, hC1, hCI, hCJ⟩ := sl23_rels
  have hI_ord : orderOf sl23MatI = 4 := by
    have hdvd : orderOf sl23MatI ∣ 4 := orderOf_dvd_of_pow_eq_one hI4
    have hpos : 0 < orderOf sl23MatI := orderOf_pos sl23MatI
    have hle : orderOf sl23MatI ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf sl23MatI ≠ 1 := fun h ↦ hI1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf sl23MatI ≠ 2 := fun h ↦
      hI2 ((congrArg (sl23MatI ^ ·) h).symm.trans (pow_orderOf_eq_one sl23MatI))
    interval_cases orderOf sl23MatI <;> omega
  have hC_ord : orderOf sl23MatC = 3 :=
    ((Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hC3)).resolve_left
      fun h ↦ hC1 (orderOf_eq_one_iff.mp h))
  have hJ_notMem : sl23MatJ ∉ Subgroup.zpowers sl23MatI := fun hmem ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk_mod : sl23MatI ^ k = sl23MatI ^ (k : ZMod 4).val := by
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hI_ord, ← ZMod.intCast_eq_intCast_iff]; simp
    exact hJ_pow ⟨(k : ZMod 4).val, ZMod.val_lt _⟩ (hk.symm.trans hk_mod)
  have hS_card : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
    simpa [Nat.card_zmod] using Matrix.SpecialLinearGroup.natCard_fin_two (ZMod 3)
  obtain ⟨eG, heG⟩ := q8SemidirectEquiv hcard hi_ord hj_sq hji hj_notMem hc_ord hci hcj
  obtain ⟨eS, heS⟩ := q8SemidirectEquiv hS_card hI_ord hJ_sq hJI hJ_notMem hC_ord hCI hCJ
  refine MulEquiv.mk (eG.symm.trans eS) fun g₁ g₂ ↦ ?_
  set p₁ := eG.symm g₁
  set p₂ := eG.symm g₂
  have hg₁ : g₁ = eG p₁ := (eG.apply_symm_apply g₁).symm
  have hg₂ : g₂ = eG p₂ := (eG.apply_symm_apply g₂).symm
  change eS (eG.symm (g₁ * g₂)) = eS p₁ * eS p₂
  rw [hg₁, hg₂, heG p₁ p₂, eG.symm_apply_apply, heS p₁ p₂]

/-! ### 3. Main Theorem for `Nat.card (Sylow 3 G) = 4` -/

/-- Every finite group of cardinality `24` with four Sylow `3`-subgroups is isomorphic to
`Equiv.Perm (Fin 4)`, `alternatingGroup (Fin 4) × Multiplicative (ZMod 2)`, or
`Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
theorem nonempty_mulEquiv_of_natCard_eq_twenty_four_sylow_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 24) (hn3 : Nat.card (Sylow 3 G) = 4) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (G ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ3_all : ∀ Q : Sylow 3 G, Nat.card Q = 3 := fun Q ↦
    by simpa using (sylow_card_and_index (k := 1) (m := 8) Q (by simpa using hcard) (by decide)).1
  have hnorm_card : ∀ Q : Sylow 3 G, Nat.card ↥(Subgroup.normalizer (Q : Set G)) = 6 := fun Q ↦ by
    have hmul := (Subgroup.normalizer (Q : Set G)).index_mul_card
    rw [← Q.card_eq_index_normalizer, hn3, hcard] at hmul; omega
  let α := MulAction.toPermHom G (Sylow 3 G)
  let ePerm := (Finite.equivFinOfCardEq hn3).permCongrHom
  let ψ : G →* Equiv.Perm (Fin 4) := ePerm.toMonoidHom.comp α
  let K : Subgroup G := ψ.ker
  have hK_le_norm : ∀ Q : Sylow 3 G, K ≤ Subgroup.normalizer (Q : Set G) := fun Q g hg ↦ by
    have hα : α g = 1 := ePerm.injective ((MonoidHom.mem_ker.mp hg).trans (map_one ePerm).symm)
    exact Sylow.smul_eq_iff_mem_normalizer.mp (Equiv.Perm.ext_iff.mp hα Q)
  let Q₀ : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
  have hK_dvd6 : Nat.card K ∣ 6 :=
    (Subgroup.card_dvd_of_le (hK_le_norm Q₀)).trans (dvd_of_eq (hnorm_card Q₀))
  have hK_not3 : ¬ 3 ∣ Nat.card K := fun hdvd3 ↦ by
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 hdvd3
    have hx1_ord : orderOf x.1 = 3 := (Subgroup.orderOf_coe x).trans hx_ord
    have hx3 : x.1 ^ 3 = 1 := hx1_ord ▸ pow_orderOf_eq_one x.1
    have hmem_all : ∀ Q : Sylow 3 G, x.1 ∈ Q.1 := fun Q ↦ by
      let NQ := Subgroup.normalizer (Q : Set G)
      let Q' : Subgroup NQ := Q.1.subgroupOf NQ
      have hQ'_card : Nat.card Q' = 3 := (natCard_subgroupOf_of_le Subgroup.le_normalizer).trans
        (hQ3_all Q)
      have hQ'_idx : Q'.index = 2 := by
        have hmul := Q'.index_mul_card; rw [hQ'_card, hnorm_card Q] at hmul; omega
      have hQ'_norm : Q'.Normal := Subgroup.normal_of_index_eq_two hQ'_idx
      let u : NQ := ⟨x.1, hK_le_norm Q x.2⟩
      have hu2 : u ^ 2 ∈ Q' := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
        have hq_card : Nat.card (NQ ⧸ Q') = 2 := Subgroup.index_eq_card Q' ▸ hQ'_idx
        exact orderOf_dvd_iff_pow_eq_one.mp
          (hq_card ▸ orderOf_dvd_natCard (QuotientGroup.mk u : NQ ⧸ Q'))
      have hx2 : x.1 ^ 2 ∈ Q.1 := hu2
      have hx4 : (x.1 ^ 2) ^ 2 = x.1 := by
        calc (x.1 ^ 2) ^ 2 = x.1 ^ 3 * x.1 := by group
          _ = x.1 := by rw [hx3, one_mul]
      exact hx4 ▸ Q.1.pow_mem hx2 2
    have : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨Q₁, Q₂, hne⟩ := exists_pair_ne (Sylow 3 G)
    have hbot : x.1 ∈ Q₁.1 ⊓ Q₂.1 := ⟨hmem_all Q₁, hmem_all Q₂⟩
    rw [prime_sylow_inf_eq_bot (hQ3_all Q₁) (hQ3_all Q₂) hne, Subgroup.mem_bot] at hbot
    rw [hbot, orderOf_one] at hx1_ord
    exact absurd hx1_ord (by decide)
  have hK_cases : Nat.card K = 1 ∨ Nat.card K = 2 := by
    have hle := Nat.le_of_dvd (by decide) hK_dvd6
    interval_cases Nat.card K <;> omega
  rcases hK_cases with hK1 | hK2
  · have hψ_inj : Function.Injective ψ :=
      (MonoidHom.ker_eq_bot_iff ψ).mp (Subgroup.eq_bot_of_card_eq K hK1)
    have : Fintype G := Fintype.ofFinite G
    exact Or.inl ⟨MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψ_inj, by
        rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_perm, Fintype.card_fin]; decide⟩)⟩
  · have hK_norm : K.Normal := ψ.normal_ker
    obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by rw [hK2])
    let z : G := z₀.1
    have hz_ord : orderOf z = 2 := (Subgroup.orderOf_coe z₀).trans hz₀_ord
    have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
    have hz_ne1 : z ≠ 1 := fun h ↦ by
      rw [h, orderOf_one] at hz_ord; exact absurd hz_ord (by decide)
    have hK_zpow : Subgroup.zpowers z = K :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z₀.2)
        (by rw [Nat.card_zpowers, hz_ord, hK2])
    have hK_mem_iff : ∀ g : G, g ∈ K ↔ g = 1 ∨ g = z := fun g ↦ by
      rw [← hK_zpow]
      refine ⟨fun hg ↦ ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hk_mod : z ^ k = z ^ (k : ZMod 2).val := by
          rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hz_ord, ← ZMod.intCast_eq_intCast_iff]; simp
        rw [hk_mod]
        have hlt : (k : ZMod 2).val < 2 := ZMod.val_lt _
        interval_cases (k : ZMod 2).val
        · exact Or.inl (pow_zero z)
        · exact Or.inr (pow_one z)
      · rintro (rfl | rfl)
        · exact (Subgroup.zpowers z).one_mem
        · exact Subgroup.mem_zpowers z
    have hz_center : z ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
      rcases (hK_mem_iff (g * z * g⁻¹)).mp (hK_norm.conj_mem z z₀.2 g) with h1 | hz'
      · exfalso; apply hz_ne1
        calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
          _ = 1 := by rw [h1]; group
      · calc g * z = (g * z * g⁻¹) * g := by group
          _ = z * g := by rw [hz']
    have hrange_card : Nat.card ψ.range = 12 := by
      have hmul := ψ.ker.index_mul_card
      rw [Subgroup.index_ker, hK2, hcard] at hmul; omega
    have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    have hrange_idx : ψ.range.index = 2 := by
      have hmul := ψ.range.index_mul_card; rw [hrange_card, hS4] at hmul; omega
    have hcard4 : Nat.card (Fin 4) = 4 := by simp
    have halt_card : Nat.card (alternatingGroup (Fin 4)) = 12 :=
      alternatingGroup.card_of_card_eq_four hcard4
    have halt_eq : alternatingGroup (Fin 4) = ψ.range :=
      Subgroup.eq_of_le_of_card_ge (Equiv.Perm.alternatingGroup_le_of_index_le_two (by omega))
        (by rw [hrange_card, halt_card])
    let π : G →* alternatingGroup (Fin 4) :=
      (MulEquiv.subgroupCongr halt_eq.symm).toMonoidHom.comp ψ.rangeRestrict
    have hπ_surj : Function.Surjective π :=
      (MulEquiv.subgroupCongr halt_eq.symm).surjective.comp ψ.rangeRestrict_surjective
    have hπ_ker : π.ker = K := by
      ext g; simp [π, K, MonoidHom.mem_ker]
    let V₄ : Subgroup (alternatingGroup (Fin 4)) := alternatingGroup.kleinFour (Fin 4)
    have hV₄_norm : V₄.Normal := alternatingGroup.normal_kleinFour hcard4
    have hV₄_card : Nat.card V₄ = 4 := alternatingGroup.kleinFour_card_of_card_eq_four hcard4
    have hV₄_sq : ∀ v : alternatingGroup (Fin 4), v ∈ V₄ → v ^ 2 = 1 := fun v hv ↦ by
      have hexp := alternatingGroup.exponent_kleinFour_of_card_eq_four hcard4
      have h1 : (⟨v, hv⟩ : V₄) ^ 2 = 1 := hexp ▸ Monoid.pow_exponent_eq_one (⟨v, hv⟩ : V₄)
      exact congrArg Subtype.val h1
    let P : Subgroup G := V₄.comap π
    have hP_norm : P.Normal := hV₄_norm.comap π
    have hP_idx : P.index = 3 := by
      have hV_idx : V₄.index = 3 := by
        have hmul := V₄.index_mul_card; rw [hV₄_card, halt_card] at hmul; omega
      exact (Subgroup.index_comap_of_surjective V₄ hπ_surj).trans hV_idx
    have hP_card : Nat.card P = 8 := by
      have hmul := P.index_mul_card; rw [hP_idx, hcard] at hmul; omega
    have hK_le_P : K ≤ P := fun g hg ↦ by
      change π g ∈ V₄; rw [MonoidHom.mem_ker.mp (hπ_ker ▸ hg)]; exact V₄.one_mem
    have hzP : z ∈ P := hK_le_P z₀.2
    obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hcard]; decide)
    have hc3 : c ^ 3 = 1 := hc_ord ▸ pow_orderOf_eq_one c
    have hc3_mul : c * c * c = 1 := by simpa [pow_three, mul_assoc] using hc3
    have hπc_pow : (π c) ^ 3 = 1 := by rw [← map_pow, hc3, map_one]
    have hπc_ne1 : π c ≠ 1 := fun h1 ↦ by
      have hcK : c ∈ K := hπ_ker ▸ MonoidHom.mem_ker.mpr h1
      rcases (hK_mem_iff c).mp hcK with rfl | hcz
      · rw [orderOf_one] at hc_ord; exact absurd hc_ord (by decide)
      · rw [hcz, hz_ord] at hc_ord; exact absurd hc_ord (by decide)
    have hnorm_in_K : ∀ x : G, x ∈ P → x * (c * x * c⁻¹) * (c ^ 2 * x * (c ^ 2)⁻¹) ∈ K :=
      fun x hx ↦ by
        rw [← hπ_ker, MonoidHom.mem_ker]
        simpa [map_mul, map_pow, map_inv] using
          alt4_norm_of_kleinFour (π c) (π x) hπc_pow hπc_ne1 hx
    by_cases hP_comm : IsMulCommutative P
    · let normP : P →* P :=
        { toFun := fun x ↦ ⟨x.1 * (c * x.1 * c⁻¹) * (c ^ 2 * x.1 * (c ^ 2)⁻¹),
            P.mul_mem (P.mul_mem x.2 (hP_norm.conj_mem x.1 x.2 c))
              (hP_norm.conj_mem x.1 x.2 (c ^ 2))⟩
          map_one' := Subtype.ext <| by
            change (1 : G) * (c * 1 * c⁻¹) * (c ^ 2 * 1 * (c ^ 2)⁻¹) = 1; group
          map_mul' := fun x y ↦ Subtype.ext <| by
            let cx : P := ⟨c * x.1 * c⁻¹, hP_norm.conj_mem x.1 x.2 c⟩
            let cy : P := ⟨c * y.1 * c⁻¹, hP_norm.conj_mem y.1 y.2 c⟩
            let c2x : P := ⟨c ^ 2 * x.1 * (c ^ 2)⁻¹, hP_norm.conj_mem x.1 x.2 (c ^ 2)⟩
            let c2y : P := ⟨c ^ 2 * y.1 * (c ^ 2)⁻¹, hP_norm.conj_mem y.1 y.2 (c ^ 2)⟩
            have h1 : c * (x.1 * y.1) * c⁻¹ = cx.1 * cy.1 := by simp [cx, cy]
            have h2 : c ^ 2 * (x.1 * y.1) * (c ^ 2)⁻¹ = c2x.1 * c2y.1 := by simp [c2x, c2y]
            change (x.1 * y.1) * (c * (x.1 * y.1) * c⁻¹) * (c ^ 2 * (x.1 * y.1) * (c ^ 2)⁻¹) =
              (x.1 * cx.1 * c2x.1) * (y.1 * cy.1 * c2y.1)
            rw [h1, h2]
            exact congrArg Subtype.val (comm_norm_mul x y cx cy c2x c2y) }
      let KP : Subgroup P := K.subgroupOf P
      have hKP_card : Nat.card KP = 2 := (natCard_subgroupOf_of_le hK_le_P).trans hK2
      have hrange_le : normP.range ≤ KP := by
        rintro _ ⟨x, rfl⟩; exact hnorm_in_K x.1 x.2
      have hnorm_z : (normP ⟨z, hzP⟩).1 = z := by
        have hcz : c * z * c⁻¹ = z := by
          rw [Subgroup.mem_center_iff.mp hz_center c]; group
        have hc2z : c ^ 2 * z * (c ^ 2)⁻¹ = z := by
          rw [Subgroup.mem_center_iff.mp hz_center (c ^ 2)]; group
        change z * (c * z * c⁻¹) * (c ^ 2 * z * (c ^ 2)⁻¹) = z
        rw [hcz, hc2z, ← sq, hz_sq, one_mul]
      have hrange_gt1 : 1 < Nat.card normP.range := by
        have : Nontrivial normP.range := ⟨⟨1, normP.range.one_mem⟩,
          ⟨normP ⟨z, hzP⟩, ⟨⟨z, hzP⟩, rfl⟩⟩, fun heq ↦
            hz_ne1 (((congrArg Subtype.val (congrArg Subtype.val heq)).trans hnorm_z).symm)⟩
        exact Finite.one_lt_card_iff_nontrivial.mpr this
      have hrange_card2 : Nat.card normP.range = 2 := by
        have hdvd : Nat.card normP.range ∣ 2 :=
          hKP_card ▸ Subgroup.card_dvd_of_le hrange_le
        have hle := Nat.le_of_dvd (by decide) hdvd; omega
      have hker_card : Nat.card normP.ker = 4 := by
        have hmul := normP.ker.index_mul_card
        rw [Subgroup.index_ker, hrange_card2, hP_card] at hmul; omega
      let W : Subgroup G := normP.ker.map P.subtype
      have hW_card : Nat.card W = 4 :=
        (Subgroup.card_map_of_injective P.subtype_injective).trans hker_card
      have hW_le_P : W ≤ P := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hz_not_W : z ∉ W := by
        rintro ⟨x, hx_ker, hxz⟩
        have hx_eq : x = ⟨z, hzP⟩ := Subtype.ext hxz
        have hker1 : normP ⟨z, hzP⟩ = 1 := hx_eq ▸ MonoidHom.mem_ker.mp hx_ker
        exact hz_ne1 (hnorm_z.symm.trans (congrArg Subtype.val hker1))
      have hc_conj_W : ∀ w ∈ W, c * w * c⁻¹ ∈ W := by
        rintro _ ⟨x, hx_ker, rfl⟩
        let cx : P := ⟨c * x.1 * c⁻¹, hP_norm.conj_mem x.1 x.2 c⟩
        let c2x : P := ⟨c ^ 2 * x.1 * (c ^ 2)⁻¹, hP_norm.conj_mem x.1 x.2 (c ^ 2)⟩
        refine ⟨cx, MonoidHom.mem_ker.mpr (Subtype.ext ?_), rfl⟩
        have hc3x : c ^ 2 * (c * x.1 * c⁻¹) * (c ^ 2)⁻¹ = x.1 := by
          calc c ^ 2 * (c * x.1 * c⁻¹) * (c ^ 2)⁻¹
              = (c * c * c) * x.1 * (c * c * c)⁻¹ := by simp only [sq]; group
            _ = x.1 := by rw [hc3_mul]; group
        have hcx_conj : c * (c * x.1 * c⁻¹) * c⁻¹ = c2x.1 := by simp [c2x, sq]; group
        change cx.1 * (c * cx.1 * c⁻¹) * (c ^ 2 * cx.1 * (c ^ 2)⁻¹) = 1
        rw [hcx_conj, hc3x]
        have hcomm_x : cx.1 * c2x.1 * x.1 = x.1 * cx.1 * c2x.1 :=
          congrArg Subtype.val (show cx * c2x * x = x * cx * c2x by
            rw [mul_comm' (cx * c2x) x, mul_assoc])
        exact hcomm_x.trans (congrArg Subtype.val (MonoidHom.mem_ker.mp hx_ker))
      have hc_mem_normW : c ∈ Subgroup.normalizer (W : Set G) := by
        rw [Subgroup.mem_normalizer_iff]
        refine fun w ↦ ⟨hc_conj_W w, fun hw ↦ ?_⟩
        have h2 := hc_conj_W _ (hc_conj_W _ hw)
        have heq : c * (c * (c * w * c⁻¹) * c⁻¹) * c⁻¹ = w := by
          calc c * (c * (c * w * c⁻¹) * c⁻¹) * c⁻¹
              = (c * c * c) * w * (c * c * c)⁻¹ := by group
            _ = w := by rw [hc3_mul]; group
        rwa [heq] at h2
      have hzpow_le_normW : Subgroup.zpowers c ≤ Subgroup.normalizer (W : Set G) :=
        Subgroup.zpowers_le.mpr hc_mem_normW
      let H : Subgroup G := W ⊔ Subgroup.zpowers c
      have hdisj_Wc : W ⊓ Subgroup.zpowers c = ⊥ :=
        inf_eq_bot_of_coprime _ _ (by rw [hW_card, Nat.card_zpowers, hc_ord]; decide)
      obtain ⟨hH_mem, hH_card_fn⟩ := mem_sup_and_natCard_of_le_normalizer W _ hzpow_le_normW
      have hH_card : Nat.card H = 12 := by
        rw [hH_card_fn hdisj_Wc, hW_card, Nat.card_zpowers, hc_ord]
      have hdisj_Pc : P ⊓ Subgroup.zpowers c = ⊥ :=
        inf_eq_bot_of_coprime _ _ (by rw [hP_card, Nat.card_zpowers, hc_ord]; decide)
      have hHK_disj : H ⊓ K = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro g ⟨hgH, hgK⟩
        rcases (hK_mem_iff g).mp hgK with rfl | hgz
        · rfl
        · exfalso
          obtain ⟨w, hwW, u, hu_c, hzwu⟩ := hH_mem z (hgz ▸ hgH)
          have hu_eq : u = w⁻¹ * z := eq_inv_mul_of_mul_eq hzwu.symm
          have hu_mem : u ∈ P ⊓ Subgroup.zpowers c :=
            ⟨hu_eq ▸ P.mul_mem (P.inv_mem (hW_le_P hwW)) hzP, hu_c⟩
          rw [hdisj_Pc, Subgroup.mem_bot] at hu_mem
          rw [hu_mem, mul_one] at hzwu
          exact hz_not_W (hzwu ▸ hwW)
      have hHK_comm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h := fun h _ k hk ↦ by
        rcases (hK_mem_iff k).mp hk with rfl | hkz
        · simp
        · rw [hkz]; exact Subgroup.mem_center_iff.mp hz_center h
      let eG := mulEquivProdOfCentralizing H K hHK_comm hHK_disj (by rw [hH_card, hK2, hcard])
      let πH : H →* alternatingGroup (Fin 4) := π.comp H.subtype
      have hπH_inj : Function.Injective πH := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        intro h hh
        have hmem : h.1 ∈ H ⊓ K := ⟨h.2, hπ_ker ▸ MonoidHom.mem_ker.mp hh⟩
        rw [hHK_disj, Subgroup.mem_bot] at hmem
        exact Subtype.ext hmem
      have : Fintype H := Fintype.ofFinite H
      let eH : H ≃* alternatingGroup (Fin 4) := MulEquiv.ofBijective πH
        ((Fintype.bijective_iff_injective_and_card πH).mpr ⟨hπH_inj, by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hH_card, halt_card]⟩)
      let z' : K := ⟨z, z₀.2⟩
      have hz'_top : ∀ x : K, x ∈ Subgroup.zpowers z' := fun ⟨x, hx⟩ ↦ by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hK_zpow.symm ▸ hx)
        exact ⟨m, Subtype.ext rfl⟩
      let eK : K ≃* Multiplicative (ZMod 2) := (zmodMulEquivOfGenerator hz'_top hK2).symm
      exact Or.inr (Or.inl ⟨eG.trans (MulEquiv.prodCongr eH eK)⟩)
    · rcases nonempty_mulEquiv_of_natCard_eq_eight hP_card hP_comm with hD | hQ
      · exfalso
        obtain ⟨eD⟩ := hD
        obtain ⟨d₀, hd₀_sq⟩ := dihedral4_exists_sq_ne_one
        let x₀ : P := eD.symm d₀
        have hx₀_sq : x₀ ^ 2 ≠ 1 := fun h1 ↦
          hd₀_sq (by rw [← eD.apply_symm_apply d₀, ← map_pow, h1, map_one])
        let y₀ : P := ⟨c * x₀.1 * c⁻¹, hP_norm.conj_mem x₀.1 x₀.2 c⟩
        have hy₀_sq : y₀ ^ 2 ≠ 1 := fun h1 ↦ hx₀_sq <| Subtype.ext <| by
          have h2 : c * (x₀.1 ^ 2) * c⁻¹ = 1 := by
            calc c * (x₀.1 ^ 2) * c⁻¹ = (c * x₀.1 * c⁻¹) ^ 2 := by simp [sq]
              _ = 1 := congrArg Subtype.val h1
          calc x₀.1 ^ 2 = c⁻¹ * (c * (x₀.1 ^ 2) * c⁻¹) * c := by group
            _ = 1 := by rw [h2]; group
        have hxy_cases : y₀ = x₀ ∨ y₀ = x₀⁻¹ := by
          rcases dihedral4_sq_ne_one_eq_or_inv (eD x₀) (eD y₀)
            (fun h ↦ hx₀_sq (eD.injective (by rw [map_pow, h, map_one])))
            (fun h ↦ hy₀_sq (eD.injective (by rw [map_pow, h, map_one]))) with h | h
          · exact Or.inl (eD.injective h)
          · exact Or.inr (eD.injective (h.trans (map_inv eD x₀).symm))
        rcases hxy_cases with hyx | hyx_inv
        · have hfix : π c * π x₀.1 * (π c)⁻¹ = π x₀.1 := by
            have hy_val : c * x₀.1 * c⁻¹ = x₀.1 := congrArg Subtype.val hyx
            simpa [map_mul, map_inv] using congrArg π hy_val
          have hπx1 : π x₀.1 = 1 := alt4_fixed_of_sq_eq_one (π c) (π x₀.1)
            hπc_pow hπc_ne1 (hV₄_sq (π x₀.1) x₀.2) hfix
          rcases (hK_mem_iff x₀.1).mp (hπ_ker ▸ MonoidHom.mem_ker.mpr hπx1) with h1 | hxz
          · exact hx₀_sq (Subtype.ext (by simp [h1]))
          · exact hx₀_sq (Subtype.ext (by simp [hxz, hz_sq]))
        · have hconj_inv : c * x₀.1 * c⁻¹ = x₀.1⁻¹ := congrArg Subtype.val hyx_inv
          have hconj2 : c * x₀.1⁻¹ * c⁻¹ = x₀.1 := by
            calc c * x₀.1⁻¹ * c⁻¹ = (c * x₀.1 * c⁻¹)⁻¹ := by group
              _ = x₀.1 := by rw [hconj_inv, inv_inv]
          have hc3x : (c * c * c) * x₀.1 * (c * c * c)⁻¹ = x₀.1⁻¹ := by
            calc (c * c * c) * x₀.1 * (c * c * c)⁻¹
                = c * (c * (c * x₀.1 * c⁻¹) * c⁻¹) * c⁻¹ := by group
              _ = c * (c * x₀.1⁻¹ * c⁻¹) * c⁻¹ := by rw [hconj_inv]
              _ = c * x₀.1 * c⁻¹ := by rw [hconj2]
              _ = x₀.1⁻¹ := hconj_inv
          rw [hc3_mul] at hc3x; simp only [one_mul, inv_one, mul_one] at hc3x
          exact hx₀_sq (Subtype.ext (by change x₀.1 ^ 2 = 1; rw [sq]; nth_rw 2 [hc3x]; group))
      · obtain ⟨eQ₀⟩ := hQ
        let eQ : QuaternionGroup 2 ≃* P := eQ₀.symm
        obtain ⟨ha2_ne1, ha2_sq, ha2_comm⟩ := q8_a2_props
        have heQ_a2 : eQ (.a 2) = ⟨z, hzP⟩ := by
          have hq_sq : (eQ.symm ⟨z, hzP⟩) ^ 2 = 1 := by
            rw [← map_pow]; exact (map_eq_one_iff eQ.symm eQ.symm.injective).mpr (Subtype.ext hz_sq)
          rcases q8_sq_eq_one_cases (eQ.symm ⟨z, hzP⟩) hq_sq with h1 | ha2
          · exfalso; exact hz_ne1 (congrArg Subtype.val
              (eQ.symm.injective (h1.trans (map_one eQ.symm).symm)))
          · exact (congrArg eQ ha2).symm.trans (eQ.apply_symm_apply ⟨z, hzP⟩)
        let x₀ : P := eQ (.a 1)
        let y₀ : P := ⟨c * x₀.1 * c⁻¹, hP_norm.conj_mem x₀.1 x₀.2 c⟩
        let w₀ : P := ⟨c * y₀.1 * c⁻¹, hP_norm.conj_mem y₀.1 y₀.2 c⟩
        let v : QuaternionGroup 2 := eQ.symm y₀
        let w : QuaternionGroup 2 := eQ.symm w₀
        have hx₀_not_K : x₀.1 ∉ K := fun hxK ↦ by
          have hx_sq_P : x₀ ^ 2 = ⟨z, hzP⟩ := by
            change (eQ (.a 1)) ^ 2 = ⟨z, hzP⟩; rw [← map_pow, q8_a1_sq, heQ_a2]
          have hx_sq_z : x₀.1 ^ 2 = z := congrArg Subtype.val hx_sq_P
          rcases (hK_mem_iff x₀.1).mp hxK with h1 | hxz
          · exact hz_ne1 (by simpa [h1] using hx_sq_z.symm)
          · exact hz_ne1 (by simpa [hxz, hz_sq] using hx_sq_z.symm)
        have hπx_ne1 : π x₀.1 ≠ 1 := fun h1 ↦ hx₀_not_K (hπ_ker ▸ MonoidHom.mem_ker.mpr h1)
        have hπy_ne_πx : π y₀.1 ≠ π x₀.1 := fun heq ↦ hπx_ne1 <|
          alt4_fixed_of_sq_eq_one (π c) (π x₀.1) hπc_pow hπc_ne1 (hV₄_sq (π x₀.1) x₀.2)
            (by simpa [y₀, map_mul, map_inv] using heq)
        have hv_ne1 : v ≠ 1 := fun h1 ↦ hx₀_not_K <| by
          have hy1 : y₀.1 = 1 := congrArg Subtype.val ((eQ.apply_symm_apply y₀).symm.trans
            (by rw [show eQ.symm y₀ = 1 from h1, map_one]))
          have hx1 : x₀.1 = 1 := by
            calc x₀.1 = c⁻¹ * y₀.1 * c := by simp [y₀]; group
              _ = 1 := by rw [hy1]; group
          rw [hx1]; exact K.one_mem
        have hv_ne_a2 : v ≠ .a 2 := fun ha2 ↦ hx₀_not_K <| by
          have hyz : y₀.1 = z := congrArg Subtype.val ((eQ.apply_symm_apply y₀).symm.trans
            (by rw [show eQ.symm y₀ = .a 2 from ha2, heQ_a2]))
          have hxz : x₀.1 = z := by
            calc x₀.1 = c⁻¹ * y₀.1 * c := by simp [y₀]; group
              _ = c⁻¹ * z * c := by rw [hyz]
              _ = z := by rw [Subgroup.mem_center_iff.mp hz_center c⁻¹]; group
          rw [hxz]; exact z₀.2
        have hv_ne_a1 : v ≠ .a 1 := fun ha1 ↦ hπy_ne_πx <| by
          have hyx : y₀ = x₀ := (eQ.apply_symm_apply y₀).symm.trans (congrArg eQ ha1)
          exact congrArg π (congrArg Subtype.val hyx)
        have hv_ne_a3 : v ≠ .a 3 := fun ha3 ↦ hπy_ne_πx <| by
          have hy_eq : y₀ = x₀ * ⟨z, hzP⟩ := (eQ.apply_symm_apply y₀).symm.trans
            (by rw [show eQ.symm y₀ = .a 3 from ha3, q8_a3_eq, map_mul, heQ_a2])
          have hπz : π z = 1 := MonoidHom.mem_ker.mp (hπ_ker.symm ▸ z₀.2)
          calc π y₀.1 = π (x₀.1 * z) := congrArg π (congrArg Subtype.val hy_eq)
            _ = π x₀.1 := by rw [map_mul, hπz, mul_one]
        have hnorm_q8 : (.a 1 : QuaternionGroup 2) * v * w = 1 ∨
            (.a 1 : QuaternionGroup 2) * v * w = .a 2 := by
          have hw_conj : w₀.1 = c ^ 2 * x₀.1 * (c ^ 2)⁻¹ := by simp [w₀, y₀, sq]; group
          have hmemK : x₀.1 * y₀.1 * w₀.1 ∈ K :=
            hw_conj ▸ hnorm_in_K x₀.1 x₀.2
          have himg : eQ ((.a 1 : QuaternionGroup 2) * v * w) = x₀ * y₀ * w₀ := by
            change eQ (.a 1 * eQ.symm y₀ * eQ.symm w₀) = x₀ * y₀ * w₀
            rw [map_mul, map_mul, eQ.apply_symm_apply, eQ.apply_symm_apply]
          have himg_val : (eQ ((.a 1 : QuaternionGroup 2) * v * w)).1 = x₀.1 * y₀.1 * w₀.1 :=
            congrArg Subtype.val himg
          rcases (hK_mem_iff (x₀.1 * y₀.1 * w₀.1)).mp hmemK with h1 | hxz
          · exact Or.inl (eQ.injective (Subtype.ext
              (himg_val.trans (h1.trans (congrArg Subtype.val (map_one eQ)).symm))))
          · exact Or.inr (eQ.injective (Subtype.ext
              (himg_val.trans (hxz.trans (congrArg Subtype.val heQ_a2).symm))))
        obtain ⟨i₀, j₀, hchoice, hi₀4, hi₀2, hj₀_sq, hj₀i₀, hj₀_pow⟩ :=
          q8_gen_cases v w hv_ne1 hv_ne_a2 hv_ne_a1 hv_ne_a3 hnorm_q8
        let i₁ : G := (eQ i₀).1
        let j₁ : G := (eQ j₀).1
        have hi₁4 : i₁ ^ 4 = 1 := by
          change ((eQ i₀) ^ 4).1 = 1; rw [← map_pow, hi₀4, map_one]; rfl
        have hi₁2_ne1 : i₁ ^ 2 ≠ 1 := by
          change ((eQ i₀) ^ 2).1 ≠ 1
          rw [← map_pow, hi₀2, heQ_a2]; exact hz_ne1
        have hi₁_ord : orderOf i₁ = 4 := by
          have hdvd : orderOf i₁ ∣ 4 := orderOf_dvd_of_pow_eq_one hi₁4
          have hpos : 0 < orderOf i₁ := orderOf_pos i₁
          have hle : orderOf i₁ ≤ 4 := Nat.le_of_dvd (by decide) hdvd
          have hne1 : orderOf i₁ ≠ 1 := fun h ↦ hi₁2_ne1 (by rw [orderOf_eq_one_iff.mp h]; simp)
          have hne2 : orderOf i₁ ≠ 2 := fun h ↦ hi₁2_ne1 (by rw [← h, pow_orderOf_eq_one])
          interval_cases orderOf i₁ <;> omega
        have hj₁_sq : j₁ ^ 2 = i₁ ^ 2 := by
          simpa [i₁, j₁, Subgroup.coe_pow] using congrArg Subtype.val (congrArg eQ hj₀_sq)
        have hj₁i₁ : j₁ * i₁ * j₁⁻¹ = i₁⁻¹ := by
          simpa [i₁, j₁, map_mul, map_inv] using congrArg Subtype.val (congrArg eQ hj₀i₀)
        have hj₁_notMem : j₁ ∉ Subgroup.zpowers i₁ := fun hmem ↦ by
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
          have hk_mod : i₁ ^ k = i₁ ^ (k : ZMod 4).val := by
            rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hi₁_ord, ← ZMod.intCast_eq_intCast_iff]
            simp
          have hpow_i : i₁ ^ (k : ZMod 4).val = (eQ (i₀ ^ (k : ZMod 4).val)).1 := by
            change ((eQ i₀) ^ (k : ZMod 4).val).1 = (eQ (i₀ ^ (k : ZMod 4).val)).1
            rw [map_pow]
          have heq_P : eQ j₀ = eQ (i₀ ^ (k : ZMod 4).val) :=
            Subtype.ext ((hk.symm.trans hk_mod).trans hpow_i)
          exact hj₀_pow ⟨(k : ZMod 4).val, ZMod.val_lt _⟩ (eQ.injective heq_P)
        have hconj_pair : c * i₁ * c⁻¹ = j₁ ∧ c * j₁ * c⁻¹ = i₁ * j₁ := by
          change c * (eQ i₀).1 * c⁻¹ = (eQ j₀).1 ∧ c * (eQ j₀).1 * c⁻¹ = (eQ i₀).1 * (eQ j₀).1
          rcases hchoice with ⟨rfl, rfl, hw_eq⟩ | ⟨rfl, rfl, hw_eq⟩
          · have hy_eq : eQ v = y₀ := eQ.apply_symm_apply y₀
            refine ⟨by rw [hy_eq], ?_⟩
            have hw_P : w₀ = eQ (.a 1 * v) :=
              (eQ.apply_symm_apply w₀).symm.trans (congrArg eQ hw_eq)
            calc c * (eQ v).1 * c⁻¹ = w₀.1 := by rw [hy_eq]
              _ = (eQ (.a 1 * v)).1 := congrArg Subtype.val hw_P
              _ = (eQ (.a 1)).1 * (eQ v).1 := by rw [map_mul]; rfl
          · have hi_z : (eQ (.a 2 * .a 1)).1 = z * x₀.1 := by
              rw [map_mul, heQ_a2]; rfl
            have hj_z : (eQ (.a 2 * v)).1 = z * y₀.1 := by
              rw [map_mul, heQ_a2, eQ.apply_symm_apply]; rfl
            have hcz_comm : c * z = z * c := Subgroup.mem_center_iff.mp hz_center c
            refine ⟨?_, ?_⟩
            · rw [hi_z, hj_z]
              calc c * (z * x₀.1) * c⁻¹ = (c * z) * x₀.1 * c⁻¹ := by group
                _ = z * (c * x₀.1 * c⁻¹) := by rw [hcz_comm]; group
            · have hw_z : z * w₀.1 = (eQ ((.a 2 * .a 1) * (.a 2 * v))).1 := by
                have h1 : eQ (.a 2 * w) = ⟨z * w₀.1, P.mul_mem hzP w₀.2⟩ := by
                  rw [map_mul, heQ_a2, eQ.apply_symm_apply]; rfl
                exact (congrArg Subtype.val h1).symm.trans
                  (congrArg Subtype.val (congrArg eQ hw_eq))
              calc c * (eQ (.a 2 * v)).1 * c⁻¹ = (c * z) * y₀.1 * c⁻¹ := by rw [hj_z]; group
                _ = z * w₀.1 := by rw [hcz_comm]; simp [w₀]; group
                _ = (eQ (.a 2 * .a 1)).1 * (eQ (.a 2 * v)).1 := by rw [hw_z, map_mul]; rfl
        exact Or.inr (Or.inr ⟨mulEquivSl2ZMod3OfQ8Action hcard hi₁_ord hj₁_sq hj₁i₁ hj₁_notMem
          hc_ord hconj_pair.1 hconj_pair.2⟩)

end Papers.arxiv_2310_19370
