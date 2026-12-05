module

public import Papers.arxiv_2311_09666.OrderFourMaps
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Complement

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gyurki, Sona Pavlikova, Jozef Siran,
   "Orientably-regular embeddings of complete multigraphs", arXiv:2311.09666,
   https://arxiv.org/abs/2311.09666, DOI: https://doi.org/10.1016/j.jctb.2024.11.004. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Section 7 Symmetries for $K_4^{(t)}$ ($q = 4$): Reflexibility, Duality, Wilson Orbits, Cayley

This module formalizes the Section 7 symmetry properties for orientably-regular embeddings of
$K_4^{(t)}$ in Gyürki–Pavlíková–Širáň (`arXiv:2311.09666`), building on
`Papers.arxiv_2311_09666.OrderFourMaps`:

- **Reflexibility (Proposition 4)**: `isReflexible_orderFourMap`.
- **Self-duality (Proposition 5(ii))**: `isSelfDual_orderFourMap_iff`.
- **Wilson operator / rotational powers (Proposition 6)**: `isAdmissibleOrderFourB_swap`,
  `rotPower_orderFourMap_caseA_iso`, `rotPower_orderFourMap_caseB_iso`, and
  `wilsonOrbit_card_four`.
- **Cayley and balanced Cayley maps (Section 7)**: `isBalancedCayleyMap_orderFourMap_caseA` and
  `not_isCayleyMap_orderFourMap_caseB`.
-/

public section

namespace Papers.arxiv_2311_09666

open PaperLib TauCeti
open scoped PaperLib.RibbonGraph
open scoped commutatorElement

private lemma zmod_ne_zero_of_pos_lt {t k : ℕ} (hk0 : 0 < k) (hkt : k < t) :
    (k : ZMod t) ≠ 0 := fun h ↦
  absurd (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k t).mp h)) (not_le.mpr hkt)

/-! ### 3. Section 7 Properties for $q = 4$: Reflexibility, Self-Duality, Wilson Orbits, Cayley -/

section SectionSevenOrderFour

private lemma orderFour_mulAut_of_gens {t : ℕ} {a e : ℤ}
    (x' y' : PresentedGroup (orderFourRelators t a e))
    (hx3 : x' ^ 3 = y' ^ (3 * a)) (hy3t : y' ^ (3 * t) = 1) (hxy2 : (x' * y') ^ 2 = 1)
    (hcomm : Commute x' (y' ^ 3)) (hrc : rcomm (x' * y') (y' * x') = y' ^ (3 * e))
    (hinv : ∀ i : Fin 2, orderFourLift x' y' hx3 hy3t hxy2 hcomm hrc
      (orderFourLift x' y' hx3 hy3t hxy2 hcomm hrc (PresentedGroup.of i)) = PresentedGroup.of i) :
    ∃ φ : MulAut (PresentedGroup (orderFourRelators t a e)),
      φ (PresentedGroup.of 0) = x' ∧ φ (PresentedGroup.of 1) = y' := by
  let φHom := orderFourLift x' y' hx3 hy3t hxy2 hcomm hrc
  have hφ_comp : φHom.comp φHom = MonoidHom.id _ := PresentedGroup.ext fun i ↦ hinv i
  exact ⟨{ toFun := φHom, invFun := φHom,
           left_inv := fun g ↦ DFunLike.congr_fun hφ_comp g,
           right_inv := fun g ↦ DFunLike.congr_fun hφ_comp g, map_mul' := map_mul φHom },
    orderFourLift_of_zero .., orderFourLift_of_one ..⟩

private lemma autMulEquiv_orderFourMap_gens (t : ℕ) (a e : ℤ)
    [Fintype (PresentedGroup (orderFourRelators t a e))]
    [DecidableEq (PresentedGroup (orderFourRelators t a e))] :
    let G := PresentedGroup (orderFourRelators t a e)
    let M := RibbonGraph.cayleyMap (PresentedGroup.of 1 : G)
      (PresentedGroup.of 0 * PresentedGroup.of 1)
      (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e)
    let hM := RibbonGraph.isRegular_cayleyMap (PresentedGroup.of 1 : G)
      (PresentedGroup.of 0 * PresentedGroup.of 1)
      (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
    let eG := RibbonGraph.autMulEquivCayleyMap (PresentedGroup.of 1 : G)
      (PresentedGroup.of 0 * PresentedGroup.of 1)
      (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
    eG (M.faceGen hM (1 : G)) = PresentedGroup.of 0 ∧
      eG (M.vertexGen hM (1 : G)) = PresentedGroup.of 1 :=
  ⟨by rw [RibbonGraph.autMulEquivCayleyMap_faceGen, mul_inv_cancel_right],
   RibbonGraph.autMulEquivCayleyMap_vertexGen ..⟩

/-- **Proposition 4 ($q = 4$)**: every orientably-regular embedding of
$K_4^{(t)}$ ($t \ge 1$) is reflexible. -/
theorem isReflexible_orderFourMap {t : ℕ} {a e : ℤ} (hadm : IsAdmissibleOrderFour t a e) :
    (orderFourMap hadm).IsReflexible := by
  let _ : Finite (PresentedGroup (orderFourRelators t a e)) := orderFour_finite hadm.one_le a e
  let _ : Fintype (PresentedGroup (orderFourRelators t a e)) := Fintype.ofFinite _
  let _ : DecidableEq (PresentedGroup (orderFourRelators t a e)) := Classical.decEq _
  rw [(orderFourMap_iso_cayley hadm).isReflexible_iff]
  let G := PresentedGroup (orderFourRelators t a e)
  let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1
  have hxy2 : (x * y) ^ 2 = 1 := orderFour_rel_xy_sq t a e
  have hxy_inv : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (by simpa [sq] using hxy2)
  have hyx2 : (y * x) ^ 2 = 1 := by
    rw [show y * x = y * (x * y) * y⁻¹ by group, conj_pow, hxy2]; group
  have hyx_inv : (y * x)⁻¹ = y * x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hyx2)
  obtain ⟨φ, hφx, hφy⟩ := orderFour_mulAut_of_gens x⁻¹ y⁻¹
    (by rw [inv_pow, inv_zpow, orderFour_rel_cube t a e])
    (by rw [inv_pow, orderFour_rel_y_pow t a e, inv_one]) (by rw [← mul_inv_rev, hyx_inv, hyx2])
    (by rw [inv_pow]; exact (orderFour_rel_comm_y3 t a e).inv_left.inv_right)
    (by rw [← mul_inv_rev, ← mul_inv_rev, hyx_inv, hxy_inv, ← rcomm_inv,
      orderFour_rel_comm_xy_yx t a e, inv_zpow])
    (fun i ↦ by fin_cases i <;> simp [x, y, orderFourLift_of_zero, orderFourLift_of_one])
  let M := RibbonGraph.cayleyMap y (x * y) (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e)
  have hM := RibbonGraph.isRegular_cayleyMap _ _ (orderFour_xy_ne_one t a e)
    (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
  let eG := RibbonGraph.autMulEquivCayleyMap _ _ (orderFour_xy_ne_one t a e)
    (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
  obtain ⟨hxG, hyG⟩ := autMulEquiv_orderFourMap_gens t a e
  change M.IsReflexible; rw [M.isReflexible_iff_exists_mulAut_inv_pair hM (1 : G)]
  exact ⟨(eG.trans φ).trans eG.symm,
    by change eG.symm (φ (eG _)) = _; rw [hxG, hφx, map_inv, eG.symm_apply_eq.mpr hxG.symm],
    by change eG.symm (φ (eG _)) = _; rw [hyG, hφy, map_inv, eG.symm_apply_eq.mpr hyG.symm]⟩

private lemma selfDual_caseB_sq_iff {m : ℕ} (hm : 1 ≤ m) {a s : ℤ} (hs : s = 1 ∨ s = -1)
    (ha : (a : ZMod (4 * m)) = -1 + (s : ZMod (4 * m)) * m) :
    (a : ZMod (4 * m)) ^ 2 = 1 ↔ m % 4 = 2 := by
  have hdiff : (a : ZMod (4 * m)) ^ 2 - 1 = (((m : ℤ) * (m - 2 * s) : ℤ) : ZMod (4 * m)) := by
    rw [ha]; push_cast; rcases hs with rfl | rfl <;> ring
  rw [← sub_eq_zero, hdiff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [mul_comm (4 : ℤ) m, mul_dvd_mul_iff_left (by omega : (m : ℤ) ≠ 0)]
  refine ⟨fun ⟨q, hq⟩ ↦ by rcases hs with rfl | rfl <;> omega, fun h ↦ ?_⟩
  rcases hs with rfl | rfl; exacts [⟨((m : ℤ) - 2) / 4, by omega⟩, ⟨((m : ℤ) + 2) / 4, by omega⟩]

/-- **Proposition 5(ii) ($q = 4$)**: `orderFourMap hadm` is self-dual if and
only if either `a ≡ -1 (mod t)` (any `t ≥ 1`), or `4 ∣ t` and `a ≡ -1 + t/2 (mod t)`, or
`t % 16 = 8` and `a ≡ -1 ± t/4 (mod t)`. -/
theorem isSelfDual_orderFourMap_iff {t : ℕ} {a e : ℤ} (hadm : IsAdmissibleOrderFour t a e) :
    IsSelfDual (orderFourMap hadm) ↔
      (a : ZMod t) = -1 ∨ (4 ∣ t ∧ (a : ZMod t) = -1 + ((t / 2 : ℕ) : ZMod t)) ∨
      (t % 16 = 8 ∧ ((a : ZMod t) = -1 + ((t / 4 : ℕ) : ZMod t) ∨
        (a : ZMod t) = -1 - ((t / 4 : ℕ) : ZMod t))) := by
  let _ : Finite (PresentedGroup (orderFourRelators t a e)) := orderFour_finite hadm.one_le a e
  let _ : Fintype (PresentedGroup (orderFourRelators t a e)) := Fintype.ofFinite _
  let _ : DecidableEq (PresentedGroup (orderFourRelators t a e)) := Classical.decEq _
  rw [isSelfDual_iff_of_iso (orderFourMap_iso_cayley hadm)]
  let G := PresentedGroup (orderFourRelators t a e)
  let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1
  let M := RibbonGraph.cayleyMap y (x * y) (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e)
  change IsSelfDual M ↔ _
  have hM := RibbonGraph.isRegular_cayleyMap _ _ (orderFour_xy_ne_one t a e)
    (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
  let eG := RibbonGraph.autMulEquivCayleyMap _ _ (orderFour_xy_ne_one t a e)
    (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
  obtain ⟨hxG, hyG⟩ := autMulEquiv_orderFourMap_gens t a e
  have hswap_iff : IsSelfDual M ↔ ∃ φ : MulAut G, φ x = y ∧ φ y = x := by
    rw [isSelfDual_iff_exists_mulAut_swap hM (1 : G)]
    exact ⟨fun ⟨ψ, h1, h2⟩ ↦ ⟨(eG.symm.trans ψ).trans eG,
        by change eG (ψ (eG.symm x)) = y; rw [eG.symm_apply_eq.mpr hxG.symm, h1, hyG],
        by change eG (ψ (eG.symm y)) = x; rw [eG.symm_apply_eq.mpr hyG.symm, h2, hxG]⟩,
      fun ⟨φ, h1, h2⟩ ↦ ⟨(eG.trans φ).trans eG.symm,
        by change eG.symm (φ (eG _)) = _; rw [hxG, h1, eG.symm_apply_eq.mpr hyG.symm],
        by change eG.symm (φ (eG _)) = _; rw [hyG, h2, eG.symm_apply_eq.mpr hxG.symm]⟩⟩
  have hsq_iff : (a : ZMod t) ^ 2 = 1 ↔
      (a : ZMod t) = -1 ∨ (4 ∣ t ∧ (a : ZMod t) = -1 + ((t / 2 : ℕ) : ZMod t)) ∨
      (t % 16 = 8 ∧ ((a : ZMod t) = -1 + ((t / 4 : ℕ) : ZMod t) ∨
        (a : ZMod t) = -1 - ((t / 4 : ℕ) : ZMod t))) := by
    rcases hadm with ⟨ht, ha | ⟨⟨k, rfl⟩, ha⟩, _⟩ | ⟨ht, ⟨m, rfl⟩, ha | ha, _⟩
    · exact ⟨fun _ ↦ Or.inl ha, fun _ ↦ by rw [ha]; ring⟩
    · rw [show (k + k) / 2 = k by omega] at ha ⊢; have hk : 1 ≤ k := by omega
      have hsq : (a : ZMod (k + k)) ^ 2 = 1 ↔ 2 ∣ k := by
        rw [ha, show (-1 + ((k : ℕ) : ZMod (k + k))) ^ 2 =
          1 + ((k * k : ℕ) : ZMod (k + k)) - ((k + k : ℕ) : ZMod (k + k)) by push_cast; ring,
          ZMod.natCast_self, sub_zero, add_eq_left, ZMod.natCast_eq_zero_iff]
        exact ⟨fun ⟨q, hq⟩ ↦ (Nat.prime_two.dvd_mul.mp ⟨k * q, by linarith⟩).elim id id,
          fun ⟨r, hr⟩ ↦ by subst hr; exact ⟨r, by ring⟩⟩
      rw [hsq]; refine ⟨fun ⟨r, hr⟩ ↦ Or.inr (Or.inl ⟨⟨r, by omega⟩, ha⟩), ?_⟩
      rintro (hm1 | ⟨⟨r, hr⟩, _⟩ | ⟨h16, _⟩)
      · exact absurd (by linear_combination ha.symm.trans hm1)
          (zmod_ne_zero_of_pos_lt (t := k + k) (k := k) (by omega) (by omega))
      exacts [⟨r, by omega⟩, by omega]
    · rw [show 4 * m / 4 = m by omega] at ha ⊢; have hm : 1 ≤ m := by omega
      rw [selfDual_caseB_sq_iff hm (Or.inl rfl) (by simpa using ha)]
      refine ⟨fun hm2 ↦ Or.inr (Or.inr ⟨by omega, Or.inl ha⟩), ?_⟩
      rintro (hm1 | ⟨_, h2⟩ | ⟨h16, _⟩)
      · exact absurd (by linear_combination ha.symm.trans hm1)
          (zmod_ne_zero_of_pos_lt (t := 4 * m) (k := m) (by omega) (by omega))
      · rw [show 4 * m / 2 = 2 * m by omega] at h2
        exact absurd (by have := ha.symm.trans h2; push_cast at this ⊢; linear_combination -this)
          (zmod_ne_zero_of_pos_lt (t := 4 * m) (k := m) (by omega) (by omega))
      · omega
    · rw [show 4 * m / 4 = m by omega] at ha ⊢; have hm : 1 ≤ m := by omega
      rw [selfDual_caseB_sq_iff hm (Or.inr rfl) (by simpa [sub_eq_add_neg] using ha)]
      refine ⟨fun hm2 ↦ Or.inr (Or.inr ⟨by omega, Or.inr ha⟩), ?_⟩
      rintro (hm1 | ⟨_, h2⟩ | ⟨h16, _⟩)
      · exact absurd (by linear_combination -(ha.symm.trans hm1))
          (zmod_ne_zero_of_pos_lt (t := 4 * m) (k := m) (by omega) (by omega))
      · rw [show 4 * m / 2 = 2 * m by omega] at h2
        exact absurd (by have := ha.symm.trans h2; push_cast at this ⊢; linear_combination -this)
          (zmod_ne_zero_of_pos_lt (t := 4 * m) (k := 3 * m) (by omega) (by omega))
      · omega
  rw [hswap_iff, ← hsq_iff]; constructor
  · rintro ⟨φ, hφx, hφy⟩
    have hy3 : y ^ 3 = y ^ (3 * (a * a)) := by
      calc y ^ 3 = φ (x ^ 3) := by rw [map_pow, hφx]
        _ = φ (y ^ (3 * a)) := by rw [orderFour_rel_cube t a e]
        _ = (x ^ 3) ^ a := by rw [map_zpow, hφy, zpow_mul]; rfl
        _ = y ^ (3 * (a * a)) := by rw [orderFour_rel_cube t a e, ← zpow_mul, mul_assoc]
    simpa [sq, eq_comm] using (orderFour_zpow_three_eq_iff hadm 1 (a * a)).mp (by simpa using hy3)
  · intro ha2
    have hx3 : x ^ 3 = y ^ (3 * a) := orderFour_rel_cube t a e
    have hy3t : y ^ (3 * t) = 1 := orderFour_rel_y_pow t a e
    have hyx2 : (y * x) ^ 2 = 1 := by
      rw [show y * x = y * (x * y) * y⁻¹ by group, conj_pow, orderFour_rel_xy_sq t a e]; group
    have hy3_eq : y ^ 3 = x ^ (3 * a) := by
      calc y ^ 3 = y ^ (3 * (1 : ℤ)) := by simp
        _ = y ^ (3 * (a * a)) := (orderFour_zpow_three_eq_iff hadm 1 (a * a)).mpr
            (by push_cast; rw [← sq, ha2])
        _ = (y ^ (3 * a)) ^ a := by rw [← zpow_mul, mul_assoc]
        _ = x ^ (3 * a) := by rw [← hx3, ← zpow_natCast x 3, ← zpow_mul]; rfl
    have hx3t : x ^ (3 * t) = 1 := by
      rw [pow_mul, hx3, ← zpow_natCast _ t, ← zpow_mul,
        show 3 * a * (t : ℤ) = ((3 * t : ℕ) : ℤ) * a by push_cast; ring,
        zpow_mul, zpow_natCast, hy3t, one_zpow]
    have hae : (a : ZMod t) * e = -(e : ZMod t) := by
      have hprod : (a : ZMod t) * e = (e : ZMod t) := by
        rw [orderFour_e_eq hadm]; linear_combination 2 * ha2
      have h2e := orderFour_two_mul_e hadm; rw [hprod]; linear_combination h2e
    have hrc_yx : rcomm (y * x) (x * y) = x ^ (3 * e) := by
      rw [← rcomm_inv, orderFour_rel_comm_xy_yx t a e, ← zpow_neg,
        show -(3 * e) = 3 * (-e) by ring,
        (orderFour_zpow_three_eq_iff hadm (-e) (a * e)).mpr (by push_cast; exact hae.symm),
        show 3 * (a * e) = (3 * a) * e by ring, zpow_mul, ← hx3, ← zpow_natCast x 3, ← zpow_mul]
      rfl
    exact orderFour_mulAut_of_gens y x hy3_eq hx3t hyx2
      (by rw [hx3]; exact Commute.zpow_right (Commute.refl y) (3 * a)) hrc_yx
      (fun i ↦ by fin_cases i <;> simp [x, y, orderFourLift_of_zero, orderFourLift_of_one])

private lemma orderFour_zy_inv_cube_eq {t : ℕ} {a e : ℤ} (j : ℕ) :
    ((PresentedGroup.of 0 * PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) *
      (PresentedGroup.of 1 ^ j)⁻¹) ^ 3 =
      (PresentedGroup.of 0 * PresentedGroup.of 1) *
        (PresentedGroup.of 1 ^ (-(j : ℤ)) * (PresentedGroup.of 0 * PresentedGroup.of 1) *
          (PresentedGroup.of 1 ^ (-(j : ℤ)))⁻¹) *
        (PresentedGroup.of 1 ^ (-2 * (j : ℤ)) * (PresentedGroup.of 0 * PresentedGroup.of 1) *
          (PresentedGroup.of 1 ^ (-2 * (j : ℤ)))⁻¹) *
        PresentedGroup.of 1 ^ (-3 * (j : ℤ)) := by
  set y : PresentedGroup (orderFourRelators t a e) := PresentedGroup.of 1
  rw [pow_succ, sq, ← zpow_natCast y j]
  have h1 : y ^ (-2 * (j : ℤ)) = (y ^ (j : ℤ))⁻¹ * (y ^ (j : ℤ))⁻¹ := by
    rw [show -2 * (j : ℤ) = -(j : ℤ) + -(j : ℤ) by ring, zpow_add, zpow_neg]
  have h2 : y ^ (-3 * (j : ℤ)) = (y ^ (j : ℤ))⁻¹ * (y ^ (j : ℤ))⁻¹ * (y ^ (j : ℤ))⁻¹ := by
    rw [show -3 * (j : ℤ) = -(j : ℤ) + -(j : ℤ) + -(j : ℤ) by ring, zpow_add, zpow_add, zpow_neg]
  rw [zpow_neg, h1, h2]; group

private lemma orderFour_rotPower_step {t : ℕ} {a e : ℤ} (hadm : IsAdmissibleOrderFour t a e)
    {j : ℕ} (hj : Nat.Coprime j (3 * t)) :
    let G := PresentedGroup (orderFourRelators t a e)
    let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1; let z : G := x * y
    let y' : G := y ^ j; let x' : G := z * y'⁻¹
    (x' ^ 3 = if j % 3 = 1 then y ^ (3 * (a + 1 - j)) else y ^ (3 * (a + 1 + e - j))) ∧
      rcomm (x' * y') (y' * x') = y' ^ (3 * e) := by
  intro G x y z y' x'
  have hz_inv : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using orderFour_rel_xy_sq t a e)
  have hconj_inv : ∀ w : G, (w * z * w⁻¹)⁻¹ = w * z * w⁻¹ := fun w ↦ by
    have hh : (w * z * w⁻¹)⁻¹ = w * z⁻¹ * w⁻¹ := by group
    rw [hh, hz_inv]
  have hy3c : y ^ 3 ∈ Subgroup.center G :=
    orderFour_zpowers_y_cube_le_center t a e (Subgroup.mem_zpowers _)
  have hcm : ∀ m n : ℤ, m % 3 = n % 3 → y ^ m * z * (y ^ m)⁻¹ = y ^ n * z * (y ^ n)⁻¹ :=
    fun m n hmn ↦ by
      obtain ⟨q, hq⟩ : (3 : ℤ) ∣ m - n := ⟨(m - n) / 3, by omega⟩
      have hzc : Commute z (y ^ (3 * q)) := by
        rw [zpow_mul]; exact ((orderFour_rel_comm_y3 t a e).mul_left
          ((Commute.refl y).pow_right 3)).zpow_right q
      rw [show m = n + 3 * q by linarith, zpow_add, mul_inv_rev]
      calc y ^ n * y ^ (3 * q) * z * ((y ^ (3 * q))⁻¹ * (y ^ n)⁻¹)
          = y ^ n * (y ^ (3 * q) * z * (y ^ (3 * q))⁻¹) * (y ^ n)⁻¹ := by group
        _ = y ^ n * z * (y ^ n)⁻¹ := by rw [← hzc.eq]; group
  let z₀ : G := z; let z₁ : G := y * z * y⁻¹; let z₂ : G := y ^ (2 : ℤ) * z * (y ^ (2 : ℤ))⁻¹
  have hz_rc : rcomm z₀ z₁ = y ^ (3 * e) := by
    rw [show z₁ = y * x by simp [z₁, z, mul_assoc]]; exact orderFour_rel_comm_xy_yx t a e
  have hz_rc_c : y ^ (3 * e) ∈ Subgroup.center G := by
    rw [zpow_mul]; exact Subgroup.zpow_mem (Subgroup.center G) hy3c e
  have hz012 : z₀ * z₂ * z₁ = y ^ (3 * (a + 1)) := by
    have h1 := orderFour_zy_inv_cube_eq (t := t) (a := a) (e := e) 1
    change (z * (y ^ 1)⁻¹) ^ 3 = z * (y ^ (-(1 : ℤ)) * z * (y ^ (-(1 : ℤ)))⁻¹) *
      (y ^ (-2 * (1 : ℤ)) * z * (y ^ (-2 * (1 : ℤ)))⁻¹) * y ^ (-3 * (1 : ℤ)) at h1
    rw [show z * (y ^ 1)⁻¹ = x by simp [z], orderFour_rel_cube t a e, hcm (-1) 2 (by decide),
      show y ^ (-2 * (1 : ℤ)) * z * (y ^ (-2 * (1 : ℤ)))⁻¹ = z₁ by
        simpa [z₁] using hcm (-2 * 1) 1 (by decide)] at h1
    calc z₀ * z₂ * z₁ = (z₀ * z₂ * z₁ * y ^ (-3 * (1 : ℤ))) * y ^ (3 : ℤ) := by
            rw [mul_assoc (z₀ * z₂ * z₁), ← zpow_add]; simp
      _ = y ^ (3 * (a + 1)) := by rw [← h1, ← zpow_add]; congr 1; ring
  have hy3e_inv : (y ^ (3 * e))⁻¹ = y ^ (3 * e) := by
    rw [← zpow_neg, show -(3 * e) = 3 * (-e) by ring]
    exact (orderFour_zpow_three_eq_iff hadm (-e) e).mpr
      (by push_cast; linear_combination -(orderFour_two_mul_e hadm))
  have hz₁z₂ : z₁ * z₂ = z₂ * z₁ * y ^ (3 * e) := by
    have hconj : rcomm z₁ z₂ = y ^ (3 * e) := by
      have h := congrArg (MulAut.conj y).toMonoidHom hz_rc; rw [map_rcomm] at h
      have h12 : y * z₁ * y⁻¹ = z₂ := by simp only [z₁, z₂, zpow_two]; group
      have hce : y * y ^ (3 * e) * y⁻¹ = y ^ (3 * e) := by
        rw [Subgroup.mem_center_iff.mp hz_rc_c y]; group
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, show y * z₀ * y⁻¹ = z₁ from rfl,
        h12, hce] using h
    have h11 : z₁ * z₁ = 1 := by
      change (y * z * y⁻¹) * (y * z * y⁻¹) = 1
      nth_rw 2 [← hconj_inv y]; exact mul_inv_cancel _
    have h22 : z₂ * z₂ = 1 := by
      change (y ^ (2 : ℤ) * z * (y ^ (2 : ℤ))⁻¹) * (y ^ (2 : ℤ) * z * (y ^ (2 : ℤ))⁻¹) = 1
      nth_rw 2 [← hconj_inv (y ^ (2 : ℤ))]; exact mul_inv_cancel _
    rw [rcomm_def, show z₁⁻¹ = z₁ from hconj_inv y,
      show z₂⁻¹ = z₂ from hconj_inv (y ^ (2 : ℤ))] at hconj
    rw [← hconj]; calc z₁ * z₂ = (z₂ * z₂) * z₁ * z₂ := by rw [h22, one_mul]
      _ = z₂ * (z₁ * z₁) * z₂ * z₁ * z₂ := by rw [h11, mul_one]
      _ = z₂ * z₁ * (z₁ * z₂ * z₁ * z₂) := by group
  have hj3 : j % 3 = 1 ∨ j % 3 = 2 := by
    have hnd3 : ¬ 3 ∣ j := fun h3 ↦ by
      have hd := Nat.dvd_gcd h3 (dvd_mul_right 3 t); rw [hj.gcd_eq_one] at hd; omega
    omega
  refine ⟨?_, ?_⟩
  · change (z * (y ^ j)⁻¹) ^ 3 = _; rw [orderFour_zy_inv_cube_eq j]
    rcases hj3 with h1 | h2
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]
      change z₀ * (y ^ (-(j : ℤ)) * z * (y ^ (-(j : ℤ)))⁻¹) *
        (y ^ (-2 * (j : ℤ)) * z * (y ^ (-2 * (j : ℤ)))⁻¹) * y ^ (-3 * (j : ℤ)) = _
      rw [hcm (-(j : ℤ)) 2 (by omega), show y ^ (-2 * (j : ℤ)) * z * (y ^ (-2 * (j : ℤ)))⁻¹ = z₁ by
        simpa [z₁] using hcm (-2 * (j : ℤ)) 1 (by omega), hz012, ← zpow_add]; congr 1; ring
    · rw [ite_eq_right_iff.mpr (by omega)]
      change z₀ * (y ^ (-(j : ℤ)) * z * (y ^ (-(j : ℤ)))⁻¹) *
        (y ^ (-2 * (j : ℤ)) * z * (y ^ (-2 * (j : ℤ)))⁻¹) * y ^ (-3 * (j : ℤ)) = _
      rw [show y ^ (-(j : ℤ)) * z * (y ^ (-(j : ℤ)))⁻¹ = z₁ by
          simpa [z₁] using hcm (-(j : ℤ)) 1 (by omega), hcm (-2 * (j : ℤ)) 2 (by omega),
        mul_assoc z₀ z₁ z₂, hz₁z₂, ← mul_assoc z₀ (z₂ * z₁), ← mul_assoc z₀ z₂ z₁, hz012,
        mul_assoc (y ^ (3 * (a + 1))), ← zpow_add, ← zpow_add]; congr 1; ring
  · have hrc_val : rcomm (x' * y') (y' * x') = y ^ (3 * e) := by
      rw [show x' * y' = z₀ by simp [x', z₀],
        show y' * x' = y ^ (j : ℤ) * z * (y ^ (j : ℤ))⁻¹ by simp [x', y', zpow_natCast, mul_assoc]]
      rcases hj3 with h1 | h2
      · rw [show y ^ (j : ℤ) * z * (y ^ (j : ℤ))⁻¹ = z₁ by
          simpa [z₁] using hcm (j : ℤ) 1 (by omega)]; exact hz_rc
      · rw [show y ^ (j : ℤ) * z * (y ^ (j : ℤ))⁻¹ = z₂ from hcm (j : ℤ) 2 (by omega)]
        have hconj := congrArg (MulAut.conj (y ^ (2 : ℤ))).toMonoidHom hz_rc
        rw [map_rcomm] at hconj
        have h2' : y ^ (2 : ℤ) * z₁ * (y ^ (2 : ℤ))⁻¹ = z₀ := by
          rw [← show y ^ (3 : ℤ) * z * (y ^ (3 : ℤ))⁻¹ = z₀ by simpa [z₀] using hcm 3 0 (by decide)]
          dsimp only [z₁]; rw [show (3 : ℤ) = 2 + 1 by rfl, zpow_add, zpow_one]; group
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          show y ^ (2 : ℤ) * z₀ * (y ^ (2 : ℤ))⁻¹ = z₂ from rfl, h2',
          show y ^ (2 : ℤ) * y ^ (3 * e) * (y ^ (2 : ℤ))⁻¹ = y ^ (3 * e) by
            rw [Subgroup.mem_center_iff.mp hz_rc_c]; group] at hconj
        rw [← rcomm_inv, hconj, hy3e_inv]
    rw [hrc_val]
    have hje : (e : ZMod t) = (j : ZMod t) * e := by
      rcases hadm with ⟨_, _, he0⟩ | ⟨_, ⟨m, rfl⟩, _, heB⟩
      · rw [he0, mul_zero]
      · obtain ⟨r, rfl⟩ : Odd j := Nat.odd_iff.mpr <| by
          by_contra h
          have h2 : 2 ∣ Nat.gcd j (3 * (4 * m)) := Nat.dvd_gcd (by omega) ⟨6 * m, by ring⟩
          rw [hj.gcd_eq_one] at h2; omega
        rw [heB, show 4 * m / 2 = 2 * m by omega]
        have h0 : ((4 * m : ℕ) : ZMod (4 * m)) = 0 := ZMod.natCast_self _
        push_cast at h0 ⊢; linear_combination -(r : ZMod (4 * m)) * h0
    rw [(orderFour_zpow_three_eq_iff hadm e (j * e)).mpr (by push_cast; exact hje),
      show y' ^ (3 * e) = y ^ (3 * (j * e)) by
        simp only [y', ← zpow_natCast y j, ← zpow_mul]; congr 1; ring]

private lemma rotPower_orderFourMap_iso_of_param {t : ℕ} {a e a' e' : ℤ}
    (h₁ : IsAdmissibleOrderFour t a e) (h₂ : IsAdmissibleOrderFour t a' e')
    {j : ℕ} (hj : Nat.Coprime j (3 * t))
    (ha' : ((j : ZMod t) * a' : ZMod t) =
      if j % 3 = 1 then (a : ZMod t) + 1 - j else (a : ZMod t) + 1 + e - j)
    (he' : (e' : ZMod t) = e) :
    Nonempty ((rotPower (orderFourMap h₁) j).Iso (orderFourMap h₂)) := by
  classical
  let _ : Finite (PresentedGroup (orderFourRelators t a e)) := orderFour_finite h₁.one_le a e
  let _ : Fintype (PresentedGroup (orderFourRelators t a e)) := Fintype.ofFinite _
  let _ : Finite (PresentedGroup (orderFourRelators t a' e')) := orderFour_finite h₂.one_le a' e'
  let _ : Fintype (PresentedGroup (orderFourRelators t a' e')) := Fintype.ofFinite _
  set G₁ := PresentedGroup (orderFourRelators t a e)
  set G₂ := PresentedGroup (orderFourRelators t a' e')
  set y : G₁ := PresentedGroup.of 1; set z : G₁ := PresentedGroup.of 0 * PresentedGroup.of 1
  set y' : G₁ := y ^ j; set x' : G₁ := z * y'⁻¹
  have hy'_mul : ∀ w : ℤ, y' ^ (3 * w) = y ^ (3 * ((j : ℤ) * w)) := fun w ↦ by
    simp only [y', ← zpow_natCast y j, ← zpow_mul]; congr 1; ring
  obtain ⟨hx'3_raw, hrc'⟩ := orderFour_rotPower_step h₁ hj
  have hx'3 : x' ^ 3 = y' ^ (3 * a') := by
    rw [hx'3_raw, hy'_mul]; split_ifs at ha' ⊢ <;>
      exact (orderFour_zpow_three_eq_iff h₁ _ _).mpr (by push_cast; exact ha'.symm)
  have hcomm' : Commute x' (y' ^ 3) := Subgroup.mem_center_iff.mp (by
    rw [show y' ^ 3 = (y ^ 3) ^ j by simp only [y', ← pow_mul, mul_comm j]]
    exact pow_mem (orderFour_zpowers_y_cube_le_center t a e (Subgroup.mem_zpowers _)) j) x'
  have hrc'' : rcomm (x' * y') (y' * x') = y' ^ (3 * e') := by
    rw [hrc', hy'_mul, hy'_mul]
    exact (orderFour_zpow_three_eq_iff h₁ _ _).mpr (by push_cast; rw [he'])
  let Φ : G₂ →* G₁ := orderFourLift x' y' hx'3
    (by rw [show y' ^ (3 * t) = (y ^ (3 * t)) ^ j by simp only [y', ← pow_mul, mul_comm j],
      orderFour_rel_y_pow t a e, one_pow])
    (by simpa [x'] using orderFour_rel_xy_sq t a e) hcomm' hrc''
  have hΦy : Φ (PresentedGroup.of 1) = y' := orderFourLift_of_one ..
  have hΦz : Φ (PresentedGroup.of 0 * PresentedGroup.of 1) = z := by
    rw [map_mul, orderFourLift_of_zero, hΦy]; simp [x']
  have hj_ne : j ≠ 0 := fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hj; have := h₁.one_le; omega
  have hgen' : Subgroup.closure ({y', z} : Set G₁) = ⊤ := by
    have hzp : Subgroup.zpowers y' = Subgroup.zpowers y := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers y) j))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow' y hj_ne,
        (prop_q_eq_four_converse h₁).2, Nat.gcd_comm, hj.gcd_eq_one, Nat.div_one])
    rw [eq_top_iff, ← orderFour_closure_y_z_eq_top t a e, Subgroup.closure_le]
    rintro g (rfl | rfl)
    exacts [(Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert y' {z})))
      (hzp.symm ▸ Subgroup.mem_zpowers y),
      Subgroup.subset_closure (Set.mem_insert_of_mem y' (Set.mem_singleton z))]
  have hΦ_surj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen', Subgroup.closure_le]
    rintro g (rfl | rfl)
    exacts [⟨PresentedGroup.of 1, hΦy⟩, ⟨PresentedGroup.of 0 * PresentedGroup.of 1, hΦz⟩]
  let eIso : G₂ ≃* G₁ := MulEquiv.ofBijective Φ (hΦ_surj.bijective_of_nat_card_le
    (by rw [(prop_q_eq_four_converse h₁).1, (prop_q_eq_four_converse h₂).1]))
  let M₁ := RibbonGraph.cayleyMap y z (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e)
  have hM₁ := RibbonGraph.isRegular_cayleyMap _ _ (orderFour_xy_ne_one t a e)
    (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
  let eAut := RibbonGraph.autMulEquivCayleyMap _ _ (orderFour_xy_ne_one t a e)
    (orderFour_rel_xy_sq t a e) (orderFour_closure_y_z_eq_top t a e)
  have hgenM₁ : Subgroup.closure ({M₁.vertexGen hM₁ (1 : G₁) ^ j, M₁.edgeInv hM₁ (1 : G₁)} :
      Set M₁.Aut) = ⊤ := by
    have hyAut : eAut.symm.toMonoidHom y' = M₁.vertexGen hM₁ (1 : G₁) ^ j := by
      have h1 : eAut.symm y = M₁.vertexGen hM₁ (1 : G₁) :=
        eAut.symm_apply_eq.mpr (RibbonGraph.autMulEquivCayleyMap_vertexGen ..).symm
      change eAut.symm (y ^ j) = _; rw [map_pow, h1]
    have hm := congrArg (Subgroup.map eAut.symm.toMonoidHom) hgen'
    rwa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ eAut.symm.surjective, hyAut,
      show eAut.symm.toMonoidHom z = M₁.edgeInv hM₁ (1 : G₁) from
        eAut.symm_apply_eq.mpr (RibbonGraph.autMulEquivCayleyMap_edgeInv ..).symm] at hm
  obtain ⟨g₁⟩ := (cayleyMap_iso_iff (M₁.edgeInv_ne_one hM₁ (1 : G₁)) (M₁.edgeInv_sq hM₁ (1 : G₁))
    hgenM₁ (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e)).mpr
    ⟨eAut, by rw [map_pow, RibbonGraph.autMulEquivCayleyMap_vertexGen],
      RibbonGraph.autMulEquivCayleyMap_edgeInv ..⟩
  obtain ⟨g₂⟩ := (cayleyMap_iso_iff (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e) hgen'
    (orderFour_xy_ne_one t a' e') (orderFour_rel_xy_sq t a' e')).mpr
    ⟨eIso.symm, eIso.symm_apply_eq.mpr hΦy.symm, eIso.symm_apply_eq.mpr hΦz.symm⟩
  exact ⟨((((isoRotPower (orderFourMap_iso_cayley h₁) j).trans
    (rotPower_iso_cayleyMap hM₁ (1 : G₁) j)).trans g₁).trans g₂).trans
    (orderFourMap_iso_cayley h₂).symm⟩

/-- **Wilson operator on Case (A) $K_4^{(t)}$ maps (Proposition 6)**: every Case (A) map is fixed
up to isomorphism by every coprime rotational power `j` (`Nat.Coprime j (3 * t)`). -/
theorem rotPower_orderFourMap_caseA_iso {t : ℕ} {a e : ℤ} (hA : IsAdmissibleOrderFourA t a e)
    {j : ℕ} (hj : Nat.Coprime j (3 * t)) :
    Nonempty ((rotPower (orderFourMap (Or.inl hA)) j).Iso (orderFourMap (Or.inl hA))) := by
  refine rotPower_orderFourMap_iso_of_param (Or.inl hA) (Or.inl hA) hj ?_ rfl
  rcases hA with ⟨_, ha | ⟨⟨k, rfl⟩, ha⟩, he0⟩
  · rw [he0, ha]; split_ifs <;> ring
  · rw [he0, ha, show (k + k) / 2 = k by omega]
    obtain ⟨r, rfl⟩ : Odd j := Nat.odd_iff.mpr <| by
      by_contra h
      have h2 : 2 ∣ Nat.gcd j (3 * (k + k)) := Nat.dvd_gcd (by omega) ⟨3 * k, by ring⟩
      rw [hj.gcd_eq_one] at h2; omega
    have hk0 : ((k + k : ℕ) : ZMod (k + k)) = 0 := ZMod.natCast_self (k + k)
    split_ifs <;> (push_cast at hk0 ⊢; linear_combination (r : ZMod (k + k)) * hk0)

/-- Companion Case (B) admissibility: replacing `a` by `-a - 2` swaps `-1 + t/4` and `-1 - t/4`
modulo `t`, preserving `IsAdmissibleOrderFourB`. -/
theorem isAdmissibleOrderFourB_swap {t : ℕ} {a e : ℤ} (hB : IsAdmissibleOrderFourB t a e) :
    IsAdmissibleOrderFourB t (-a - 2) e := by
  refine ⟨hB.1, hB.2.1, ?_, hB.2.2.2⟩
  rcases hB.2.2.1 with h | h <;> [right; left] <;> (push_cast; rw [h]; ring)

/-- **Wilson operator on Case (B) $K_4^{(t)}$ maps (Proposition 6)**: for `Nat.Coprime j (3 * t)`,
the `j`-th rotational power of a Case (B) map with parameter `a` is isomorphic to the same map when
`j % 12 = 1 ∨ j % 12 = 11` and to the swapped Case (B) map (`a' = -a - 2`) when
`j % 12 = 5 ∨ j % 12 = 7`. -/
theorem rotPower_orderFourMap_caseB_iso {t : ℕ} {a e : ℤ} (hB : IsAdmissibleOrderFourB t a e)
    {j : ℕ} (hj : Nat.Coprime j (3 * t)) :
    Nonempty ((rotPower (orderFourMap (Or.inr hB)) j).Iso
      (if j % 12 = 1 ∨ j % 12 = 11 then orderFourMap (Or.inr hB)
        else orderFourMap (Or.inr (isAdmissibleOrderFourB_swap hB)))) := by
  obtain ⟨m, rfl⟩ := hB.2.1
  have hj12 : j % 12 = 1 ∨ j % 12 = 5 ∨ j % 12 = 7 ∨ j % 12 = 11 := by
    have hnd2 : ¬ 2 ∣ j := fun h2 ↦ by
      have hd := Nat.dvd_gcd h2 (by exact ⟨6 * m, by ring⟩ : 2 ∣ 3 * (4 * m))
      rw [hj.gcd_eq_one] at hd; omega
    have hnd3 : ¬ 3 ∣ j := fun h3 ↦ by
      have hd := Nat.dvd_gcd h3 (by exact ⟨4 * m, by ring⟩ : 3 ∣ 3 * (4 * m))
      rw [hj.gcd_eq_one] at hd; omega
    omega
  have hm0 : ((4 * m : ℕ) : ZMod (4 * m)) = 0 := ZMod.natCast_self (4 * m)
  have heB : (e : ZMod (4 * m)) = ((2 * m : ℕ) : ZMod (4 * m)) := by
    simpa [show 4 * m / 2 = 2 * m by omega] using hB.2.2.2
  have haB : (a : ZMod (4 * m)) = -1 + ((m : ℕ) : ZMod (4 * m)) ∨
      (a : ZMod (4 * m)) = -1 - ((m : ℕ) : ZMod (4 * m)) := by
    simpa [show 4 * m / 4 = m by omega] using hB.2.2.1
  have hmul_j : ((j : ℕ) : ZMod (4 * m)) = ((j % 12 : ℕ) : ZMod (4 * m)) +
      12 * ((j / 12 : ℕ) : ZMod (4 * m)) := by
    have hc := congrArg (Nat.cast (R := ZMod (4 * m))) (Nat.mod_add_div j 12).symm
    push_cast at hc ⊢; exact hc
  split_ifs with hfix
  · refine rotPower_orderFourMap_iso_of_param (Or.inr hB) (Or.inr hB) hj ?_ rfl
    rcases hfix with h1 | h11
    · rw [ite_eq_left_iff.mpr (by omega), hmul_j, h1]
      rcases haB with h | h <;> (rw [h]; push_cast at hm0 ⊢)
      exacts [by linear_combination 3 * ((j / 12 : ℕ) : ZMod (4 * m)) * hm0,
        by linear_combination -3 * ((j / 12 : ℕ) : ZMod (4 * m)) * hm0]
    · rw [ite_eq_right_iff.mpr (by omega), heB, hmul_j, h11]
      rcases haB with h | h <;> (rw [h]; push_cast at hm0 ⊢)
      exacts [by linear_combination (3 * ((j / 12 : ℕ) : ZMod (4 * m)) + 2) * hm0,
        by linear_combination -(3 * ((j / 12 : ℕ) : ZMod (4 * m)) + 3) * hm0]
  · refine rotPower_orderFourMap_iso_of_param (Or.inr hB)
      (Or.inr (isAdmissibleOrderFourB_swap hB)) hj ?_ rfl
    rcases (by omega : j % 12 = 5 ∨ j % 12 = 7) with h5 | h7
    · rw [ite_eq_right_iff.mpr (by omega), heB, hmul_j, h5]
      rcases haB with h | h <;> (push_cast at hm0 ⊢; rw [h])
      exacts [by linear_combination -(3 * ((j / 12 : ℕ) : ZMod (4 * m)) + 2) * hm0,
        by linear_combination (3 * ((j / 12 : ℕ) : ZMod (4 * m)) + 1) * hm0]
    · rw [ite_eq_left_iff.mpr (by omega), hmul_j, h7]
      rcases haB with h | h <;> (push_cast at hm0 ⊢; rw [h])
      exacts [by linear_combination -(3 * ((j / 12 : ℕ) : ZMod (4 * m)) + 2) * hm0,
        by linear_combination (3 * ((j / 12 : ℕ) : ZMod (4 * m)) + 2) * hm0]

/-- **Proposition 6 ($q = 4$)**: the number of Wilson orbits on
orientably-regular embeddings of $K_4^{(t)}$ ($t \ge 1$) equals $3$ if $4 \mid t$, $2$ if
$t \equiv 2 \pmod 4$, and $1$ if $t$ is odd. -/
theorem wilsonOrbit_card_four {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (Quotient (wilsonOrbitSetoid 4 t)) =
      if 4 ∣ t then 3 else if Even t then 2 else 1 := by
  classical
  let hQ (a e : ℤ) (h : IsAdmissibleOrderFour t a e) : Quotient (wilsonOrbitSetoid 4 t) :=
    Quotient.mk (wilsonOrbitSetoid 4 t) (Quotient.mk (CompleteMapSetoid 4 t)
      ⟨orderFourMap h, isOrientablyRegularCompleteMultigraph_orderFourMap h⟩)
  have hA1 : IsAdmissibleOrderFourA t (-1) 0 := ⟨ht, Or.inl (by simp), by simp⟩
  have hA_fix : ∀ {a₁ e₁ a₂ e₂ : ℤ} (h₁ : IsAdmissibleOrderFourA t a₁ e₁)
      (h₂ : IsAdmissibleOrderFour t a₂ e₂),
      hQ a₁ e₁ (Or.inl h₁) = hQ a₂ e₂ h₂ ↔ (a₁ : ZMod t) = a₂ := by
    intro a₁ e₁ a₂ e₂ h₁ h₂; dsimp only [hQ]
    rw [@Quotient.eq _ (wilsonOrbitSetoid 4 t)]; change wilsonOrbitRel 4 t _ _ ↔ _
    rw [wilsonOrbitRel_mk_iff]; constructor
    · rintro ⟨j, hj, ⟨iso⟩⟩
      obtain ⟨isoA⟩ := rotPower_orderFourMap_caseA_iso h₁ (by simpa using hj)
      exact ((orderFourMap_iso_iff (Or.inl h₁) h₂).mp ⟨isoA.symm.trans iso⟩).1
    · intro ha; refine ⟨1, Nat.coprime_one_left _, by
        rw [rotPower_one]; exact (orderFourMap_iso_iff (Or.inl h₁) h₂).mpr
          ⟨ha, by rw [orderFour_e_eq (Or.inl h₁), orderFour_e_eq h₂, ha]⟩⟩
  have hQ_eq : ∀ {a₁ e₁ a₂ e₂ : ℤ} (h₁ : IsAdmissibleOrderFour t a₁ e₁)
      (h₂ : IsAdmissibleOrderFour t a₂ e₂), (a₁ : ZMod t) = a₂ → hQ a₁ e₁ h₁ = hQ a₂ e₂ h₂ :=
    fun h₁ h₂ ha ↦ congrArg (Quotient.mk (wilsonOrbitSetoid 4 t)) <|
      (completeMultigraphMapClass_eq_iff _ _).mpr <| (orderFourMap_iso_iff h₁ h₂).mpr
        ⟨ha, by rw [orderFour_e_eq h₁, orderFour_e_eq h₂, ha]⟩
  have hQ_rep : ∀ q : Quotient (wilsonOrbitSetoid 4 t),
      ∃ (a e : ℤ) (hadm : IsAdmissibleOrderFour t a e), q = hQ a e hadm := fun q ↦ by
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q; obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep c
    obtain ⟨a, e, hadm, ⟨isoM⟩⟩ := orderFour_exists_iso ht hM
    exact ⟨a, e, hadm, congrArg (Quotient.mk (wilsonOrbitSetoid 4 t))
      ((completeMultigraphMapClass_eq_iff _ _).mpr ⟨isoM⟩)⟩
  split_ifs with h4 hev
  · obtain ⟨m, rfl⟩ := h4; have hm : 1 ≤ m := by omega
    have hA2 : IsAdmissibleOrderFourA (4 * m) (-1 + ((2 * m : ℕ) : ℤ)) 0 :=
      ⟨ht, Or.inr ⟨⟨2 * m, by ring⟩, by rw [show 4 * m / 2 = 2 * m by omega]; simp⟩, by simp⟩
    have hB1 : IsAdmissibleOrderFourB (4 * m) (-1 + (m : ℤ)) ((2 * m : ℕ) : ℤ) :=
      ⟨ht, ⟨m, rfl⟩, Or.inl (by rw [show 4 * m / 4 = m by omega]; simp),
        by rw [show 4 * m / 2 = 2 * m by omega]; simp⟩
    have hB2 : IsAdmissibleOrderFourB (4 * m) (-1 - (m : ℤ)) ((2 * m : ℕ) : ℤ) :=
      ⟨ht, ⟨m, rfl⟩, Or.inr (by rw [show 4 * m / 4 = m by omega]; simp),
        by rw [show 4 * m / 2 = 2 * m by omega]; simp⟩
    have hB12 : hQ (-1 + (m : ℤ)) ((2 * m : ℕ) : ℤ) (Or.inr hB1) =
        hQ (-1 - (m : ℤ)) ((2 * m : ℕ) : ℤ) (Or.inr hB2) := by
      dsimp only [hQ]; rw [@Quotient.eq _ (wilsonOrbitSetoid 4 (4 * m))]
      change wilsonOrbitRel 4 (4 * m) _ _; rw [wilsonOrbitRel_mk_iff]
      obtain ⟨τ, _, hcop⟩ :=
        exists_coprime_add_mul (d := 12) (t := m) (j := 5) (by decide) hm (by decide)
      have hcop' : Nat.Coprime (5 + 12 * τ) (3 * (4 * m)) := by
        simpa [show 3 * (4 * m) = 12 * m by ring] using hcop
      obtain ⟨iso1⟩ := rotPower_orderFourMap_caseB_iso hB1 hcop'
      rw [ite_eq_right_iff.mpr (by omega)] at iso1
      obtain ⟨iso2⟩ := (orderFourMap_iso_iff (Or.inr (isAdmissibleOrderFourB_swap hB1))
        (Or.inr hB2)).mpr ⟨by push_cast; ring, rfl⟩
      exact ⟨5 + 12 * τ, hcop', ⟨iso1.trans iso2⟩⟩
    let f : Fin 3 → Quotient (wilsonOrbitSetoid 4 (4 * m)) := ![
      hQ (-1) 0 (Or.inl hA1), hQ (-1 + ((2 * m : ℕ) : ℤ)) 0 (Or.inl hA2),
      hQ (-1 + (m : ℤ)) ((2 * m : ℕ) : ℤ) (Or.inr hB1)]
    have hne : ∀ {k}, 0 < k → k < 4 * m → (k : ZMod (4 * m)) ≠ 0 := zmod_ne_zero_of_pos_lt
    have h12 : f 0 ≠ f 1 := fun h ↦ hne (k := 2 * m) (by omega) (by omega)
      (by have ha := (hA_fix hA1 (Or.inl hA2)).mp h; push_cast at ha ⊢; linear_combination -ha)
    have h13 : f 0 ≠ f 2 := fun h ↦ hne (k := m) (by omega) (by omega)
      (by have ha := (hA_fix hA1 (Or.inr hB1)).mp h; push_cast at ha ⊢; linear_combination -ha)
    have h23 : f 1 ≠ f 2 := fun h ↦ hne (k := m) (by omega) (by omega)
      (by have ha := (hA_fix hA2 (Or.inr hB1)).mp h; push_cast at ha ⊢; linear_combination ha)
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        simp_all [h12.symm, h13.symm, h23.symm], fun q ↦ ?_⟩
      obtain ⟨a, e, hadm, rfl⟩ := hQ_rep q
      rcases hadm with ⟨_, ha | ⟨_, ha⟩, _⟩ | ⟨_, _, ha | ha, _⟩
      · exact ⟨0, (hA_fix hA1 _).mpr (by simpa using ha.symm)⟩
      · exact ⟨1, (hA_fix hA2 _).mpr
          (by rw [show 4 * m / 2 = 2 * m by omega] at ha; simpa using ha.symm)⟩
      · exact ⟨2, hQ_eq (Or.inr hB1) _
          (by rw [show 4 * m / 4 = m by omega] at ha; simpa using ha.symm)⟩
      · exact ⟨2, hB12.trans (hQ_eq (Or.inr hB2) _
          (by rw [show 4 * m / 4 = m by omega] at ha; simpa using ha.symm))⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
  · obtain ⟨k, rfl⟩ := hev; have hk : 1 ≤ k := by omega
    have hA2 : IsAdmissibleOrderFourA (k + k) (-1 + (k : ℤ)) 0 :=
      ⟨ht, Or.inr ⟨⟨k, rfl⟩, by rw [show (k + k) / 2 = k by omega]; simp⟩, by simp⟩
    let f : Fin 2 → Quotient (wilsonOrbitSetoid 4 (k + k)) :=
      ![hQ (-1) 0 (Or.inl hA1), hQ (-1 + (k : ℤ)) 0 (Or.inl hA2)]
    have h12 : f 0 ≠ f 1 := fun h ↦ zmod_ne_zero_of_pos_lt (t := k + k) (k := k) (by omega)
      (by omega) (by
        have ha := (hA_fix hA1 (Or.inl hA2)).mp h; push_cast at ha ⊢; linear_combination -ha)
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [h12.symm], fun q ↦ ?_⟩
      obtain ⟨a, e, hadm, rfl⟩ := hQ_rep q
      rcases hadm with ⟨_, ha | ⟨_, ha⟩, _⟩ | ⟨_, h4', _, _⟩
      · exact ⟨0, (hA_fix hA1 _).mpr (by simpa using ha.symm)⟩
      · exact ⟨1, (hA_fix hA2 _).mpr
          (by rw [show (k + k) / 2 = k by omega] at ha; simpa using ha.symm)⟩
      · exact absurd h4' h4
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
  · have _ : Unique (Quotient (wilsonOrbitSetoid 4 t)) :=
      { default := hQ (-1) 0 (Or.inl hA1)
        uniq := fun q ↦ by
          obtain ⟨a, e, hadm, rfl⟩ := hQ_rep q
          rcases hadm with ⟨_, ha | ⟨hev', _⟩, _⟩ | ⟨_, h4', _, _⟩
          · exact ((hA_fix hA1 _).mpr (by simpa using ha.symm)).symm
          · exact absurd hev' hev
          · exact absurd (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4')) hev }
    exact Nat.card_unique

/-- **Section 7 (Cayley maps, $q = 4$ Case A)**: every Case (A) orientably-regular embedding of
$K_4^{(t)}$ is a balanced Cayley map (its commutator subgroup $G' \cong C_2 \times C_2$ is a normal
complement to $\langle y \rangle$). -/
theorem isBalancedCayleyMap_orderFourMap_caseA {t : ℕ} {a e : ℤ}
    (hA : IsAdmissibleOrderFourA t a e) :
    IsBalancedCayleyMap (orderFourMap (Or.inl hA)) := by
  let _ : Finite (PresentedGroup (orderFourRelators t a e)) := orderFour_finite hA.1 a e
  let _ : Fintype (PresentedGroup (orderFourRelators t a e)) := Fintype.ofFinite _
  let _ : DecidableEq (PresentedGroup (orderFourRelators t a e)) := Classical.decEq _
  rw [isBalancedCayleyMap_iff_of_iso (orderFourMap_iso_cayley (Or.inl hA)),
    isBalancedCayleyMap_cayleyMap_iff (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e)
      (orderFour_closure_y_z_eq_top t a e)]
  set G := PresentedGroup (orderFourRelators t a e)
  obtain ⟨⟨eComm⟩, hinf, _⟩ := (prop_q_eq_four_commutator_of_admissible (Or.inl hA)).1 hA
  obtain ⟨hcardG, hordY⟩ := prop_q_eq_four_converse (Or.inl hA)
  refine ⟨commutator G, inferInstance, Subgroup.isComplement'_iff_card_mul_and_disjoint.mpr ?_⟩
  have hcardC : Nat.card (commutator G) = 4 := by
    rw [Nat.card_congr eComm.toEquiv, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨by rw [hcardC, Nat.card_zpowers, hordY, hcardG]; ring, disjoint_iff.mpr hinf⟩

private lemma q8_comm_of_noncentral_distinct (q₁ q₂ : QuaternionGroup 2)
    (h1 : q₁ ≠ 1) (h1' : q₁ ≠ QuaternionGroup.a 2)
    (h2 : q₂ ≠ 1) (h2' : q₂ ≠ QuaternionGroup.a 2)
    (hne : q₁ ≠ q₂) (hne' : q₁ ≠ q₂ * QuaternionGroup.a 2) :
    ⁅q₁, q₂⁆ = QuaternionGroup.a 2 := by
  have hq : ⁅q₁, q₂⁆ = QuaternionGroup.a 2 ∨ q₁ = 1 ∨ q₁ = QuaternionGroup.a 2 ∨
      q₂ = 1 ∨ q₂ = QuaternionGroup.a 2 ∨ q₁ = q₂ ∨ q₁ = q₂ * QuaternionGroup.a 2 := by
    rcases q₁ with i | i <;> rcases q₂ with j | j <;> fin_cases i <;> fin_cases j <;> decide
  rcases hq with h | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  all_goals contradiction

private lemma orderFourB_inv_unique {t : ℕ} {a e : ℤ} (hB : IsAdmissibleOrderFourB t a e)
    (eQ8 : ↥(commutator (PresentedGroup (orderFourRelators t a e))) ≃* QuaternionGroup 2)
    (hinfB : commutator (PresentedGroup (orderFourRelators t a e)) ⊓
      Subgroup.zpowers (PresentedGroup.of 1) =
      Subgroup.zpowers (PresentedGroup.of 1 ^ (3 * t / 2)))
    (h3t2_ne : (PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ (3 * t / 2) ≠ 1)
    {z : PresentedGroup (orderFourRelators t a e)}
    (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1) (hzC : z ∈ commutator _) :
    z = PresentedGroup.of 1 ^ (3 * t / 2) := by
  have hq8_u : ∀ u v : QuaternionGroup 2, u ^ 2 = 1 → u ≠ 1 → v ^ 2 = 1 → v ≠ 1 → u = v := by decide
  have hy2 : (PresentedGroup.of 1 ^ (3 * t / 2) :
      PresentedGroup (orderFourRelators t a e)) ^ 2 = 1 := by
    rw [← pow_mul, show 3 * t / 2 * 2 = 3 * t by obtain ⟨m, rfl⟩ := hB.2.1; omega,
      orderFour_rel_y_pow t a e]
  exact congrArg Subtype.val <| eQ8.injective <| hq8_u (eQ8 ⟨z, hzC⟩)
    (eQ8 ⟨PresentedGroup.of 1 ^ (3 * t / 2), (hinfB.symm ▸ Subgroup.mem_zpowers _).1⟩)
    (by rw [← map_pow]; exact (congrArg eQ8 (Subtype.ext hz2)).trans (map_one eQ8))
    (fun h ↦ hz1 (congrArg Subtype.val (eQ8.injective (h.trans (map_one eQ8).symm))))
    (by rw [← map_pow]; exact (congrArg eQ8 (Subtype.ext hy2)).trans (map_one eQ8))
    (fun h ↦ h3t2_ne (congrArg Subtype.val (eQ8.injective (h.trans (map_one eQ8).symm))))

private lemma gf4_rcomm_vals {ω : (GaloisField 2 2)ˣ} (hω : orderOf ω = 3) :
    rcomm (affineV ω)⁻¹ (affineU ω) = ⟨Multiplicative.ofAdd (1 : GaloisField 2 2), 1⟩ ∧
    rcomm (affineU ω)⁻¹ (affineV ω) = ⟨Multiplicative.ofAdd (ω : GaloisField 2 2), 1⟩ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : affineU ω * affineV ω = ⟨Multiplicative.ofAdd (1 : GaloisField 2 2), 1⟩ := by
    rw [affineU_mul_affineV]; exact SemidirectProduct.ext rfl (Units.ext (CharTwo.neg_eq _))
  have hu3 : affineU ω ^ 3 = 1 := by
    have h := orderOf_affineU (p := 2) (k := 2) hω
    rw [show 2 ^ 2 = 4 by decide, expectedFaceLen_of_even (by decide) (by decide)] at h
    simpa [h] using pow_orderOf_eq_one (affineU ω)
  have hv3 : affineV ω ^ 3 = 1 := by
    simpa [orderOf_affineV (p := 2) (k := 2) hω] using pow_orderOf_eq_one (affineV ω)
  have hu2 : affineU ω * affineU ω = (affineU ω)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by simpa [pow_succ, mul_assoc] using hu3)).symm
  have hv2 : affineV ω * affineV ω = (affineV ω)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by simpa [pow_succ, mul_assoc] using hv3)).symm
  have hxyi : (affineU ω * affineV ω)⁻¹ = affineU ω * affineV ω :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using affineU_mul_affineV_sq ω)
  have hyxs : (affineV ω * affineU ω)⁻¹ = affineV ω * affineU ω :=
    inv_eq_of_mul_eq_one_right (by
      rw [show affineV ω * affineU ω = affineV ω * (affineU ω * affineV ω) * (affineV ω)⁻¹ by group,
        ← sq, conj_pow, affineU_mul_affineV_sq]; group)
  refine ⟨?_, ?_⟩
  · rw [rcomm_def, inv_inv]
    calc affineV ω * (affineU ω)⁻¹ * (affineV ω)⁻¹ * affineU ω
        = affineV ω * ((affineU ω)⁻¹ * (affineV ω)⁻¹) * affineU ω := by group
      _ = (affineV ω * affineV ω) * (affineU ω * affineU ω) := by
          rw [← mul_inv_rev (affineV ω) (affineU ω), hyxs]; group
      _ = ⟨Multiplicative.ofAdd 1, 1⟩ := by rw [hv2, hu2, ← mul_inv_rev, hxyi, h1]
  · rw [rcomm_def, inv_inv]
    have hconj1 := conj_affineV_pow_trans (p := 2) (k := 2) hω 1
    rw [pow_one, affineU_mul_affineV_mul_affineVq (p := 2) (k := 2) hω, pow_one,
      pow_one] at hconj1
    calc affineU ω * (affineV ω)⁻¹ * (affineU ω)⁻¹ * affineV ω
        = affineU ω * ((affineV ω)⁻¹ * (affineU ω)⁻¹) * affineV ω := by group
      _ = (affineU ω * affineU ω) * (affineV ω * affineV ω) := by
          rw [← mul_inv_rev (affineU ω) (affineV ω), hxyi]; group
      _ = affineV ω * (affineU ω * affineV ω) * (affineV ω)⁻¹ := by
          rw [hu2, hv2, ← mul_inv_rev, hyxs]; group
      _ = affineV ω * ⟨Multiplicative.ofAdd 1, 1⟩ * (affineV ω)⁻¹ := by rw [h1]
      _ = ⟨Multiplicative.ofAdd (ω : GaloisField 2 2), 1⟩ := hconj1

/-- **Section 7 (Non-Cayley maps, $q = 4$ Case B)**: no Case (B) orientably-regular embedding of
$K_4^{(t)}$ is a Cayley map (`G` contains no complement to $\langle y \rangle$). -/
theorem not_isCayleyMap_orderFourMap_caseB {t : ℕ} {a e : ℤ}
    (hB : IsAdmissibleOrderFourB t a e) :
    ¬ IsCayleyMap (orderFourMap (Or.inr hB)) := by
  let _ : Finite (PresentedGroup (orderFourRelators t a e)) := orderFour_finite hB.1 a e
  let _ : Fintype (PresentedGroup (orderFourRelators t a e)) := Fintype.ofFinite _
  let _ : DecidableEq (PresentedGroup (orderFourRelators t a e)) := Classical.decEq _
  rw [isCayleyMap_iff_of_iso (orderFourMap_iso_cayley (Or.inr hB)),
    isCayleyMap_cayleyMap_iff (orderFour_xy_ne_one t a e) (orderFour_rel_xy_sq t a e)
      (orderFour_closure_y_z_eq_top t a e)]
  set G := PresentedGroup (orderFourRelators t a e)
  set x : G := PresentedGroup.of 0; set y : G := PresentedGroup.of 1
  rintro ⟨K, hcomp⟩
  obtain ⟨hcardG, hordY⟩ := prop_q_eq_four_converse (Or.inr hB)
  have hdisj : K ⊓ Subgroup.zpowers y = ⊥ := disjoint_iff.mp hcomp.disjoint
  have hcardK : Nat.card K = 4 := by
    have hmul := (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hcomp).1
    rw [Nat.card_zpowers, hordY, hcardG] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by have := hB.1; omega : 0 < 3 * t) (by linarith)
  have h3t2_ne : y ^ (3 * t / 2) ≠ 1 := fun h1 ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h1; rw [hordY] at hd
    obtain ⟨m, rfl⟩ := hB.2.1; have := hB.1
    have := Nat.le_of_dvd (by omega : 0 < 3 * (4 * m) / 2) hd; omega
  have hy3t2_mem_N : y ^ (3 * t / 2) ∈ Subgroup.zpowers (y ^ 3) := by
    obtain ⟨m, rfl⟩ := hB.2.1
    exact Subgroup.mem_zpowers_iff.mpr ⟨(2 * m : ℤ), by
      rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul,
        show 3 * (2 * m) = 3 * (4 * m) / 2 by omega]⟩
  obtain ⟨⟨eQ8⟩, hinfB, _⟩ := (prop_q_eq_four_commutator_of_admissible (Or.inr hB)).2 hB
  obtain ⟨ω, hω⟩ := exists_primitive_gf4
  let π := orderFourToAffineHom t a e ω hω
  set N : Subgroup G := Subgroup.zpowers (y ^ 3)
  have hkerπ : π.ker = N := ker_orderFourToAffineHom t a e ω hω
  have hK_inf_N : K ⊓ N = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left K
    (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers y) 3))).trans hdisj.le)
  have hcardT : Nat.card (TauCeti.affineTranslationSubgroup (GaloisField 2 2)) = 4 := by
    let eT : Multiplicative (GaloisField 2 2) ≃
        TauCeti.affineTranslationSubgroup (GaloisField 2 2) :=
      { toFun := fun v ↦
          ⟨SemidirectProduct.inl v, (TauCeti.mem_affineTranslationSubgroup_iff _).mpr rfl⟩
        invFun := fun g ↦ g.1.left, left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ Subtype.ext <| SemidirectProduct.ext rfl
          ((TauCeti.mem_affineTranslationSubgroup_iff g.1).mp g.2).symm }
    rw [← Nat.card_congr eT, Nat.card_congr Multiplicative.toAdd,
      GaloisField.card 2 2 (by decide)]; norm_num
  have hπK_eq_trans : K.map π = TauCeti.affineTranslationSubgroup (GaloisField 2 2) := by
    let fK : K ≃ K.map π := Equiv.ofBijective (fun k ↦ ⟨π k.1, ⟨k.1, k.2, rfl⟩⟩)
      ⟨fun k₁ k₂ h ↦ Subtype.ext <| by
        have hπ_eq : π k₁.1 = π k₂.1 := congrArg Subtype.val h
        have hmem : k₁.1⁻¹ * k₂.1 ∈ K ⊓ N := Subgroup.mem_inf.mpr
          ⟨K.mul_mem (K.inv_mem k₁.2) k₂.2, hkerπ ▸ MonoidHom.mem_ker.mpr
            (by rw [map_mul, map_inv, hπ_eq, inv_mul_cancel])⟩
        rw [hK_inf_N, Subgroup.mem_bot] at hmem; exact inv_mul_eq_one.mp hmem,
       fun ⟨_, k, hk, hy⟩ ↦ ⟨⟨k, hk⟩, Subtype.ext hy⟩⟩
    refine Subgroup.eq_of_le_of_card_ge (fun _ ⟨k, hk, hkr⟩ ↦ hkr ▸ ?_)
      (by rw [hcardT, ← Nat.card_congr fK, hcardK])
    rw [TauCeti.mem_affineTranslationSubgroup_iff]
    have hord_k : orderOf k ∣ 4 := by
      have hd := orderOf_dvd_natCard (⟨k, hk⟩ : K); rwa [← Subgroup.orderOf_coe, hcardK] at hd
    have hord_3 : orderOf (π k).right ∣ 3 := by
      have hcardU : Nat.card (GaloisField 2 2)ˣ = 3 := by
        rw [Nat.card_units, GaloisField.card 2 2 (by decide)]; norm_num
      exact hcardU ▸ orderOf_dvd_natCard (π k).right
    exact orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <| Nat.dvd_gcd
      (dvd_trans (orderOf_map_dvd (SemidirectProduct.rightHom.comp π) k) hord_k) hord_3
  let c₁ : G := rcomm y⁻¹ x; let c₂ : G := rcomm x⁻¹ y
  have hc₁ : c₁ ∈ commutator G := by
    dsimp only [c₁]; rw [rcomm_eq_commutatorElement_inv]
    exact Subgroup.commutator_mem_commutator trivial trivial
  have hc₂ : c₂ ∈ commutator G := by
    dsimp only [c₂]; rw [rcomm_eq_commutatorElement_inv]
    exact Subgroup.commutator_mem_commutator trivial trivial
  obtain ⟨hv1, hv2⟩ := gf4_rcomm_vals hω
  have hπc₁ : π c₁ = ⟨Multiplicative.ofAdd (1 : GaloisField 2 2), 1⟩ := by
    dsimp only [c₁, π, x, y]
    rw [map_rcomm, map_inv, orderFourToAffineHom_of_one, orderFourToAffineHom_of_zero]; exact hv1
  have hπc₂ : π c₂ = ⟨Multiplicative.ofAdd (ω : GaloisField 2 2), 1⟩ := by
    dsimp only [c₂, π, x, y]
    rw [map_rcomm, map_inv, orderFourToAffineHom_of_zero, orderFourToAffineHom_of_one]; exact hv2
  obtain ⟨k₁, hk₁, hπk₁⟩ : ∃ k ∈ K, π k = ⟨Multiplicative.ofAdd (1 : GaloisField 2 2), 1⟩ := by
    rw [← Subgroup.mem_map, hπK_eq_trans, TauCeti.mem_affineTranslationSubgroup_iff]
  obtain ⟨k₂, hk₂, hπk₂⟩ : ∃ k ∈ K, π k = ⟨Multiplicative.ofAdd (ω : GaloisField 2 2), 1⟩ := by
    rw [← Subgroup.mem_map, hπK_eq_trans, TauCeti.mem_affineTranslationSubgroup_iff]
  have hcomm_eq : ⁅k₁, k₂⁆ = ⁅c₁, c₂⁆ := by
    have hn : ∀ {c k : G}, π c = π k → ∀ g : G, c⁻¹ * k * g = g * (c⁻¹ * k) := fun {c k} hck g ↦ by
      have hmem : c⁻¹ * k ∈ N :=
        hkerπ ▸ MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hck, inv_mul_cancel])
      exact (Subgroup.mem_center_iff.mp (orderFour_zpowers_y_cube_le_center t a e hmem) g).symm
    have h1 := hn (hπc₁.trans hπk₁.symm); have h2 := hn (hπc₂.trans hπk₂.symm)
    rw [commutatorElement_def, commutatorElement_def]
    calc k₁ * k₂ * k₁⁻¹ * k₂⁻¹
        = c₁ * (c₁⁻¹ * k₁ * (c₂ * (c₂⁻¹ * k₂))) * (c₁⁻¹ * k₁)⁻¹ * c₁⁻¹ * (c₂⁻¹ * k₂)⁻¹ * c₂⁻¹ := by
            simp only [mul_inv_rev]; group
      _ = c₁ * c₂ * ((c₂⁻¹ * k₂) * c₁⁻¹) * (c₂⁻¹ * k₂)⁻¹ * c₂⁻¹ := by
            rw [h1 (c₂ * (c₂⁻¹ * k₂))]; group
      _ = c₁ * c₂ * c₁⁻¹ * c₂⁻¹ := by rw [h2 c₁⁻¹]; group
  have hq_nc : ∀ (c : G) (hc : c ∈ commutator G), π c ≠ 1 →
      eQ8 ⟨c, hc⟩ ≠ 1 ∧ eQ8 ⟨c, hc⟩ ≠ QuaternionGroup.a 2 := fun c hc hne ↦
    ⟨fun h1 ↦ hne (by
        rw [show c = 1 from congrArg Subtype.val (eQ8.injective (h1.trans (map_one eQ8).symm)),
          map_one]),
      fun ha2 ↦ hne <| MonoidHom.mem_ker.mp <| hkerπ.symm ▸ by
        have hsq : c ^ 2 = 1 := congrArg Subtype.val <| eQ8.injective
          (show eQ8 (⟨c, hc⟩ ^ 2) = eQ8 1 by rw [map_pow, ha2, map_one]; decide)
        rw [orderFourB_inv_unique hB eQ8 hinfB h3t2_ne hsq (fun h1 ↦ hne (by rw [h1, map_one])) hc]
        exact hy3t2_mem_N⟩
  have hω_ne1 : (ω : GaloisField 2 2) ≠ 1 := fun h ↦ by
    have : ω = 1 := Units.ext h; rw [this, orderOf_one] at hω; omega
  obtain ⟨hq₁_1, hq₁_a2⟩ := hq_nc c₁ hc₁ fun h ↦ (one_ne_zero : (1 : GaloisField 2 2) ≠ 0) (by
    simpa [hπc₁] using congrArg (fun g : TauCeti.AffineGroup (GaloisField 2 2) ↦ g.left.toAdd) h)
  obtain ⟨hq₂_1, hq₂_a2⟩ := hq_nc c₂ hc₂ fun h ↦ ω.ne_zero (by
    simpa [hπc₂] using congrArg (fun g : TauCeti.AffineGroup (GaloisField 2 2) ↦ g.left.toAdd) h)
  obtain ⟨hq12_1, hq12_a2⟩ := hq_nc (c₁ * c₂⁻¹) (mul_mem hc₁ (inv_mem hc₂)) fun h ↦ hω_ne1 <| by
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact (congrArg (fun g : TauCeti.AffineGroup (GaloisField 2 2) ↦ g.left.toAdd)
      (hπc₁.symm.trans (h.trans hπc₂))).symm
  have hq_comm : ⁅eQ8 ⟨c₁, hc₁⟩, eQ8 ⟨c₂, hc₂⟩⁆ = QuaternionGroup.a 2 :=
    q8_comm_of_noncentral_distinct _ _ hq₁_1 hq₁_a2 hq₂_1 hq₂_a2
      (fun h ↦ hq12_1 <| by
        change eQ8 (⟨c₁, hc₁⟩ * ⟨c₂, hc₂⟩⁻¹) = 1; rw [map_mul, map_inv, h, mul_inv_cancel])
      (fun h ↦ hq12_a2 <| by
        change eQ8 (⟨c₁, hc₁⟩ * ⟨c₂, hc₂⟩⁻¹) = QuaternionGroup.a 2; rw [map_mul, map_inv, h]
        exact (by decide : ∀ u : QuaternionGroup 2, u * QuaternionGroup.a 2 * u⁻¹ =
          QuaternionGroup.a 2) (eQ8 ⟨c₂, hc₂⟩))
  have hmem12 : ⁅c₁, c₂⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top c₁) (Subgroup.mem_top c₂)
  have hq_el : eQ8 ⟨⁅c₁, c₂⁆, hmem12⟩ = QuaternionGroup.a 2 := by
    rw [← hq_comm, ← map_commutatorElement]
    exact congrArg eQ8 (Subtype.ext (by simp [commutatorElement_def]))
  have hcomm_ne : ⁅c₁, c₂⁆ ≠ 1 := fun h1 ↦ by
    have hq1 : eQ8 ⟨⁅c₁, c₂⁆, hmem12⟩ = 1 := (congrArg eQ8 (Subtype.ext h1)).trans (map_one eQ8)
    rw [hq_el] at hq1; revert hq1; decide
  have hcomm_sq : ⁅c₁, c₂⁆ ^ 2 = 1 := congrArg Subtype.val <| eQ8.injective <| by
    have h2 : eQ8 (⟨⁅c₁, c₂⁆, hmem12⟩ ^ 2) = 1 := by rw [map_pow, hq_el]; decide
    exact h2.trans (map_one eQ8).symm
  have hy_mem_inf : y ^ (3 * t / 2) ∈ K ⊓ Subgroup.zpowers y :=
    ⟨by rw [← orderFourB_inv_unique hB eQ8 hinfB h3t2_ne hcomm_sq hcomm_ne hmem12, ← hcomm_eq]
        exact K.mul_mem (K.mul_mem (K.mul_mem hk₁ hk₂) (K.inv_mem hk₁)) (K.inv_mem hk₂),
     pow_mem (Subgroup.mem_zpowers y) _⟩
  rw [hdisj, Subgroup.mem_bot] at hy_mem_inf; exact h3t2_ne hy_mem_inf

end SectionSevenOrderFour

end Papers.arxiv_2311_09666
