module

public import Papers.arxiv_2311_09666.RegularCompleteMap
public import Papers.arxiv_2311_09666.FrobeniusAffine
public import Papers.arxiv_2311_09666.CentralExtAGL
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct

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
# Singular Cases $q = 2$ (Dipoles) and $q = 3$ (Triangles), Table 2, and Symmetry Helpers

This module formalizes Section 6 (`sec:sing`) for $q = 2$ and $q = 3$, equation `\eqref{eq:q=2}`,
Table 2 (`J:tab:3vert`), and the dipole/triangle symmetry properties used in Section 7 of
Gyürki–Pavlíková–Širáň (`arXiv:2311.09666`).
-/

public section

namespace Papers.arxiv_2311_09666

universe u

open PaperLib TauCeti
open scoped PaperLib.RibbonGraph

section Helpers

private lemma mulRight_zpow_apply {G : Type*} [Group G] (g : G) (m : ℤ) (x : G) :
    ((Equiv.mulRight g : Equiv.Perm G) ^ m) x = x * g ^ m := by
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; change (x * g) * g ^ (m : ℤ) = _
    rw [mul_assoc, ← zpow_one_add, add_comm]
  | pred m ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; change (x * g⁻¹) * g ^ (-(m : ℤ)) = _
    rw [mul_assoc, ← zpow_neg_one, ← zpow_add, add_comm, ← sub_eq_add_neg]

private lemma mulRight_pow_apply {G : Type*} [Group G] (g : G) (n : ℕ) (x : G) :
    ((Equiv.mulRight g : Equiv.Perm G) ^ n) x = x * g ^ n := by
  rw [← zpow_natCast, mulRight_zpow_apply, zpow_natCast]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zpow_eq_pow_mod_of_pow_eq_one {G : Type*} [Group G] {g : G} {m : ℕ}
    (hm : 0 < m) (hgm : g ^ m = 1) (k : ℤ) : g ^ k = g ^ (k % (m : ℤ)).toNat := by
  conv_lhs => rw [(Int.mul_ediv_add_emod k m).symm]
  rw [zpow_add, zpow_mul, zpow_natCast, hgm, one_zpow, one_mul, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]

private lemma pow_mod_eq_of_pow_eq_one {G : Type*} [Group G] {g : G} {m : ℕ}
    (hgm : g ^ m = 1) (n : ℕ) : g ^ (n % m) = g ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n m]; rw [pow_add, pow_mul, hgm, one_pow, mul_one]

private lemma emod_toNat_lt {m : ℕ} (hm : 0 < m) (k : ℤ) : (k % (m : ℤ)).toNat < m :=
  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]
                      exact Int.emod_lt_of_pos k (by omega))

private lemma card_le_of_mul_two_gen {G : Type*} [Group G] {a b : G} {n : ℕ}
    (hn : 0 < n) (han : a ^ n = 1) (hb2 : b ^ 2 = 1)
    (hconj : b * a * b⁻¹ ∈ Subgroup.zpowers a) (hgen : Subgroup.closure {a, b} = ⊤) :
    Finite G ∧ Nat.card G ≤ 2 * n := by
  have hb_inv : b⁻¹ = b := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  set Y : Subgroup G := Subgroup.zpowers a
  have hYc : ∀ w ∈ Y, b * w * b⁻¹ ∈ Y :=
    fun _ hw ↦ (Subgroup.zpowers_le.mpr hconj : Y ≤ Y.comap (MulAut.conj b).toMonoidHom) hw
  have hcov : ∀ g : G, g ∈ Y ∨ ∃ w ∈ Y, g = b * w := fun g ↦ Subgroup.closure_induction
    (k := {a, b}) (p := fun g _ ↦ g ∈ Y ∨ ∃ w ∈ Y, g = b * w)
    (fun x hx ↦ hx.elim (fun h ↦ Or.inl (h ▸ Subgroup.mem_zpowers _))
      (fun h ↦ Or.inr ⟨1, one_mem Y, h ▸ (mul_one _).symm⟩))
    (Or.inl (one_mem Y))
    (fun u v _ _ hu hv ↦ by
      rcases hu with hu | ⟨u', hu', rfl⟩ <;> rcases hv with hv | ⟨v', hv', rfl⟩
      · exact Or.inl (Y.mul_mem hu hv)
      · exact Or.inr ⟨b * u * b⁻¹ * v', Y.mul_mem (hYc u hu) hv', by
          rw [hb_inv, show u * (b * v') = b * b * u * (b * v') by rw [← sq, hb2, one_mul]]; group⟩
      · exact Or.inr ⟨u' * v, Y.mul_mem hu' hv, by group⟩
      · exact Or.inl ((by rw [hb_inv]; group : b * u' * (b * v') = b * u' * b⁻¹ * v') ▸
          Y.mul_mem (hYc u' hu') hv'))
    (fun u _ hu ↦ by
      rcases hu with hu | ⟨u', hu', rfl⟩
      · exact Or.inl (Y.inv_mem hu)
      · exact Or.inr ⟨b * u'⁻¹ * b⁻¹, hYc u'⁻¹ (Y.inv_mem hu'), by
          rw [mul_inv_rev, hb_inv, show u'⁻¹ * b = b * b * u'⁻¹ * b by rw [← sq, hb2, one_mul]]
          group⟩)
    (hgen ▸ Subgroup.mem_top g)
  let ψ : Fin 2 × Fin n → G := fun p ↦ b ^ p.1.val * a ^ p.2.val
  have hsurj : Function.Surjective ψ := fun g ↦ by
    have hpow : ∀ w ∈ Y, ∃ k : Fin n, a ^ k.val = w := fun w hw ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      exact ⟨⟨(m % (n : ℤ)).toNat, emod_toNat_lt hn m⟩,
        (zpow_eq_pow_mod_of_pow_eq_one hn han m).symm⟩
    rcases hcov g with hg | ⟨w, hw, rfl⟩
    · obtain ⟨k, hk⟩ := hpow g hg; exact ⟨(0, k), by simp [ψ, hk]⟩
    · obtain ⟨k, hk⟩ := hpow w hw; exact ⟨(1, k), by simp [ψ, hk]⟩
  exact ⟨Finite.of_surjective ψ hsurj,
    by simpa [Nat.card_prod, Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective ψ hsurj⟩

private lemma schlafliType_cayleyMap {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {y z : G} (hz_ne : z ≠ 1) (hz_sq : z ^ 2 = 1) (hgen : Subgroup.closure {y, z} = ⊤) :
    SchlafliType (RibbonGraph.cayleyMap y z hz_ne hz_sq) (orderOf (z * y⁻¹)) (orderOf y) := by
  have hM := RibbonGraph.isRegular_cayleyMap y z hz_ne hz_sq hgen
  let e := RibbonGraph.autMulEquivCayleyMap y z hz_ne hz_sq hgen
  have hS := schlafliType_of_isRegular hM (1 : G)
  rwa [← e.orderOf_eq, RibbonGraph.autMulEquivCayleyMap_faceGen,
    ← e.orderOf_eq, RibbonGraph.autMulEquivCayleyMap_vertexGen] at hS

private lemma isReflexible_cayleyMap_of_mulAut_inv {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {y z : G} (hz_ne : z ≠ 1) (hz_sq : z ^ 2 = 1)
    (hgen : Subgroup.closure {y, z} = ⊤) (ψ : MulAut G) (hψy : ψ y = y⁻¹) (hψz : ψ z = z) :
    (RibbonGraph.cayleyMap y z hz_ne hz_sq).IsReflexible := by
  let M := RibbonGraph.cayleyMap y z hz_ne hz_sq
  have hM : M.IsRegular := RibbonGraph.isRegular_cayleyMap y z hz_ne hz_sq hgen
  let e : M.Aut ≃* G := RibbonGraph.autMulEquivCayleyMap y z hz_ne hz_sq hgen
  have hy : e (M.vertexGen hM (1 : G)) = y := RibbonGraph.autMulEquivCayleyMap_vertexGen ..
  have hx : e (M.faceGen hM (1 : G)) = z * y⁻¹ := RibbonGraph.autMulEquivCayleyMap_faceGen ..
  have hz_inv : z⁻¹ = z := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  let φG : MulAut G := ψ.trans (MulAut.conj y)
  have hφy : φG y = y⁻¹ := by change y * ψ y * y⁻¹ = y⁻¹; rw [hψy]; group
  have hφx : φG (z * y⁻¹) = (z * y⁻¹)⁻¹ := by
    change y * ψ (z * y⁻¹) * y⁻¹ = (z * y⁻¹)⁻¹
    rw [map_mul, map_inv, hψz, hψy, inv_inv, mul_inv_rev, inv_inv, hz_inv]; group
  rw [M.isReflexible_iff_exists_mulAut_inv_pair hM (1 : G)]
  refine ⟨(e.trans φG).trans e.symm,
    by change e.symm (φG (e _)) = _; rw [hx, hφx, map_inv, e.symm_apply_eq.mpr hx.symm],
    by change e.symm (φG (e _)) = _; rw [hy, hφy, map_inv, e.symm_apply_eq.mpr hy.symm]⟩

end Helpers

/-! ### Part 1: $q = 2$ ($t$-Dipoles, Equation `\eqref{eq:q=2}`) -/

section Dipole

/-- Expected face length `2 * t / gcd (f.val + 1) t` of the dipole map `dipoleMap t f hf`. -/
@[expose] def dipoleFaceLen (t : ℕ) (f : ZMod t) : ℕ := 2 * t / Nat.gcd (f.val + 1) t

/-- Relator set for `\eqref{eq:q=2}` of the $t$-dipole $K_2^{(t)}$ (`0 = x`, `1 = y`). -/
@[expose] def dipoleRelators (t : ℕ) (f : ZMod t) : Set (FreeGroup (Fin 2)) :=
  { FreeGroup.of 0 ^ dipoleFaceLen t f, FreeGroup.of 1 ^ t,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 2, FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ (f.val + 1) }

private def dipoleLift {H : Type*} [Group H] {t : ℕ} {f : ZMod t} (x y : H)
    (hfl : x ^ dipoleFaceLen t f = 1) (hyt : y ^ t = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hx2y : x ^ 2 * y ^ (f.val + 1) = 1) : PresentedGroup (dipoleRelators t f) →* H :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then x else y) <| by
    rintro r (rfl | rfl | rfl | rfl) <;> simp [hfl, hyt, hxy2, hx2y]

@[simp] private lemma dipoleLift_of_zero {H : Type*} [Group H] {t : ℕ} {f : ZMod t} (x y : H)
    (hfl : x ^ dipoleFaceLen t f = 1) (hyt : y ^ t = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hx2y : x ^ 2 * y ^ (f.val + 1) = 1) :
    dipoleLift x y hfl hyt hxy2 hx2y (PresentedGroup.of 0) = x := by simp [dipoleLift]

@[simp] private lemma dipoleLift_of_one {H : Type*} [Group H] {t : ℕ} {f : ZMod t} (x y : H)
    (hfl : x ^ dipoleFaceLen t f = 1) (hyt : y ^ t = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hx2y : x ^ 2 * y ^ (f.val + 1) = 1) :
    dipoleLift x y hfl hyt hxy2 hx2y (PresentedGroup.of 1) = y := by simp [dipoleLift]

/-- Involution action of `Multiplicative (ZMod 2)` on `Multiplicative (ZMod t)` multiplying by `f`
where `f ^ 2 = 1`. -/
@[expose] def dipoleAct (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod t)) :=
  have hinv : ∀ x : Multiplicative (ZMod t),
      Multiplicative.ofAdd (f * (Multiplicative.ofAdd (f * x.toAdd)).toAdd) = x := fun x ↦
    Multiplicative.toAdd.injective (by
      change f * (f * x.toAdd) = x.toAdd; rw [← mul_assoc, ← sq, hf, one_mul])
  let φf : MulAut (Multiplicative (ZMod t)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (f * x.toAdd)
      left_inv := hinv, right_inv := hinv
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (mul_add f x.toAdd y.toAdd) }
  { toFun := fun ε ↦ if ε.toAdd = 0 then 1 else φf, map_one' := by simp
    map_mul' := fun a b ↦ by
      have hff : φf * φf = 1 := MulEquiv.ext hinv
      rcases zmod2_cases a.toAdd with ha | ha <;> rcases zmod2_cases b.toAdd with hb | hb <;>
        simp [ha, hb, toAdd_mul, hff, show (1 : ZMod 2) + 1 = 0 by decide] }

private lemma dipoleAct_one_toAdd {t : ℕ} {f : ZMod t} (hf : f ^ 2 = 1)
    (x : Multiplicative (ZMod t)) :
    (dipoleAct t f hf (Multiplicative.ofAdd (1 : ZMod 2)) x).toAdd = f * x.toAdd := by
  simp [dipoleAct]

/-- Explicit semidirect-product model `C_t ⋊ C_2` of the automorphism group of a $t$-dipole map. -/
abbrev DipoleGroup (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) :=
  Multiplicative (ZMod t) ⋊[dipoleAct t f hf] Multiplicative (ZMod 2)

/-- Local `Fintype` instance on `DipoleGroup t f hf` transported from its underlying product. -/
local instance instFintypeDipoleGroup (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    Fintype (DipoleGroup t f hf) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Vertex-rotation generator `y` of `DipoleGroup t f hf`. -/
@[expose] def dipoleY (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) : DipoleGroup t f hf :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod t))

/-- Edge-reversal involution `z` of `DipoleGroup t f hf`. -/
@[expose] def dipoleZ (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) : DipoleGroup t f hf :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))

/-- Face-rotation generator `x = z * y⁻¹` of `DipoleGroup t f hf`. -/
@[expose] def dipoleX (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) : DipoleGroup t f hf :=
  dipoleZ t f hf * (dipoleY t f hf)⁻¹

private lemma dipoleY_pow (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) (n : ℕ) :
    dipoleY t f hf ^ n = SemidirectProduct.inl (Multiplicative.ofAdd (n : ZMod t)) := by
  change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod t)) : DipoleGroup t f hf) ^ n = _
  rw [← map_pow]; congr 1; exact Multiplicative.toAdd.injective (by simp)

private lemma dipoleX_eq (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) :
    dipoleX t f hf = ⟨Multiplicative.ofAdd (-f), Multiplicative.ofAdd (1 : ZMod 2)⟩ := by
  have hy : (dipoleY t f hf)⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-1 : ZMod t)) := by
    rw [dipoleY, ← map_inv]; rfl
  rw [dipoleX, hy]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp [dipoleZ])
  simp only [dipoleZ, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, SemidirectProduct.left_inl, one_mul, dipoleAct_one_toAdd,
    toAdd_ofAdd, mul_neg_one]

private lemma dipoleX_sq (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) :
    dipoleX t f hf ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (-(f + 1))) := by
  rw [sq, dipoleX_eq]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
    (Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide))
  simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, dipoleAct_one_toAdd,
    SemidirectProduct.left_inl]
  rw [show f * -f = -1 by rw [mul_neg, ← sq, hf]]; ring

/-- For `t ≥ 1` (`[NeZero t]`), the dipole group `DipoleGroup t f hf` has cardinality `2 * t`. -/
theorem card_dipoleGroup (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    Nat.card (DipoleGroup t f hf) = 2 * t := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card (α := ZMod t), ZMod.card t,
    Nat.card_zmod, mul_comm]

/-- The edge involution `dipoleZ t f hf` is nontrivial. -/
theorem dipoleZ_ne_one (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) : dipoleZ t f hf ≠ 1 := fun h ↦
  one_ne_zero (congrArg (fun g : DipoleGroup t f hf ↦ g.right.toAdd) h : (1 : ZMod 2) = 0)

/-- The edge involution `dipoleZ t f hf` satisfies `z ^ 2 = 1`. -/
theorem dipoleZ_sq (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) : dipoleZ t f hf ^ 2 = 1 := by
  change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) : DipoleGroup t f hf) ^ 2 = 1
  rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 from
    Multiplicative.toAdd.injective (by change (2 : ℕ) • (1 : ZMod 2) = 0; decide), map_one]

/-- `dipoleX t f hf * dipoleY t f hf = dipoleZ t f hf`. -/
theorem dipoleX_mul_dipoleY (t : ℕ) (f : ZMod t) (hf : f ^ 2 = 1) :
    dipoleX t f hf * dipoleY t f hf = dipoleZ t f hf :=
  inv_mul_cancel_right (dipoleZ t f hf) (dipoleY t f hf)

/-- For `t ≥ 1` (`[NeZero t]`), the vertex generator `dipoleY t f hf` has order `t`. -/
theorem orderOf_dipoleY (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    orderOf (dipoleY t f hf) = t := by
  change orderOf (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod t)) :
    DipoleGroup t f hf) = t
  rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
    orderOf_ofAdd_eq_addOrderOf,
    show (1 : ZMod t) = ((1 : ℕ) : ZMod t) from Nat.cast_one.symm,
    ZMod.addOrderOf_coe 1 (NeZero.ne t), Nat.gcd_one_right, Nat.div_one]

/-- The relation `x ^ 2 * y ^ (f.val + 1) = 1` in `DipoleGroup t f hf`. -/
theorem dipoleX_sq_mul_dipoleY_pow (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    dipoleX t f hf ^ 2 * dipoleY t f hf ^ (f.val + 1) = 1 := by
  rw [dipoleX_sq, dipoleY_pow, ← map_mul,
    show Multiplicative.ofAdd (-(f + 1)) * Multiplicative.ofAdd ((f.val + 1 : ℕ) : ZMod t) = 1
      from Multiplicative.toAdd.injective (by simp), map_one]

/-- The face generator `dipoleX t f hf` has order `dipoleFaceLen t f`. -/
theorem orderOf_dipoleX (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    orderOf (dipoleX t f hf) = dipoleFaceLen t f := by
  have hord2 : orderOf (dipoleX t f hf ^ 2) = t / Nat.gcd (f.val + 1) t := by
    rw [eq_inv_of_mul_eq_one_left (dipoleX_sq_mul_dipoleY_pow t f hf), orderOf_inv,
      orderOf_pow' _ (Nat.succ_ne_zero _), orderOf_dipoleY, Nat.gcd_comm]
  have heven : 2 ∣ orderOf (dipoleX t f hf) := by
    have h := congrArg (SemidirectProduct.rightHom :
      DipoleGroup t f hf →* Multiplicative (ZMod 2)) (pow_orderOf_eq_one (dipoleX t f hf))
    rw [map_pow, map_one, show SemidirectProduct.rightHom (dipoleX t f hf) =
      Multiplicative.ofAdd (1 : ZMod 2) from by rw [dipoleX_eq]; rfl] at h
    simpa [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] using
      orderOf_dvd_of_pow_eq_one (G := Multiplicative (ZMod 2)) h
  rw [orderOf_pow' (dipoleX t f hf) two_ne_zero, Nat.gcd_eq_right heven] at hord2
  rw [dipoleFaceLen, Nat.mul_div_assoc 2 (Nat.gcd_dvd_right (f.val + 1) t), ← hord2,
    Nat.mul_div_cancel' heven]

/-- Conjugation relation `z * y * z⁻¹ = y ^ f.val` in `DipoleGroup t f hf`. -/
theorem conj_dipoleZ_dipoleY (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    dipoleZ t f hf * dipoleY t f hf * (dipoleZ t f hf)⁻¹ = dipoleY t f hf ^ f.val := by
  rw [dipoleY_pow]
  change SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) *
      SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod t)) * (dipoleZ t f hf)⁻¹ = _
  rw [show (dipoleZ t f hf)⁻¹ = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ from
    (map_inv SemidirectProduct.inr _).symm, ← SemidirectProduct.inl_aut]
  congr 1; exact Multiplicative.toAdd.injective (by
    rw [dipoleAct_one_toAdd, toAdd_ofAdd, toAdd_ofAdd, mul_one, ZMod.natCast_zmod_val])

private lemma zpowers_dipoleY_eq_ker (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    Subgroup.zpowers (dipoleY t f hf) = (SemidirectProduct.rightHom :
      DipoleGroup t f hf →* Multiplicative (ZMod 2)).ker := by
  ext g; simp only [MonoidHom.mem_ker]; refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [map_zpow]; exact one_zpow k
  · rw [show g = dipoleY t f hf ^ g.left.toAdd.val by
      rw [dipoleY_pow]; exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) hg]
    exact pow_mem (Subgroup.mem_zpowers _) _

/-- `dipoleY t f hf` and `dipoleZ t f hf` generate `DipoleGroup t f hf`. -/
theorem closure_dipoleY_dipoleZ_eq_top (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    Subgroup.closure {dipoleY t f hf, dipoleZ t f hf} = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [← SemidirectProduct.inl_left_mul_inr_right g]
  refine mul_mem ?_ ?_
  · rw [show SemidirectProduct.inl g.left = dipoleY t f hf ^ g.left.toAdd.val by
      rw [dipoleY_pow]; exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) rfl]
    exact pow_mem (Subgroup.subset_closure (by simp)) _
  · rcases zmod2_cases g.right.toAdd with h0 | h1
    · rw [show g.right = 1 from Multiplicative.toAdd.injective h0, map_one]; exact one_mem _
    · rw [show g.right = Multiplicative.ofAdd (1 : ZMod 2) from Multiplicative.toAdd.injective h1]
      exact Subgroup.subset_closure (Or.inr rfl)

private noncomputable def dipolePresHom (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    PresentedGroup (dipoleRelators t f) →* DipoleGroup t f hf :=
  dipoleLift (dipoleX t f hf) (dipoleY t f hf)
    (by simpa [orderOf_dipoleX t f hf] using pow_orderOf_eq_one (dipoleX t f hf))
    (by simpa [orderOf_dipoleY t f hf] using pow_orderOf_eq_one (dipoleY t f hf))
    (by rw [dipoleX_mul_dipoleY, dipoleZ_sq]) (dipoleX_sq_mul_dipoleY_pow t f hf)

/-- Presentation isomorphism `PresentedGroup (dipoleRelators t f) ≃* DipoleGroup t f hf`
realizing `\eqref{eq:q=2}` with `0 ↦ dipoleX` and `1 ↦ dipoleY`. -/
noncomputable def dipolePresEquiv (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    PresentedGroup (dipoleRelators t f) ≃* DipoleGroup t f hf := by
  let Φ := dipolePresHom t f hf
  have hΦ0 : Φ (PresentedGroup.of 0) = dipoleX t f hf := dipoleLift_of_zero ..
  have hΦ1 : Φ (PresentedGroup.of 1) = dipoleY t f hf := dipoleLift_of_one ..
  have hsurj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_dipoleY_dipoleZ_eq_top t f hf,
      Subgroup.closure_le]
    rintro g (rfl | rfl); exacts [⟨PresentedGroup.of 1, hΦ1⟩,
      ⟨PresentedGroup.of 0 * PresentedGroup.of 1, by rw [map_mul, hΦ0, hΦ1, dipoleX_mul_dipoleY]⟩]
  let gx : PresentedGroup (dipoleRelators t f) := PresentedGroup.of 0
  let gy : PresentedGroup (dipoleRelators t f) := PresentedGroup.of 1
  let gz : PresentedGroup (dipoleRelators t f) := gx * gy
  have hyt : gy ^ t = 1 := by
    have h := PresentedGroup.one_of_mem (rels := dipoleRelators t f) (x := FreeGroup.of 1 ^ t)
      (by simp [dipoleRelators])
    rwa [map_pow] at h
  have hz2 : gz ^ 2 = 1 := by
    have h := PresentedGroup.one_of_mem (rels := dipoleRelators t f)
      (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 2) (by simp [dipoleRelators])
    rwa [map_pow, map_mul] at h
  have hx2y : gx ^ 2 * gy ^ (f.val + 1) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := dipoleRelators t f)
      (x := FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ (f.val + 1)) (by simp [dipoleRelators])
    rwa [map_mul, map_pow, map_pow] at h
  have hconj : gz * gy * gz⁻¹ ∈ Subgroup.zpowers gy := by
    rw [show gz * gy * gz⁻¹ = gy ^ f.val by
      rw [show gz * gy * gz⁻¹ = gy⁻¹ * (gy * gz ^ 2 * gy⁻¹) * (gx ^ 2)⁻¹ by
          simp only [gz, sq]; group,
        hz2, mul_one, mul_inv_cancel, mul_one, inv_eq_of_mul_eq_one_right hx2y, pow_succ',
        inv_mul_cancel_left]]
    exact pow_mem (Subgroup.mem_zpowers gy) f.val
  have hgen : Subgroup.closure {gy, gz} = ⊤ := eq_top_iff.mpr fun g _ ↦
    PresentedGroup.generated_by (dipoleRelators t f) _ (fun j ↦ by
      fin_cases j
      · change gx ∈ _; rw [show gx = gz * gy⁻¹ from (mul_inv_cancel_right gx gy).symm]
        exact mul_mem (Subgroup.subset_closure (by simp))
          (inv_mem (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp [gy])) g
  have ⟨_, hle⟩ := card_le_of_mul_two_gen (Nat.pos_of_ne_zero (NeZero.ne t)) hyt hz2 hconj hgen
  exact MulEquiv.ofBijective Φ
    (hsurj.bijective_of_nat_card_le (hle.trans (card_dipoleGroup t f hf).symm.le))

/-- `dipolePresEquiv` sends the first generator `0` to `dipoleX`. -/
@[simp] theorem dipolePresEquiv_of_zero (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    dipolePresEquiv t f hf (PresentedGroup.of 0) = dipoleX t f hf :=
  show dipolePresHom t f hf (PresentedGroup.of 0) = _ from dipoleLift_of_zero ..

/-- `dipolePresEquiv` sends the second generator `1` to `dipoleY`. -/
@[simp] theorem dipolePresEquiv_of_one (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    dipolePresEquiv t f hf (PresentedGroup.of 1) = dipoleY t f hf :=
  show dipolePresHom t f hf (PresentedGroup.of 1) = _ from dipoleLift_of_one ..

/-- Canonical orientably-regular embedding of the $t$-dipole $K_2^{(t)}$ indexed by
`f : ZMod t` with `f ^ 2 = 1`. -/
@[expose] def dipoleMap (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) : RibbonGraph.{0} :=
  let _ : Fintype (DipoleGroup t f hf) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  RibbonGraph.cayleyMap (dipoleY t f hf) (dipoleZ t f hf)
    (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf)

/-- `dipoleMap t f hf` is an orientably-regular embedding of `K_2^{(t)}`. -/
theorem isOrientablyRegularCompleteMultigraph_dipoleMap (t : ℕ) [NeZero t] (f : ZMod t)
    (hf : f ^ 2 = 1) :
    IsOrientablyRegularCompleteMultigraph (dipoleMap t f hf) 2 t :=
  isOrientablyRegularCompleteMultigraph_cayleyMap_of_cosets (dipoleZ_ne_one t f hf)
    (dipoleZ_sq t f hf) (closure_dipoleY_dipoleZ_eq_top t f hf) le_rfl
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne t)) (by simpa using card_dipoleGroup t f hf)
    (by simpa using orderOf_dipoleY t f hf)
    (by rw [show 2 - 1 = 1 by decide, pow_one, zpowers_dipoleY_eq_ker]
        exact MonoidHom.normal_ker _)
    (by rw [zpowers_dipoleY_eq_ker, MonoidHom.mem_ker]
        intro h; exact one_ne_zero (congrArg Multiplicative.toAdd h : (1 : ZMod 2) = 0))
    (fun m₁ m₂ hm₁ hm₂ _ ↦ by omega)

/-- `dipoleMap t f hf` has Schläfli type `{dipoleFaceLen t f, t}`. -/
theorem schlafliType_dipoleMap (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    SchlafliType (dipoleMap t f hf) (dipoleFaceLen t f) t := by
  have hS := schlafliType_cayleyMap (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf)
    (closure_dipoleY_dipoleZ_eq_top t f hf)
  rwa [show dipoleZ t f hf * (dipoleY t f hf)⁻¹ = dipoleX t f hf from rfl,
    orderOf_dipoleX t f hf, orderOf_dipoleY t f hf] at hS

/-- The combinatorial genus of `dipoleMap t f hf` is `(t - Nat.gcd (f.val + 1) t) / 2`. -/
theorem genus_dipoleMap (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    (dipoleMap t f hf).genus = (t - Nat.gcd (f.val + 1) t) / 2 := by
  have hM := isOrientablyRegularCompleteMultigraph_dipoleMap t f hf
  have hE := two_mul_edgeCount_eq_of_completeMultigraph hM.2
  have hg_dvd : Nat.gcd (f.val + 1) t ∣ t := Nat.gcd_dvd_right (f.val + 1) t
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hF_mul : (dipoleMap t f hf).faceCount * dipoleFaceLen t f = 2 * t := by
    have h := RibbonGraph.faceCount_cayleyMap_mul_orderOf (dipoleY t f hf) (dipoleZ t f hf)
      (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf)
    rw [← Nat.card_eq_fintype_card, card_dipoleGroup t f hf] at h
    simpa [dipoleMap, ← orderOf_dipoleX t f hf, dipoleX] using h
  have hfl_mul : Nat.gcd (f.val + 1) t * dipoleFaceLen t f = 2 * t :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right hg_dvd 2)
  have hF : (dipoleMap t f hf).faceCount = Nat.gcd (f.val + 1) t := Nat.eq_of_mul_eq_mul_right
    (by by_contra h0; rw [show dipoleFaceLen t f = 0 by omega, mul_zero] at hfl_mul; omega)
    (hF_mul.trans hfl_mul.symm)
  have hχ := hM.1.isConnected.two_sub_two_mul_genus
  rw [RibbonGraph.eulerChar_def, hM.2.1, hF] at hχ
  have := Nat.le_of_dvd ht_pos hg_dvd; omega

/-- Two dipole maps `dipoleMap t f₁ hf₁` and `dipoleMap t f₂ hf₂` are isomorphic iff `f₁ = f₂`. -/
theorem dipoleMap_iso_iff (t : ℕ) [NeZero t] {f₁ f₂ : ZMod t}
    (hf₁ : f₁ ^ 2 = 1) (hf₂ : f₂ ^ 2 = 1) :
    Nonempty ((dipoleMap t f₁ hf₁).Iso (dipoleMap t f₂ hf₂)) ↔ f₁ = f₂ := by
  refine ⟨fun hiso ↦ ?_, by rintro rfl; exact ⟨RibbonGraph.Iso.refl _⟩⟩
  obtain ⟨φ, hy, hz⟩ := (cayleyMap_iso_iff (dipoleZ_ne_one t f₁ hf₁) (dipoleZ_sq t f₁ hf₁)
    (closure_dipoleY_dipoleZ_eq_top t f₁ hf₁) (dipoleZ_ne_one t f₂ hf₂)
    (dipoleZ_sq t f₂ hf₂)).mp hiso
  have hconj := congrArg φ (conj_dipoleZ_dipoleY t f₁ hf₁)
  rw [map_mul, map_mul, map_inv, map_pow, hy, hz, conj_dipoleZ_dipoleY t f₂ hf₂] at hconj
  have hord := orderOf_dipoleY t f₂ hf₂
  exact ZMod.val_injective t
    (pow_injOn_Iio_orderOf (hord.symm ▸ f₂.val_lt) (hord.symm ▸ f₁.val_lt) hconj).symm

/-- Every orientably-regular embedding of `K_2^{(t)}` is isomorphic to `dipoleMap t f hf` for
some `f : ZMod t` satisfying `f ^ 2 = 1`. -/
theorem dipole_exists_iso {M : RibbonGraph.{0}} {t : ℕ} [NeZero t]
    (hM : IsOrientablyRegularCompleteMultigraph M 2 t) :
    ∃ (f : ZMod t) (hf : f ^ 2 = 1), Nonempty (M.Iso (dipoleMap t f hf)) := by
  classical
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  let y := M.vertexGen hM.1 d₀; let z := M.edgeInv hM.1 d₀
  have hord : orderOf y = t := by simpa using orderOf_vertexGen_eq_of_completeMultigraph hM d₀
  have hN : (Subgroup.zpowers y).Normal := by simpa using normal_zpowers_vertexGen_pow hM d₀
  have hz_sq : z ^ 2 = 1 := M.edgeInv_sq hM.1 d₀
  have hyt : y ^ t = 1 := hord ▸ pow_orderOf_eq_one y
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hN.conj_mem y (Subgroup.mem_zpowers y) z)
  let f : ZMod t := (k : ZMod t)
  have hconj : z * y * z⁻¹ = y ^ f.val := by
    have hdvd : (t : ℤ) ∣ (f.val : ℤ) - k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [f]
    rw [← hk, ← zpow_natCast]
    exact (zpow_eq_zpow_iff_modEq.mpr (Int.modEq_iff_dvd.mpr
      (by rw [hord]; simpa using dvd_neg.mpr hdvd))).symm
  have hf : f ^ 2 = 1 := by
    have hsq : y ^ (f.val ^ 2) = y ^ 1 := by
      rw [pow_one, sq, pow_mul, ← hconj, conj_pow, ← hconj,
        show z * (z * y * z⁻¹) * z⁻¹ = z ^ 2 * y * (z ^ 2)⁻¹ by rw [sq]; group, hz_sq]; simp
    have hmod := pow_eq_pow_iff_modEq.mp hsq; rw [hord] at hmod
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  let fL : Multiplicative (ZMod t) →* M.Aut :=
    { toFun := fun a ↦ y ^ a.toAdd.val, map_one' := by simp
      map_mul' := fun a b ↦ by rw [toAdd_mul, ZMod.val_add, pow_mod_eq_of_pow_eq_one hyt, pow_add] }
  let fR : Multiplicative (ZMod 2) →* M.Aut :=
    { toFun := fun ε ↦ z ^ ε.toAdd.val, map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, ZMod.val_add, pow_mod_eq_of_pow_eq_one hz_sq, pow_add] }
  let Φ : DipoleGroup t f hf →* M.Aut := SemidirectProduct.lift fL fR fun ε ↦ by
    apply MonoidHom.ext; intro a; rcases zmod2_cases ε.toAdd with h0 | h1
    · rw [show ε = 1 from Multiplicative.toAdd.injective h0]; simp
    · rw [show ε = Multiplicative.ofAdd (1 : ZMod 2) from Multiplicative.toAdd.injective h1]
      change y ^ (dipoleAct t f hf (Multiplicative.ofAdd (1 : ZMod 2)) a).toAdd.val =
        z ^ (1 : ZMod 2).val * y ^ a.toAdd.val * (z ^ (1 : ZMod 2).val)⁻¹
      rw [dipoleAct_one_toAdd, show (1 : ZMod 2).val = 1 by decide, pow_one, ← conj_pow, hconj,
        ← pow_mul, mul_comm f.val]
      change y ^ (f * a.toAdd).val = y ^ (a.toAdd.val * f.val)
      rw [ZMod.val_mul, pow_mod_eq_of_pow_eq_one hyt, mul_comm a.toAdd.val]
  have hΦy : Φ (dipoleY t f hf) = y := by
    rw [dipoleY, SemidirectProduct.lift_inl]; change y ^ (1 : ZMod t).val = y
    by_cases ht1 : t = 1
    · subst ht1; simp [orderOf_eq_one_iff.mp hord]
    · rw [@ZMod.val_one t ⟨Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne t)) (Ne.symm ht1)⟩,
        pow_one]
  have hΦz : Φ (dipoleZ t f hf) = z := by
    rw [dipoleZ, SemidirectProduct.lift_inr]; change z ^ (1 : ZMod 2).val = z
    rw [show (1 : ZMod 2).val = 1 by decide, pow_one]
  have hsurj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← M.closure_vertexGen_edgeInv_eq_top hM.1 d₀,
      Subgroup.closure_le]
    rintro g (rfl | rfl); exacts [⟨dipoleY t f hf, hΦy⟩, ⟨dipoleZ t f hf, hΦz⟩]
  let e : DipoleGroup t f hf ≃* M.Aut := MulEquiv.ofBijective Φ (hsurj.bijective_of_nat_card_le
    (by have hcard : Nat.card M.Aut = 2 * t := by simpa using card_aut_eq_of_completeMultigraph hM
        rw [card_dipoleGroup t f hf, hcard]))
  obtain ⟨g⟩ := (cayleyMap_iso_iff (M.edgeInv_ne_one hM.1 d₀) hz_sq
    (M.closure_vertexGen_edgeInv_eq_top hM.1 d₀) (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf)).mpr
    ⟨e.symm, e.symm_apply_eq.mpr hΦy.symm, e.symm_apply_eq.mpr hΦz.symm⟩
  exact ⟨f, hf, ⟨(isoCayleyMap hM.1 d₀).trans g⟩⟩

/-- Bijection between isomorphism classes of orientably-regular $t$-dipole maps and square roots
of unity in `ZMod t`. -/
noncomputable def dipole_class_equiv (t : ℕ) [NeZero t] :
    CompleteMultigraphMapClass 2 t ≃ { f : ZMod t // f ^ 2 = 1 } := by
  let g : { f : ZMod t // f ^ 2 = 1 } → CompleteMultigraphMapClass 2 t := fun x ↦
    Quotient.mk (CompleteMapSetoid 2 t)
      ⟨dipoleMap t x.1 x.2, isOrientablyRegularCompleteMultigraph_dipoleMap t x.1 x.2⟩
  exact (Equiv.ofBijective g
    ⟨fun x₁ x₂ h ↦ Subtype.ext
        ((dipoleMap_iso_iff t x₁.2 x₂.2).mp ((completeMultigraphMapClass_eq_iff _ _).mp h)),
     fun q ↦ Quotient.inductionOn q fun ⟨_, hM⟩ ↦ by
        obtain ⟨f, hf, ⟨iso⟩⟩ := dipole_exists_iso hM
        exact ⟨⟨f, hf⟩, (completeMultigraphMapClass_eq_iff _ _).mpr ⟨iso.symm⟩⟩⟩).symm

/-- Exact enumeration of orientably-regular embeddings of the $t$-dipole $K_2^{(t)}$. -/
theorem card_completeMultigraphMapClass_two (t : ℕ) [NeZero t] :
    Nat.card (CompleteMultigraphMapClass 2 t) =
      2 ^ ((t.primeFactors.filter (· ≠ 2)).card +
        if 8 ∣ t then 2 else if 4 ∣ t then 1 else 0) := by
  rw [Nat.card_congr (dipole_class_equiv t), Nat.card_eq_fintype_card, card_sq_eq_one_zmod t]

/-- Every orientably-regular embedding of the $t$-dipole is reflexible. -/
theorem isReflexible_dipoleMap (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    (dipoleMap t f hf).IsReflexible := by
  let ψ : MulAut (DipoleGroup t f hf) :=
    { toFun := fun g ↦ ⟨g.left⁻¹, g.right⟩, invFun := fun g ↦ ⟨g.left⁻¹, g.right⟩
      left_inv := fun g ↦ SemidirectProduct.ext (inv_inv g.left) rfl
      right_inv := fun g ↦ SemidirectProduct.ext (inv_inv g.left) rfl
      map_mul' := fun a b ↦ SemidirectProduct.ext (by
        simp only [SemidirectProduct.mul_left, map_inv]; rw [mul_inv_rev, mul_comm]) rfl }
  refine isReflexible_cayleyMap_of_mulAut_inv (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf)
    (closure_dipoleY_dipoleZ_eq_top t f hf) ψ
    (SemidirectProduct.ext (by simp [ψ, dipoleY]) (by
      change (1 : Multiplicative (ZMod 2)) = (dipoleY t f hf)⁻¹.right
      rw [dipoleY, SemidirectProduct.inv_right, SemidirectProduct.right_inl, inv_one]))
    (SemidirectProduct.ext (by simp [ψ, dipoleZ]) rfl)

/-- Self-duality characterization for $t$-dipole maps (Section 7): `dipoleMap t f hf` is
self-dual iff either `t` is even and `f = 1`, or `8 ∣ t` and `f = 1 + (t / 2 : ℕ)`. -/
theorem isSelfDual_dipoleMap_iff (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    IsSelfDual (dipoleMap t f hf) ↔
      (Even t ∧ f = 1) ∨ (8 ∣ t ∧ f = 1 + (t / 2 : ℕ)) := by
  let M := dipoleMap t f hf; let x := dipoleX t f hf; let y := dipoleY t f hf
  let z := dipoleZ t f hf
  have hM : M.IsRegular := (isOrientablyRegularCompleteMultigraph_dipoleMap t f hf).1
  let e : M.Aut ≃* DipoleGroup t f hf := RibbonGraph.autMulEquivCayleyMap y z
    (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf) (closure_dipoleY_dipoleZ_eq_top t f hf)
  have hfg : e (M.faceGen hM (1 : DipoleGroup t f hf)) = x :=
    RibbonGraph.autMulEquivCayleyMap_faceGen ..
  have hvg : e (M.vertexGen hM (1 : DipoleGroup t f hf)) = y :=
    RibbonGraph.autMulEquivCayleyMap_vertexGen ..
  have hfg' : e.symm x = M.faceGen hM (1 : DipoleGroup t f hf) := e.symm_apply_eq.mpr hfg.symm
  have hvg' : e.symm y = M.vertexGen hM (1 : DipoleGroup t f hf) := e.symm_apply_eq.mpr hvg.symm
  have hswap : IsSelfDual M ↔ ∃ φ : MulAut (DipoleGroup t f hf), φ x = y ∧ φ y = x := by
    rw [isSelfDual_iff_exists_mulAut_swap hM (1 : DipoleGroup t f hf)]
    refine ⟨fun ⟨φ, h1, h2⟩ ↦ ⟨(e.symm.trans φ).trans e,
        by change e (φ (e.symm x)) = _; rw [hfg', h1, hvg],
        by change e (φ (e.symm y)) = _; rw [hvg', h2, hfg]⟩,
      fun ⟨φ, h1, h2⟩ ↦ ⟨(e.trans φ).trans e.symm,
        by change e.symm (φ (e _)) = _; rw [hfg, h1, hvg'],
        by change e.symm (φ (e _)) = _; rw [hvg, h2, hfg']⟩⟩
  rw [hswap]; have ht_pos : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  constructor
  · rintro ⟨φ, hφx, hφy⟩
    have hfl_eq : dipoleFaceLen t f = t := by
      rw [← orderOf_dipoleX t f hf, ← φ.orderOf_eq, hφx, orderOf_dipoleY t f hf]
    have hg_eq2 : Nat.gcd (f.val + 1) t = 2 := Nat.eq_of_mul_eq_mul_right ht_pos <|
      (congrArg (Nat.gcd (f.val + 1) t * ·) hfl_eq.symm).trans
        (Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2))
    obtain ⟨k, hk⟩ := hg_eq2 ▸ Nat.gcd_dvd_right (f.val + 1) t
    obtain ⟨m, hm⟩ := hg_eq2 ▸ Nat.gcd_dvd_left (f.val + 1) t
    have hm_ge1 : 1 ≤ m := by omega
    have hm_le : m ≤ k := by have := f.val_lt; omega
    have hcop : Nat.Coprime m k := by
      have : 2 * Nat.gcd m k = 2 := by rw [← Nat.gcd_mul_left, ← hm, ← hk]; exact hg_eq2
      rw [Nat.Coprime]; omega
    have hfk : k ∣ 2 * (m - 1) := by
      have h1le : 1 ≤ f.val ^ 2 := by nlinarith
      have hdvd : t ∣ f.val ^ 2 - 1 := (Nat.modEq_iff_dvd' h1le).mp
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hf : ((f.val ^ 2 : ℕ) : ZMod t) =
          ((1 : ℕ) : ZMod t))).symm
      have hfac : f.val ^ 2 - 1 = 4 * m * (m - 1) := by
        zify [h1le, hm_ge1, show 1 ≤ 2 * m by omega]
        rw [show f.val = 2 * m - 1 by omega]; push_cast [show 1 ≤ 2 * m by omega]; ring
      exact hcop.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left two_ne_zero).mp
        (by rw [← hk, show 2 * (m * (2 * (m - 1))) = 4 * m * (m - 1) by ring, ← hfac]; exact hdvd))
    have hswap_rel := congrArg φ (dipoleX_sq_mul_dipoleY_pow t f hf)
    rw [map_mul, map_pow, map_pow, map_one, hφx, hφy] at hswap_rel
    have hy2_eq : y ^ 2 = y ^ ((f.val + 1) * m) := by
      have hx2 := eq_inv_of_mul_eq_one_left (dipoleX_sq_mul_dipoleY_pow t f hf)
      have hxm : x ^ (f.val + 1) = (y ^ ((f.val + 1) * m))⁻¹ := by
        conv_lhs => rw [hm]; rw [pow_mul, hx2, inv_pow, ← pow_mul]
      rw [hxm] at hswap_rel; exact eq_of_mul_inv_eq_one hswap_rel
    have hk_m2 : k ∣ (m - 1) * (m + 1) := by
      have hmod := pow_eq_pow_iff_modEq.mp hy2_eq; rw [orderOf_dipoleY t f hf] at hmod
      have hdvd : t ∣ (f.val + 1) * m - 2 := (Nat.modEq_iff_dvd' (by nlinarith)).mp hmod
      have hsub : (f.val + 1) * m - 2 = 2 * ((m - 1) * (m + 1)) := by
        zify [show 2 ≤ (f.val + 1) * m by nlinarith, hm_ge1]
        rw [show ((f.val : ℤ) + 1) = (2 * m : ℕ) from by exact_mod_cast hm]; push_cast; ring
      exact (mul_dvd_mul_iff_left two_ne_zero).mp (by rw [← hk, ← hsub]; exact hdvd)
    obtain ⟨q, hq⟩ := hfk
    have hq_lt : q < 2 := by by_contra hge; have : 2 * k ≤ k * q := (by nlinarith); omega
    interval_cases q
    · exact Or.inl ⟨even_iff_two_dvd.mpr ⟨k, hk⟩,
        by rw [← ZMod.natCast_zmod_val f, show f.val = 1 by omega]; simp⟩
    · obtain ⟨c, hc⟩ : 2 ∣ m + 1 := by
        rw [show k = 2 * (m - 1) by omega, mul_comm] at hk_m2
        exact (mul_dvd_mul_iff_left (by omega : m - 1 ≠ 0)).mp hk_m2
      exact Or.inr ⟨⟨c - 1, by omega⟩, by
        rw [← ZMod.natCast_zmod_val f, show f.val = 1 + t / 2 by omega, Nat.cast_add, Nat.cast_one]⟩
  · intro hcase
    have hfl_and_rel : dipoleFaceLen t f = t ∧ y ^ 2 * x ^ (f.val + 1) = 1 := by
      rcases hcase with ⟨⟨k, hk⟩, rfl⟩ | ⟨⟨r, hr⟩, rfl⟩
      · have hfval : (1 : ZMod t).val = 1 := @ZMod.val_one t ⟨by omega⟩
        have hgcd : Nat.gcd ((1 : ZMod t).val + 1) t = 2 := by
          rw [hfval, show 1 + 1 = 2 by decide, Nat.gcd_eq_left ⟨k, by omega⟩]
        refine ⟨by rw [dipoleFaceLen, hgcd, Nat.mul_div_cancel_left t two_pos], ?_⟩
        have hrel := dipoleX_sq_mul_dipoleY_pow t 1 hf; rw [hfval] at hrel ⊢
        rw [show y ^ 2 * x ^ 2 = y ^ 2 * (x ^ 2 * y ^ 2) * (y ^ 2)⁻¹ by group, hrel, mul_one,
          mul_inv_cancel]
      · have hfval : (1 + (t / 2 : ℕ) : ZMod t).val = 1 + 4 * r := by
          rw [show (1 + (t / 2 : ℕ) : ZMod t) = ((1 + 4 * r : ℕ) : ZMod t) by
            rw [Nat.cast_add, Nat.cast_one, show t / 2 = 4 * r by omega],
            ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hgcd : Nat.gcd ((1 + (t / 2 : ℕ) : ZMod t).val + 1) t = 2 := by
          rw [hfval, show 1 + 4 * r + 1 = 2 * (2 * r + 1) by omega,
            show t = 2 * (4 * r) by omega, Nat.gcd_mul_left]
          have h1 := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (2 * r + 1) (4 * r)) 2)
            (Nat.gcd_dvd_right _ _)
          rw [show 2 * (2 * r + 1) - 4 * r = 2 by omega] at h1
          rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
          · rw [h, mul_one]
          · exact (Nat.not_odd_iff_even.mpr even_two
              (h ▸ Odd.of_dvd_nat ⟨r, rfl⟩ (Nat.gcd_dvd_left _ _))).elim
        refine ⟨by rw [dipoleFaceLen, hgcd, Nat.mul_div_cancel_left t two_pos], ?_⟩
        have hrel : x ^ 2 = (y ^ (2 * (2 * r + 1)))⁻¹ := by
          have h := dipoleX_sq_mul_dipoleY_pow t (1 + (t / 2 : ℕ)) hf
          rw [hfval, show 1 + 4 * r + 1 = 2 * (2 * r + 1) by omega] at h
          exact eq_inv_of_mul_eq_one_left h
        have hyt : y ^ t = 1 :=
          (congrArg (y ^ ·) (orderOf_dipoleY t _ hf)).symm.trans (pow_orderOf_eq_one y)
        rw [hfval, show 1 + 4 * r + 1 = 2 * (2 * r + 1) by omega, pow_mul, hrel, inv_pow,
          ← pow_mul, show 2 * (2 * r + 1) * (2 * r + 1) = 2 + t * (r + 1) by rw [hr]; ring,
          pow_add, pow_mul, hyt, one_pow, mul_one, mul_inv_cancel]
    let ψ : DipoleGroup t f hf →* DipoleGroup t f hf :=
      (dipoleLift y x
        (by rw [hfl_and_rel.1]
            exact (congrArg (y ^ ·) (orderOf_dipoleY t f hf)).symm.trans (pow_orderOf_eq_one y))
        (by have h := orderOf_dipoleX t f hf ▸ pow_orderOf_eq_one x; rwa [hfl_and_rel.1] at h)
        (by rw [show (y * x) ^ 2 = y * (x * y) ^ 2 * y⁻¹ by simp only [sq]; group,
              dipoleX_mul_dipoleY, dipoleZ_sq, mul_one, mul_inv_cancel])
        hfl_and_rel.2).comp (dipolePresEquiv t f hf).symm.toMonoidHom
    have hψx : ψ x = y := by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (dipolePresEquiv t f hf).symm_apply_eq.mpr
        (dipolePresEquiv_of_zero t f hf).symm, dipoleLift_of_zero]
    have hψy : ψ y = x := by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (dipolePresEquiv t f hf).symm_apply_eq.mpr
        (dipolePresEquiv_of_one t f hf).symm, dipoleLift_of_one]
    have hinv : Function.LeftInverse ψ ψ := fun g ↦ Subgroup.closure_induction
      (p := fun a _ ↦ ψ (ψ a) = a)
      (fun a ha ↦ by rcases ha with rfl | rfl
                     · rw [hψy, hψx]
                     · rw [← dipoleX_mul_dipoleY t f hf, map_mul, hψx, hψy, map_mul, hψy, hψx])
      (by simp) (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, ha, hb])
      (fun a _ ha ↦ by rw [map_inv, map_inv, ha])
      (closure_dipoleY_dipoleZ_eq_top t f hf ▸ Subgroup.mem_top g)
    exact ⟨{ ψ with invFun := ψ, left_inv := hinv, right_inv := hinv }, hψx, hψy⟩

/-- Every coprime rotational power (Wilson operator) preserves `dipoleMap t f hf` up to
isomorphism. -/
theorem rotPower_dipoleMap_iso (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1)
    {j : ℕ} (hj : Nat.Coprime j t) :
    Nonempty ((rotPower (dipoleMap t f hf) j).Iso (dipoleMap t f hf)) := by
  let u : (ZMod t)ˣ := ZMod.unitOfCoprime j hj
  let ψ : MulAut (DipoleGroup t f hf) :=
    { toFun := fun g ↦ ⟨Multiplicative.ofAdd ((u : ZMod t) * g.left.toAdd), g.right⟩
      invFun := fun g ↦ ⟨Multiplicative.ofAdd (((u⁻¹ : (ZMod t)ˣ) : ZMod t) * g.left.toAdd),
        g.right⟩
      left_inv := fun g ↦ SemidirectProduct.ext (Multiplicative.toAdd.injective (by
        simp [← mul_assoc])) rfl
      right_inv := fun g ↦ SemidirectProduct.ext (Multiplicative.toAdd.injective (by
        simp [← mul_assoc])) rfl
      map_mul' := fun a b ↦ SemidirectProduct.ext (Multiplicative.toAdd.injective <| by
        change (u : ZMod t) * (a.left.toAdd + (dipoleAct t f hf a.right b.left).toAdd) =
          (u : ZMod t) * a.left.toAdd +
            (dipoleAct t f hf a.right (Multiplicative.ofAdd ((u : ZMod t) * b.left.toAdd))).toAdd
        rw [mul_add]; congr 1; rcases zmod2_cases a.right.toAdd with h0 | h1
        · rw [show a.right = 1 from Multiplicative.toAdd.injective h0, map_one, MulAut.one_apply,
            MulAut.one_apply, toAdd_ofAdd]
        · rw [show a.right = Multiplicative.ofAdd (1 : ZMod 2) from
              Multiplicative.toAdd.injective h1,
            dipoleAct_one_toAdd, dipoleAct_one_toAdd, toAdd_ofAdd]; ring) rfl }
  have hψy : ψ (dipoleY t f hf) = dipoleY t f hf ^ j := by
    rw [dipoleY_pow]; refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
    change (u : ZMod t) * 1 = (j : ZMod t); rw [mul_one]; exact ZMod.coe_unitOfCoprime j hj
  have hψz : ψ (dipoleZ t f hf) = dipoleZ t f hf := SemidirectProduct.ext
    (Multiplicative.toAdd.injective (by
      change (u : ZMod t) * (1 : Multiplicative (ZMod t)).toAdd = 0; simp)) rfl
  refine ⟨{ dart := ψ.symm.toEquiv, map_rot := fun d ↦ ?_, map_edgeRev := fun d ↦ ?_ }⟩
  · let d' : DipoleGroup t f hf := d
    change ψ.symm (((Equiv.mulRight (dipoleY t f hf) : Equiv.Perm (DipoleGroup t f hf)) ^ j) d') =
      ψ.symm d' * dipoleY t f hf
    rw [mulRight_pow_apply, map_mul, ← hψy, ψ.symm_apply_apply]
  · let d' : DipoleGroup t f hf := d
    change ψ.symm (d' * dipoleZ t f hf) = ψ.symm d' * dipoleZ t f hf
    rw [map_mul, ψ.symm_apply_eq.mpr hψz.symm]

private lemma isComplement'_inr_zpowers_dipoleY (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    (SemidirectProduct.inr : Multiplicative (ZMod 2) →* DipoleGroup t f hf).range.IsComplement'
      (Subgroup.zpowers (dipoleY t f hf)) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]; intro g ⟨ε, hε⟩ hgY; subst hε
    rw [zpowers_dipoleY_eq_ker t f hf, MonoidHom.mem_ker] at hgY
    rw [show ε = 1 from hgY, map_one]
  · refine Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_mul.mpr
      ⟨SemidirectProduct.inr g.right, ⟨g.right, rfl⟩,
        SemidirectProduct.inl ((dipoleAct t f hf g.right)⁻¹ g.left),
        by rw [SetLike.mem_coe, zpowers_dipoleY_eq_ker t f hf, MonoidHom.mem_ker]; rfl,
        SemidirectProduct.ext (by
          simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
            SemidirectProduct.right_inr, SemidirectProduct.left_inl, one_mul]
          exact (dipoleAct t f hf g.right).apply_symm_apply g.left) (by simp)⟩

/-- Every orientably-regular $t$-dipole map is a Cayley map. -/
theorem isCayleyMap_dipoleMap (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    IsCayleyMap (dipoleMap t f hf) := by
  rw [dipoleMap, isCayleyMap_cayleyMap_iff (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf)
    (closure_dipoleY_dipoleZ_eq_top t f hf)]
  exact ⟨_, isComplement'_inr_zpowers_dipoleY t f hf⟩

/-- A $t$-dipole map `dipoleMap t f hf` is a balanced Cayley map iff `f = 1`. -/
theorem isBalancedCayleyMap_dipoleMap_iff (t : ℕ) [NeZero t] (f : ZMod t) (hf : f ^ 2 = 1) :
    IsBalancedCayleyMap (dipoleMap t f hf) ↔ f = 1 := by
  rw [dipoleMap, isBalancedCayleyMap_cayleyMap_iff (dipoleZ_ne_one t f hf) (dipoleZ_sq t f hf)
    (closure_dipoleY_dipoleZ_eq_top t f hf)]
  let y := dipoleY t f hf; let z := dipoleZ t f hf
  constructor
  · rintro ⟨K, hKN, hKcomp⟩
    obtain ⟨k, hkK, w, hwY, hkw⟩ := Set.mem_mul.mp
      (Set.eq_univ_iff_forall.mp (Subgroup.isComplement'_def.mp hKcomp).mul_eq z)
    rw [SetLike.mem_coe] at hkK hwY
    have hw_r : w.right = 1 := MonoidHom.mem_ker.mp (zpowers_dipoleY_eq_ker t f hf ▸ hwY)
    have hk_r : k.right = Multiplicative.ofAdd (1 : ZMod 2) := by
      have hr := congrArg SemidirectProduct.right hkw
      rwa [SemidirectProduct.mul_right, hw_r, mul_one] at hr
    have hYN : (Subgroup.zpowers y).Normal := zpowers_dipoleY_eq_ker t f hf ▸ MonoidHom.normal_ker _
    have hcomm1 : y * k * y⁻¹ * k⁻¹ = 1 := Subgroup.disjoint_def.mp hKcomp.disjoint
      (K.mul_mem (hKN.conj_mem k hkK y) (K.inv_mem hkK))
      (by rw [show y * k * y⁻¹ * k⁻¹ = y * (k * y⁻¹ * k⁻¹) by group]
          exact (Subgroup.zpowers _).mul_mem (Subgroup.mem_zpowers _)
            (hYN.conj_mem _ (inv_mem (Subgroup.mem_zpowers _)) k))
    have hky : k * y = y * k := by
      rw [show k * y = (y * k * y⁻¹ * k⁻¹)⁻¹ * (y * k) by group, hcomm1, inv_one, one_mul]
    have hleft := congrArg (fun g : DipoleGroup t f hf ↦ g.left.toAdd) hky
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, toAdd_mul, hk_r,
      show y = dipoleY t f hf from rfl, dipoleY, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, dipoleAct_one_toAdd, (dipoleAct t f hf).map_one,
      MulAut.one_apply, toAdd_mul, toAdd_ofAdd, mul_one, add_comm 1 k.left.toAdd] at hleft
    exact add_left_cancel hleft
  · rintro rfl
    have hact1 : ∀ ε : Multiplicative (ZMod 2), dipoleAct t 1 hf ε = 1 := fun ε ↦ by
      rcases zmod2_cases ε.toAdd with h0 | h1
      · rw [show ε = 1 from Multiplicative.toAdd.injective h0, map_one]
      · rw [show ε = Multiplicative.ofAdd (1 : ZMod 2) from Multiplicative.toAdd.injective h1]
        ext x; exact Multiplicative.toAdd.injective (by rw [dipoleAct_one_toAdd, one_mul]; rfl)
    refine ⟨(SemidirectProduct.inr : Multiplicative (ZMod 2) →* DipoleGroup t 1 hf).range,
      ⟨fun x ⟨ε, hε⟩ g ↦ ?_⟩, isComplement'_inr_zpowers_dipoleY t 1 hf⟩
    subst hε; refine ⟨ε, SemidirectProduct.ext
      (by simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hact1]) ?_⟩
    change ε = (g * SemidirectProduct.inr ε * g⁻¹).right
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
      SemidirectProduct.inv_right, mul_comm g.right ε, mul_assoc, mul_inv_cancel, mul_one]

end Dipole

/-! ### Part 2: $q = 3$ ($K_3^{(t)}$ and Table 2 `J:tab:3vert`) -/

section Triangle

/-- Expected face length of the unique orientably-regular embedding of `K_3^{(t)}` (`t` odd):
`t` if `3 ∣ t` and `3 * t` otherwise. -/
@[expose] def triangleFaceLen (t : ℕ) : ℕ := if 3 ∣ t then t else 3 * t

/-- Relator set for the presentation of the automorphism group of an orientably-regular embedding
of `K_3^{(t)}` (with `0 = x`, `1 = y`). -/
@[expose] def triangleRelators (t : ℕ) : Set (FreeGroup (Fin 2)) :=
  { FreeGroup.of 0 ^ triangleFaceLen t, FreeGroup.of 1 ^ (2 * t),
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 2, rcomm (FreeGroup.of 0) (FreeGroup.of 1 ^ 2),
    FreeGroup.of 0 ^ 3 * FreeGroup.of 1 ^ (3 - (t : ℤ)) }

private def triangleLift {H : Type*} [Group H] {t : ℕ} (x y : H)
    (hfl : x ^ triangleFaceLen t = 1) (hy2t : y ^ (2 * t) = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hrcomm : rcomm x (y ^ 2) = 1) (hx3y : x ^ 3 * y ^ (3 - (t : ℤ)) = 1) :
    PresentedGroup (triangleRelators t) →* H :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then x else y) <| by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;>
      simp [map_rcomm, hfl, hy2t, hxy2, hrcomm, hx3y]

@[simp] private lemma triangleLift_of_zero {H : Type*} [Group H] {t : ℕ} (x y : H)
    (hfl : x ^ triangleFaceLen t = 1) (hy2t : y ^ (2 * t) = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hrcomm : rcomm x (y ^ 2) = 1) (hx3y : x ^ 3 * y ^ (3 - (t : ℤ)) = 1) :
    triangleLift x y hfl hy2t hxy2 hrcomm hx3y (PresentedGroup.of 0) = x := by simp [triangleLift]

@[simp] private lemma triangleLift_of_one {H : Type*} [Group H] {t : ℕ} (x y : H)
    (hfl : x ^ triangleFaceLen t = 1) (hy2t : y ^ (2 * t) = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hrcomm : rcomm x (y ^ 2) = 1) (hx3y : x ^ 3 * y ^ (3 - (t : ℤ)) = 1) :
    triangleLift x y hfl hy2t hxy2 hrcomm hx3y (PresentedGroup.of 1) = y := by simp [triangleLift]

/-- Parity sign action of `Multiplicative (ZMod (2 * t))` on `Multiplicative (ZMod 3)` sending
`ofAdd j` to multiplication by `(-1) ^ j`. -/
@[expose] def triangleAct (t : ℕ) :
    Multiplicative (ZMod (2 * t)) →* MulAut (Multiplicative (ZMod 3)) :=
  (dipoleAct 3 (-1 : ZMod 3) (by decide)).comp
    (AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_mul_right 2 t) (ZMod 2)).toAddMonoidHom)

private lemma triangleAct_natCast_toAdd (t n : ℕ) (x : Multiplicative (ZMod 3)) :
    (triangleAct t (Multiplicative.ofAdd (n : ZMod (2 * t))) x).toAdd =
      (-1 : ZMod 3) ^ n * x.toAdd := by
  change (dipoleAct 3 (-1 : ZMod 3) (by decide) (Multiplicative.ofAdd
    (ZMod.castHom (dvd_mul_right 2 t) (ZMod 2) (n : ZMod (2 * t)))) x).toAdd = _
  rw [map_natCast]; rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show ((k + k : ℕ) : ZMod 2) = 0 by
      rw [← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul],
      Even.neg_one_pow ⟨k, rfl⟩, one_mul]; simp [dipoleAct]
  · rw [show ((2 * k + 1 : ℕ) : ZMod 2) = 1 by
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide]; simp,
      dipoleAct_one_toAdd, Odd.neg_one_pow ⟨k, rfl⟩]

private lemma triangleAct_inv_eq (t : ℕ) (b : Multiplicative (ZMod (2 * t))) :
    triangleAct t b⁻¹ = triangleAct t b := by
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  simp only [triangleAct, MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_inv, map_neg, hneg]

/-- Explicit semidirect-product model `C_3 ⋊ C_{2t}` of the automorphism group of an
orientably-regular embedding of `K_3^{(t)}`. -/
abbrev TriangleGroup (t : ℕ) :=
  Multiplicative (ZMod 3) ⋊[triangleAct t] Multiplicative (ZMod (2 * t))

/-- Local `Fintype` instance on `TriangleGroup t` transported from its underlying product. -/
local instance instFintypeTriangleGroup (t : ℕ) [NeZero t] : Fintype (TriangleGroup t) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Vertex-rotation generator `y` of `TriangleGroup t`. -/
@[expose] def triangleY (t : ℕ) : TriangleGroup t :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (2 * t)))

/-- Edge-reversal involution `z` of `TriangleGroup t`. -/
@[expose] def triangleZ (t : ℕ) : TriangleGroup t :=
  ⟨Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (t : ZMod (2 * t))⟩

/-- Face-rotation generator `x = z * y⁻¹` of `TriangleGroup t`. -/
@[expose] def triangleX (t : ℕ) : TriangleGroup t := triangleZ t * (triangleY t)⁻¹

private lemma triangleY_zpow (t : ℕ) (k : ℤ) :
    triangleY t ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod (2 * t))) := by
  change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (2 * t))) : TriangleGroup t) ^ k = _
  rw [← map_zpow]; congr 1; exact Multiplicative.toAdd.injective (by simp)

private lemma triangleY_pow (t n : ℕ) :
    triangleY t ^ n = SemidirectProduct.inr (Multiplicative.ofAdd (n : ZMod (2 * t))) := by
  simpa using triangleY_zpow t (n : ℤ)

private lemma triangleX_eq {t : ℕ} (ht : Odd t) :
    triangleX t = ⟨Multiplicative.ofAdd (1 : ZMod 3),
      Multiplicative.ofAdd (((t - 1 : ℕ) : ZMod (2 * t)))⟩ := by
  rw [triangleX, show (triangleY t)⁻¹ =
    SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod (2 * t))) by
      rw [triangleY, ← map_inv]; rfl]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [triangleZ]))
    (Multiplicative.toAdd.injective (by simp [triangleZ, Nat.cast_sub ht.pos, sub_eq_add_neg]))

private lemma triangleX_pow {t : ℕ} (ht : Odd t) (n : ℕ) :
    triangleX t ^ n = ⟨Multiplicative.ofAdd (n : ZMod 3),
      Multiplicative.ofAdd (((n * (t - 1) : ℕ) : ZMod (2 * t)))⟩ := by
  have hev : Even (t - 1) := by obtain ⟨k, rfl⟩ := ht; exact ⟨k, by omega⟩
  induction n with
  | zero => exact SemidirectProduct.ext (by simp) (by simp)
  | succ n ih =>
    rw [pow_succ, ih, triangleX_eq ht]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, triangleAct_natCast_toAdd,
        (hev.mul_left n).neg_one_pow, one_mul, Nat.cast_add, Nat.cast_one]
    · simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd]; push_cast; ring

/-- For `t ≥ 1` (`[NeZero t]`), the triangle group `TriangleGroup t` has cardinality `6 * t`. -/
theorem card_triangleGroup (t : ℕ) [NeZero t] : Nat.card (TriangleGroup t) = 6 * t := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := ZMod (2 * t)), ZMod.card (2 * t)]
  ring

/-- The edge involution `triangleZ t` is nontrivial. -/
theorem triangleZ_ne_one (t : ℕ) : triangleZ t ≠ 1 := fun h ↦
  one_ne_zero (congrArg (fun g : TriangleGroup t ↦ g.left.toAdd) h : (1 : ZMod 3) = 0)

/-- For odd `t`, the edge involution `triangleZ t` satisfies `z ^ 2 = 1`. -/
theorem triangleZ_sq {t : ℕ} (ht : Odd t) : triangleZ t ^ 2 = 1 := by
  rw [sq]; refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
    (Multiplicative.toAdd.injective ?_)
  · simp only [triangleZ, SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd,
      triangleAct_natCast_toAdd, ht.neg_one_pow, mul_one, add_neg_cancel,
      SemidirectProduct.one_left, toAdd_one]
  · simp only [triangleZ, SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd,
      SemidirectProduct.one_right, toAdd_one]
    rw [← two_mul, show (2 : ZMod (2 * t)) = ((2 : ℕ) : ZMod (2 * t)) from by norm_num,
      ← Nat.cast_mul, ZMod.natCast_self]

/-- `triangleX t * triangleY t = triangleZ t`. -/
theorem triangleX_mul_triangleY (t : ℕ) : triangleX t * triangleY t = triangleZ t :=
  inv_mul_cancel_right (triangleZ t) (triangleY t)

/-- For `t ≥ 1` (`[NeZero t]`), the vertex generator `triangleY t` has order `2 * t`. -/
theorem orderOf_triangleY (t : ℕ) [NeZero t] : orderOf (triangleY t) = 2 * t := by
  change orderOf (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (2 * t))) :
    TriangleGroup t) = 2 * t
  rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective,
    orderOf_ofAdd_eq_addOrderOf,
    show (1 : ZMod (2 * t)) = ((1 : ℕ) : ZMod (2 * t)) from Nat.cast_one.symm,
    ZMod.addOrderOf_coe 1 (mul_ne_zero two_ne_zero (NeZero.ne t)), Nat.gcd_one_right,
    Nat.div_one]

/-- For odd `t`, the face generator `triangleX t` has order `triangleFaceLen t`. -/
theorem orderOf_triangleX {t : ℕ} (ht : Odd t) : orderOf (triangleX t) = triangleFaceLen t := by
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  have hiff : ∀ n : ℕ, triangleX t ^ n = 1 ↔ Nat.lcm 3 t ∣ n := fun n ↦ by
    rw [triangleX_pow ht n, SemidirectProduct.ext_iff]
    change (Multiplicative.ofAdd (n : ZMod 3) = 1 ∧
        Multiplicative.ofAdd ((n * (t - 1) : ℕ) : ZMod (2 * t)) = 1) ↔ Nat.lcm 3 t ∣ n
    rw [← Multiplicative.toAdd.injective.eq_iff, ← Multiplicative.toAdd.injective.eq_iff,
      toAdd_ofAdd, toAdd_ofAdd, toAdd_one, toAdd_one, ZMod.natCast_eq_zero_iff,
      ZMod.natCast_eq_zero_iff]
    obtain ⟨k, rfl⟩ := ht
    have hcop : Nat.Coprime k (2 * k + 1) := Nat.dvd_antisymm (by
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_left k (2 * k + 1)
      obtain ⟨d, hd⟩ := Nat.gcd_dvd_right k (2 * k + 1)
      exact ⟨d - 2 * c, by zify [show 2 * c ≤ d by nlinarith]; linarith⟩) (Nat.one_dvd _)
    have h2nd : 2 * (2 * k + 1) ∣ n * (2 * k + 1 - 1) ↔ 2 * k + 1 ∣ n := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega, show n * (2 * k) = 2 * (k * n) by ring,
        mul_dvd_mul_iff_left two_ne_zero]
      exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h k⟩
    rw [h2nd, Nat.lcm_dvd_iff]
  rw [Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hiff _).mpr dvd_rfl))
      ((hiff _).mp (pow_orderOf_eq_one _)), triangleFaceLen]
  split_ifs with h3
  · exact Nat.lcm_eq_right h3
  · exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).lcm_eq_mul

/-- The relation `x ^ 3 * y ^ (3 - t) = 1` in `TriangleGroup t` for odd `t`. -/
theorem triangleX_cube_mul_triangleY_zpow {t : ℕ} (ht : Odd t) :
    triangleX t ^ 3 * triangleY t ^ (3 - (t : ℤ)) = 1 := by
  have ht1 : 1 ≤ t := ht.pos
  rw [triangleX_pow ht 3, triangleY_zpow]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective (by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one, mul_one,
      SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one]
    change ((3 : ℕ) : ZMod 3) = 0; decide)) (Multiplicative.toAdd.injective ?_)
  simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd, SemidirectProduct.right_inr,
    SemidirectProduct.one_right, toAdd_one]
  have hcast := congrArg (Int.cast (R := ZMod (2 * t)))
    (show ((3 * (t - 1) : ℕ) : ℤ) + (3 - (t : ℤ)) = ((2 * t : ℕ) : ℤ) by omega)
  rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self] at hcast

private lemma triangleY_sq_mem_center (t : ℕ) :
    triangleY t ^ 2 ∈ Subgroup.center (TriangleGroup t) := by
  rw [Subgroup.mem_center_iff]; intro g
  have hact2 : triangleAct t (Multiplicative.ofAdd ((2 : ℕ) : ZMod (2 * t))) = 1 :=
    MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (by
      rw [triangleAct_natCast_toAdd]; norm_num)
  rw [triangleY_pow]
  refine SemidirectProduct.ext ?_
    (Multiplicative.toAdd.injective (by simp [SemidirectProduct.mul_right, add_comm]))
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    map_one, mul_one, one_mul]
  change g.left = (triangleAct t (Multiplicative.ofAdd ((2 : ℕ) : ZMod (2 * t)))) g.left
  rw [hact2, MulAut.one_apply]

private lemma inr_eq_triangleY_pow (t : ℕ) [NeZero t] (b : Multiplicative (ZMod (2 * t))) :
    (SemidirectProduct.inr b : TriangleGroup t) = triangleY t ^ b.toAdd.val := by
  rw [triangleY_pow]; exact SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (by simp))

/-- The element `triangleY t ^ 2` commutes with `triangleX t`, so `rcomm x (y ^ 2) = 1`. -/
theorem rcomm_triangleX_triangleY_sq (t : ℕ) : rcomm (triangleX t) (triangleY t ^ 2) = 1 :=
  (rcomm_eq_one_iff_commute _ _).mpr
    (Subgroup.mem_center_iff.mp (triangleY_sq_mem_center t) (triangleX t))

/-- `triangleY t` and `triangleZ t` generate `TriangleGroup t` when `t` is odd. -/
theorem closure_triangleY_triangleZ_eq_top {t : ℕ} (ht : Odd t) :
    Subgroup.closure {triangleY t, triangleZ t} = ⊤ := by
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  set S := Subgroup.closure {triangleY t, triangleZ t}
  have hyS : triangleY t ∈ S := Subgroup.subset_closure (by simp)
  have hinl1 : SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) ∈ S := by
    rw [show SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3)) =
      triangleZ t * (triangleY t) ^ (-(t : ℤ)) by
        rw [triangleY_zpow]; exact (SemidirectProduct.ext (by simp [triangleZ])
          (Multiplicative.toAdd.injective (by simp [triangleZ]))).symm]
    exact S.mul_mem (Subgroup.subset_closure (by simp)) (S.zpow_mem hyS _)
  rw [eq_top_iff]; intro g _; rw [← SemidirectProduct.inl_left_mul_inr_right g]
  refine S.mul_mem ?_ (by rw [inr_eq_triangleY_pow]; exact S.pow_mem hyS _)
  rw [show SemidirectProduct.inl g.left = (SemidirectProduct.inl (Multiplicative.ofAdd
      (1 : ZMod 3)) : TriangleGroup t) ^ g.left.toAdd.val by
    rw [← map_pow]; congr 1; exact Multiplicative.toAdd.injective (by simp)]
  exact S.pow_mem hinl1 _

private noncomputable def trianglePresHom {t : ℕ} (ht : Odd t) :
    PresentedGroup (triangleRelators t) →* TriangleGroup t :=
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  triangleLift (triangleX t) (triangleY t)
    (by simpa [orderOf_triangleX ht] using pow_orderOf_eq_one (triangleX t))
    (by simpa [orderOf_triangleY t] using pow_orderOf_eq_one (triangleY t))
    (by rw [triangleX_mul_triangleY, triangleZ_sq ht])
    (rcomm_triangleX_triangleY_sq t) (triangleX_cube_mul_triangleY_zpow ht)

/-- Presentation isomorphism `PresentedGroup (triangleRelators t) ≃* TriangleGroup t` for odd `t`,
sending `0 ↦ triangleX t` and `1 ↦ triangleY t`. -/
noncomputable def trianglePresEquiv {t : ℕ} (ht : Odd t) :
    PresentedGroup (triangleRelators t) ≃* TriangleGroup t := by
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  let Φ := trianglePresHom ht
  have hΦ0 : Φ (PresentedGroup.of 0) = triangleX t := by
    simp only [Φ, trianglePresHom, triangleLift_of_zero]
  have hΦ1 : Φ (PresentedGroup.of 1) = triangleY t := by
    simp only [Φ, trianglePresHom, triangleLift_of_one]
  have hsurj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_triangleY_triangleZ_eq_top ht,
      Subgroup.closure_le]
    rintro g (rfl | rfl); exacts [⟨PresentedGroup.of 1, hΦ1⟩,
      ⟨PresentedGroup.of 0 * PresentedGroup.of 1,
        by rw [map_mul, hΦ0, hΦ1, triangleX_mul_triangleY]⟩]
  let gx : PresentedGroup (triangleRelators t) := PresentedGroup.of 0
  let gy : PresentedGroup (triangleRelators t) := PresentedGroup.of 1
  have hy2t : gy ^ (2 * t) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := triangleRelators t)
      (x := FreeGroup.of 1 ^ (2 * t)) (by simp [triangleRelators])
    rwa [map_pow] at h
  have hxy2 : (gx * gy) ^ 2 = 1 := by
    have h := PresentedGroup.one_of_mem (rels := triangleRelators t)
      (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 2) (by simp [triangleRelators])
    rwa [map_pow, map_mul] at h
  have hcomm : Commute gx (gy ^ 2) := by
    have h := PresentedGroup.one_of_mem (rels := triangleRelators t)
      (x := rcomm (FreeGroup.of 0) (FreeGroup.of 1 ^ 2)) (by simp [triangleRelators])
    rwa [map_rcomm, map_pow, rcomm_eq_one_iff_commute] at h
  have hx3y : gx ^ 3 * gy ^ (3 - (t : ℤ)) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := triangleRelators t)
      (x := FreeGroup.of 0 ^ 3 * FreeGroup.of 1 ^ (3 - (t : ℤ))) (by simp [triangleRelators])
    rwa [map_mul, map_pow, map_zpow] at h
  set N : Subgroup (PresentedGroup (triangleRelators t)) := Subgroup.zpowers (gy ^ 2)
  have _ : N.Normal := Subgroup.normal_of_le_center <| by
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]; intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp <| PresentedGroup.generated_by
      (triangleRelators t) (Subgroup.centralizer {gy ^ 2}) (fun j ↦ by
        fin_cases j <;> rw [Subgroup.mem_centralizer_singleton_iff]
        · exact hcomm.eq
        · exact ((Commute.refl gy).pow_right 2).eq.symm) g
  have hN_fin_le : Finite N ∧ Nat.card N ≤ t := by
    let ψN : Fin t → N := fun k ↦ ⟨(gy ^ 2) ^ k.val, pow_mem (Subgroup.mem_zpowers _) _⟩
    have hψN : Function.Surjective ψN := fun ⟨_, hw⟩ ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      exact ⟨⟨(m % (t : ℤ)).toNat, emod_toNat_lt ht.pos m⟩,
        Subtype.ext (zpow_eq_pow_mod_of_pow_eq_one ht.pos (by rw [← pow_mul, hy2t]) m).symm⟩
    exact ⟨Finite.of_surjective ψN hψN,
      by simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective ψN hψN⟩
  let q := QuotientGroup.mk' N; let u := q gx; let v := q gy
  have hv2 : v ^ 2 = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact Subgroup.mem_zpowers _
  have huv2 : (u * v) ^ 2 = 1 := by rw [← map_mul, ← map_pow, hxy2, map_one]
  have hu3 : u ^ 3 = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; obtain ⟨k, hk⟩ := ht
    rw [show gx ^ 3 = (gy ^ 2) ^ ((k : ℤ) - 1) by
      rw [eq_inv_of_mul_eq_one_left hx3y, ← zpow_neg, ← zpow_natCast gy 2, ← zpow_mul]
      congr 1; omega]
    exact Subgroup.zpow_mem_zpowers _ _
  have hQ_conj : v * u * v⁻¹ ∈ Subgroup.zpowers u := by
    have hv_inv : v⁻¹ = v := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
    rw [show v * u * v⁻¹ = u⁻¹ by
      rw [hv_inv, show v * u * v = u⁻¹ * (u * v) ^ 2 by rw [sq]; group, huv2, mul_one]]
    exact inv_mem (Subgroup.mem_zpowers u)
  have hQ_gen : Subgroup.closure {u, v} = ⊤ := by
    rw [eq_top_iff]; intro x _; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    have hmap : q g ∈ (Subgroup.closure {gx, gy}).map q := ⟨g, PresentedGroup.generated_by _ _
      (fun j ↦ by fin_cases j <;> exact Subgroup.subset_closure (by simp [gx, gy])) g, rfl⟩
    rwa [MonoidHom.map_closure, Set.image_pair] at hmap
  have ⟨hfinQ, hleQ⟩ := card_le_of_mul_two_gen (by decide : 0 < 3) hu3 hv2 hQ_conj hQ_gen
  let _ : Finite N := hN_fin_le.1
  let _ : Finite (PresentedGroup (triangleRelators t) ⧸ N) := hfinQ
  have _ : Finite (PresentedGroup (triangleRelators t)) :=
    Finite.of_equiv ((PresentedGroup (triangleRelators t) ⧸ N) × N)
      (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm
  have hcard_le : Nat.card (PresentedGroup (triangleRelators t)) ≤ 6 * t := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]; exact Nat.mul_le_mul hleQ hN_fin_le.2
  exact MulEquiv.ofBijective Φ
    (hsurj.bijective_of_nat_card_le (hcard_le.trans (card_triangleGroup t).symm.le))

/-- `trianglePresEquiv` sends the first generator `0` to `triangleX t`. -/
@[simp] theorem trianglePresEquiv_of_zero {t : ℕ} (ht : Odd t) :
    trianglePresEquiv ht (PresentedGroup.of 0) = triangleX t := by
  change trianglePresHom ht (PresentedGroup.of 0) = _; simp [trianglePresHom]

/-- `trianglePresEquiv` sends the second generator `1` to `triangleY t`. -/
@[simp] theorem trianglePresEquiv_of_one {t : ℕ} (ht : Odd t) :
    trianglePresEquiv ht (PresentedGroup.of 1) = triangleY t := by
  change trianglePresHom ht (PresentedGroup.of 1) = _; simp [trianglePresHom]

/-- Canonical orientably-regular embedding of `K_3^{(t)}` for odd `t`. -/
@[expose] def triangleMap (t : ℕ) (ht : Odd t) : RibbonGraph.{0} :=
  let _ : NeZero t := ⟨ht.pos.ne'⟩
  let _ : Fintype (TriangleGroup t) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  RibbonGraph.cayleyMap (triangleY t) (triangleZ t) (triangleZ_ne_one t) (triangleZ_sq ht)

/-- For odd `t`, `triangleMap t ht` is an orientably-regular embedding of `K_3^{(t)}`. -/
theorem isOrientablyRegularCompleteMultigraph_triangleMap (t : ℕ) (ht : Odd t) :
    IsOrientablyRegularCompleteMultigraph (triangleMap t ht) 3 t := by
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  have hN : (Subgroup.zpowers (triangleY t ^ (3 - 1))).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (triangleY_sq_mem_center t))
  have hleft_Y : ∀ g ∈ Subgroup.zpowers (triangleY t), g.left = 1 := fun g hg ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; rw [triangleY_zpow]; rfl
  have hz_not : triangleZ t ∉ Subgroup.zpowers (triangleY t) := fun h ↦
    one_ne_zero (congrArg Multiplicative.toAdd (hleft_Y _ h) : (1 : ZMod 3) = 0)
  have hdist : ∀ m₁ m₂ : ℕ, m₁ < 3 - 1 → m₂ < 3 - 1 →
      (triangleY t ^ m₁ * triangleZ t)⁻¹ * (triangleY t ^ m₂ * triangleZ t) ∈
        Subgroup.zpowers (triangleY t) → m₁ = m₂ := by
    have h01 : (triangleZ t)⁻¹ * (triangleY t * triangleZ t) ∉ Subgroup.zpowers (triangleY t) := by
      intro hmem
      have hleft := congrArg Multiplicative.toAdd (hleft_Y _ hmem)
      rw [inv_eq_iff_mul_eq_one.mpr (by rw [← sq]; exact triangleZ_sq ht)] at hleft
      simp only [SemidirectProduct.mul_left, toAdd_mul, triangleY, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, triangleZ, one_mul, toAdd_ofAdd, toAdd_one] at hleft
      rw [triangleAct_natCast_toAdd, ht.neg_one_pow,
        show (1 : ZMod (2 * t)) = ((1 : ℕ) : ZMod (2 * t)) from Nat.cast_one.symm,
        triangleAct_natCast_toAdd, toAdd_ofAdd] at hleft
      exact (by decide : (1 : ZMod 3) + (-1) * ((-1) ^ 1 * 1) ≠ 0) hleft
    intro m₁ m₂ hm₁ hm₂ hmem; interval_cases m₁ <;> interval_cases m₂
    · rfl
    · simp only [pow_zero, one_mul, pow_one] at hmem; exact absurd hmem h01
    · simp only [pow_zero, one_mul, pow_one] at hmem
      have hinv := inv_mem hmem; rw [mul_inv_rev, inv_inv] at hinv; exact absurd hinv h01
    · rfl
  exact isOrientablyRegularCompleteMultigraph_cayleyMap_of_cosets
    (triangleZ_ne_one t) (triangleZ_sq ht) (closure_triangleY_triangleZ_eq_top ht)
    (by decide) ht.pos (by simpa using card_triangleGroup t) (by simpa using orderOf_triangleY t)
    hN hz_not hdist

private lemma triangle_structure_of_completeMultigraph {M : RibbonGraph.{u}} {t : ℕ}
    (ht : 1 ≤ t) (hM : IsOrientablyRegularCompleteMultigraph M 3 t) (d₀ : M.D) :
    Odd t ∧ M.faceGen hM.1 d₀ ^ 3 * M.vertexGen hM.1 d₀ ^ (3 - (t : ℤ)) = 1 ∧
      rcomm (M.faceGen hM.1 d₀) (M.vertexGen hM.1 d₀ ^ 2) = 1 := by
  classical
  let x := M.faceGen hM.1 d₀; let y := M.vertexGen hM.1 d₀; let z := M.edgeInv hM.1 d₀
  have hz_eq : z = x * y := M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀
  have hz_sq : z ^ 2 = 1 := M.edgeInv_sq hM.1 d₀
  have hordY : orderOf y = 2 * t := by simpa using orderOf_vertexGen_eq_of_completeMultigraph hM d₀
  set N : Subgroup M.Aut := Subgroup.zpowers (y ^ 2)
  have hN_center : N ≤ Subgroup.center M.Aut := zpowers_vertexGen_pow_le_center hM (by decide) d₀
  have _ : N.Normal := normal_zpowers_vertexGen_pow hM d₀
  have hcardN : Nat.card N = t := card_zpowers_vertexGen_pow hM d₀
  let q : M.Aut →* M.Aut ⧸ N := QuotientGroup.mk' N
  let u := q x; let v := q y; let w := q z
  have hcardQ : Nat.card (M.Aut ⧸ N) = 6 := Nat.eq_of_mul_eq_mul_right ht <| by
    have hcard : Nat.card M.Aut = 6 * t := by simpa using card_aut_eq_of_completeMultigraph hM
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hcard, hcardN] at hmul; exact hmul.symm
  have hw_ne : w ≠ 1 := fun h ↦
    edgeInv_notMem_zpowers_vertexGen_pow hM d₀ ((QuotientGroup.eq_one_iff z).mp h)
  have hw_sq : w ^ 2 = 1 := by rw [← map_pow, hz_sq, map_one]
  have hMQ := quotientMap_isOrientablyRegularCompleteMultigraph hM d₀
  have hsimp := (RibbonGraph.cayleyMap v w hw_ne hw_sq).isSimple_iff.mp hMQ.2.isSimple
  have hord_v : orderOf v = 2 := orderOf_eq_prime
    (by change q y ^ 2 = 1; rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.mem_zpowers _)
    (fun h ↦ by
      have hle : Nat.card (Subgroup.zpowers y) ≤ Nat.card N := Nat.card_mono (Set.toFinite _)
        (Subgroup.zpowers_le.mpr ((QuotientGroup.eq_one_iff y).mp h))
      rw [Nat.card_zpowers, hordY, hcardN] at hle; omega)
  have hw_not_v : w ∉ Subgroup.zpowers v := fun hmem ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    exact hMQ.2.2.1 (1 : M.Aut ⧸ N) (Quotient.sound ⟨k, by
      change ((Equiv.mulRight v : Equiv.Perm (M.Aut ⧸ N)) ^ k) (1 : M.Aut ⧸ N) = 1 * w
      rw [mulRight_zpow_apply, hk]⟩)
  have hTI : TauCeti.IsTISubgroup (Subgroup.zpowers v) := by
    rw [TauCeti.isTISubgroup_iff]; intro g a hg ha hga; by_contra ha1
    have hmem2 : ∀ b ∈ Subgroup.zpowers v, b = 1 ∨ b = v := fun b hb ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      rw [zpow_eq_pow_mod_of_pow_eq_one two_pos (hord_v ▸ pow_orderOf_eq_one v) m]
      have := emod_toNat_lt two_pos m
      interval_cases (m % (2 : ℤ)).toNat; exacts [Or.inl (pow_zero v), Or.inr (pow_one v)]
    have hav : a = v := (hmem2 a ha).resolve_left ha1; subst hav
    have hgv : g * v * g⁻¹ = v :=
      (hmem2 _ hga).resolve_left fun h0 ↦ ha1 (conj_eq_one_iff.mp h0)
    have hle_c : Subgroup.zpowers v ≤ Subgroup.centralizer {v} :=
      Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have hlt_c : Subgroup.zpowers v < Subgroup.centralizer {v} := lt_of_le_of_ne hle_c fun heq ↦
      hg <| heq ▸ Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hgv)
    have hcard_lt : 2 < Nat.card (Subgroup.centralizer {v}) := by
      have h := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hlt_c) (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
      change Nat.card (Subgroup.zpowers v) < Nat.card (Subgroup.centralizer {v}) at h
      rwa [Nat.card_zpowers, hord_v] at h
    have h2dvd : 2 ∣ Nat.card (Subgroup.centralizer {v}) := by
      have h := Subgroup.card_dvd_of_le hle_c; rwa [Nat.card_zpowers, hord_v] at h
    have h6dvd : Nat.card (Subgroup.centralizer {v}) ∣ 6 :=
      hcardQ ▸ Subgroup.card_subgroup_dvd_card (Subgroup.centralizer {v})
    have hcard_c : Nat.card (Subgroup.centralizer {v}) = 6 := by
      obtain ⟨c, hc⟩ := h2dvd; have := Nat.le_of_dvd (by decide) h6dvd
      have h2c : 2 * c ∣ 6 := hc ▸ h6dvd; have : c ≤ 3 := (by omega)
      interval_cases c <;> omega
    have hvw : v * w = w * v := (Subgroup.mem_centralizer_singleton_iff.mp
      ((Subgroup.eq_top_of_card_eq _ (hcard_c.trans hcardQ.symm)) ▸ Subgroup.mem_top w)).symm
    exact ha1 (hsimp.2 (1 : M.Aut ⧸ N) v
      (Quotient.sound ⟨1, by change (1 : M.Aut ⧸ N) * v = v; exact one_mul v⟩)
      (Quotient.sound ⟨1, by change ((1 : M.Aut ⧸ N) * w) * v = v * w; rw [one_mul, hvw]⟩)).symm
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ξ, e, hξ, _, hew, heu⟩ := frobenius_cyclic_complement_affine_with_involution
    (p := 3) (k := 1) le_rfl (by simpa using hord_v) (by simpa using hcardQ) hTI hw_sq hw_not_v
  rw [show w * v⁻¹ = u by change q z * (q y)⁻¹ = q x; rw [hz_eq, map_mul, mul_inv_cancel_right]]
    at heu
  have hord_u : orderOf u = 3 := by
    rw [← e.orderOf_eq, heu, orderOf_affineU hξ, pow_one, expectedFaceLen_three]
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff (x ^ 3)).mp <| by
    change q (x ^ 3) = 1; rw [map_pow]; exact hord_u ▸ pow_orderOf_eq_one u)
  have hx3_eq : x ^ 3 = y ^ (2 * a) := by rw [← ha, ← zpow_natCast y 2, ← zpow_mul]; rfl
  let φ := abelianizationMulEquivZPowers (p := 3) (k := 1) (s := t) le_rfl ht y
    (by simpa using hordY) hN_center e (by decide) (by decide)
  let ψ : M.Aut →* Subgroup.zpowers y := φ.toMonoidHom.comp Group.Abelianization.of
  have hψy : (ψ y : M.Aut) = y := congrArg Subtype.val
    (abelianizationMulEquivZPowers_of_y (p := 3) (k := 1) (s := t) le_rfl ht y
      (by simpa using hordY) hN_center e (by decide) (by decide))
  have hψz_sq : (ψ z : M.Aut) ^ 2 = 1 := by
    have h := congrArg Subtype.val (map_pow ψ z 2); rw [hz_sq, map_one] at h; simpa using h.symm
  have hψz_ne : (ψ z : M.Aut) ≠ 1 := fun h1 ↦ by
    have hz_comm : z ∈ commutator M.Aut :=
      (Group.Abelianization.ker_of M.Aut) ▸ φ.injective ((Subtype.ext h1).trans (map_one φ).symm)
    let π : M.Aut →* TauCeti.AffineGroup (GaloisField 3 1) := e.toMonoidHom.comp q
    have hπz_comm : π z ∈ commutator (TauCeti.AffineGroup (GaloisField 3 1)) :=
      map_commutator_of_surjective (f := π)
        (e.surjective.comp (QuotientGroup.mk'_surjective N)) ▸ ⟨z, hz_comm, rfl⟩
    have hr1 : (π z).right = 1 := (TauCeti.mem_affineTranslationSubgroup_iff _).mp
      (TauCeti.AffineGroup.commutator_le_translation _ hπz_comm)
    rw [show π z = ⟨Multiplicative.ofAdd 1, -1⟩ by change e w = _; rw [hew, affineU_mul_affineV]]
      at hr1
    have hv1 : (-1 : GaloisField 3 1) = 1 :=
      congrArg Units.val (hr1 : (-1 : (GaloisField 3 1)ˣ) = 1)
    have h30 : (3 : GaloisField 3 1) = 0 := by
      simpa using (CharP.cast_eq_zero_iff (GaloisField 3 1) 3 3).mpr dvd_rfl
    exact one_ne_zero (by linear_combination h30 + hv1 : (1 : GaloisField 3 1) = 0)
  have hψz_eq : (ψ z : M.Aut) = y ^ t := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (ψ z).2
    let r : ℕ := (m % ((2 * t : ℕ) : ℤ)).toNat
    have hr_lt : r < 2 * t := emod_toNat_lt (by omega) m
    have hψz_r : (ψ z : M.Aut) = y ^ r := by
      rw [← hm, zpow_eq_pow_mod_of_pow_eq_one (by omega) (hordY ▸ pow_orderOf_eq_one y) m]
    obtain ⟨c, hc⟩ : t ∣ r := (mul_dvd_mul_iff_left two_ne_zero).mp
      (hordY ▸ orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, ← hψz_r, hψz_sq]))
    have h0 : c ≠ 0 := fun h0 ↦ hψz_ne (by rw [hψz_r, hc, h0, mul_zero, pow_zero])
    have h2 : c < 2 := Nat.lt_of_mul_lt_mul_left (by omega : t * c < t * 2)
    rw [hψz_r, hc, show c = 1 by omega, mul_one]
  have hψx_eq : (ψ x : M.Aut) = y ^ ((t : ℤ) - 1) := by
    have hxy : (ψ x : M.Aut) * y = y ^ t := by
      have h := congrArg Subtype.val (map_mul ψ x y)
      rw [← hz_eq] at h; simpa [hψy, hψz_eq] using h.symm
    rw [← mul_inv_cancel_right (ψ x : M.Aut) y, hxy, zpow_sub_one, zpow_natCast]
  have hψx3_eq : y ^ (3 * ((t : ℤ) - 1)) = y ^ (2 * a) := by
    have h1 : (ψ (x ^ 3) : M.Aut) = y ^ (3 * ((t : ℤ) - 1)) := by
      have h := congrArg Subtype.val (map_pow ψ x 3)
      rw [Subgroup.coe_pow, hψx_eq, ← zpow_natCast (y ^ ((t : ℤ) - 1)) 3, ← zpow_mul] at h
      simpa [mul_comm] using h
    exact h1.symm.trans (by rw [hx3_eq, map_zpow]; simp [hψy])
  refine ⟨?_, ?_, (rcomm_eq_one_iff_commute x (y ^ 2)).mpr
    (Subgroup.mem_center_iff.mp (hN_center (Subgroup.mem_zpowers _)) x)⟩
  · obtain ⟨c, hc⟩ : (2 : ℤ) ∣ 3 * ((t : ℤ) - 1) - 2 * a := dvd_trans ⟨(t : ℤ), by push_cast; rfl⟩
      (Int.modEq_iff_dvd.mp ((hordY ▸ zpow_eq_zpow_iff_modEq.mp hψx3_eq).symm))
    exact Nat.odd_iff.mpr (by omega)
  · rw [hx3_eq, ← hψx3_eq, ← zpow_add,
      show 3 * ((t : ℤ) - 1) + (3 - (t : ℤ)) = ((2 * t : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← hordY, pow_orderOf_eq_one]

/-- **Necessity of odd multiplicity for $K_3^{(t)}$**: if `K_3^{(t)}` (`1 ≤ t`) admits an
orientably-regular embedding, then `t` is odd. -/
theorem odd_of_completeMultigraph_three {M : RibbonGraph.{u}} {t : ℕ} (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M 3 t) : Odd t := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  exact (triangle_structure_of_completeMultigraph ht hM d₀).1

/-- Every orientably-regular embedding of `K_3^{(t)}` (`1 ≤ t`) has odd `t` and is isomorphic to
`triangleMap t ht`. -/
theorem triangle_exists_iso {M : RibbonGraph.{0}} {t : ℕ} (ht : 1 ≤ t)
    (hM : IsOrientablyRegularCompleteMultigraph M 3 t) :
    ∃ (hodd : Odd t), Nonempty (M.Iso (triangleMap t hodd)) := by
  classical
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨hodd, hx3_rel, hrcomm⟩ := triangle_structure_of_completeMultigraph ht hM d₀
  have _ : NeZero t := ⟨hodd.pos.ne'⟩
  let x := M.faceGen hM.1 d₀; let y := M.vertexGen hM.1 d₀; let z := M.edgeInv hM.1 d₀
  have hz_eq : z = x * y := M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀
  have hz_sq : z ^ 2 = 1 := M.edgeInv_sq hM.1 d₀
  have hordY : orderOf y = 2 * t := by simpa using orderOf_vertexGen_eq_of_completeMultigraph hM d₀
  have hy2t : y ^ ((2 * t : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hordY, pow_orderOf_eq_one]
  have hx3_eq : x ^ 3 = y ^ ((t : ℤ) - 3) := by
    rw [eq_inv_of_mul_eq_one_left hx3_rel, ← zpow_neg]; congr 1; omega
  have hx_fl : x ^ triangleFaceLen t = 1 := by
    rw [triangleFaceLen]; split_ifs with h3
    · obtain ⟨s, hs⟩ := h3; obtain ⟨r, hr⟩ := Nat.Odd.of_mul_right (hs ▸ hodd)
      rw [hs, pow_mul, hx3_eq, ← zpow_natCast _ s, ← zpow_mul,
        show ((t : ℤ) - 3) * (s : ℤ) = ((2 * t : ℕ) : ℤ) * (r : ℤ) by
          zify [show 3 ≤ t by rw [hs]; omega]; rw [hs, hr]; push_cast; ring,
        zpow_mul, hy2t, one_zpow]
    · obtain ⟨k, hk⟩ := hodd
      rw [pow_mul, hx3_eq, ← zpow_natCast _ t, ← zpow_mul,
        show ((t : ℤ) - 3) * (t : ℤ) = ((2 * t : ℕ) : ℤ) * ((k : ℤ) - 1) by
          rw [hk]; push_cast; ring, zpow_mul, hy2t, one_zpow]
  let Φ : TriangleGroup t →* M.Aut :=
    (triangleLift x y hx_fl (hordY ▸ pow_orderOf_eq_one y) (by rw [← hz_eq, hz_sq]) hrcomm
      hx3_rel).comp (trianglePresEquiv hodd).symm.toMonoidHom
  have hΦx : Φ (triangleX t) = x := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (trianglePresEquiv hodd).symm_apply_eq.mpr
      (trianglePresEquiv_of_zero hodd).symm, triangleLift_of_zero]
  have hΦy : Φ (triangleY t) = y := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, (trianglePresEquiv hodd).symm_apply_eq.mpr
      (trianglePresEquiv_of_one hodd).symm, triangleLift_of_one]
  have hΦz : Φ (triangleZ t) = z := by rw [← triangleX_mul_triangleY t, map_mul, hΦx, hΦy, hz_eq]
  have hsurj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← M.closure_vertexGen_edgeInv_eq_top hM.1 d₀,
      Subgroup.closure_le]
    rintro g (rfl | rfl); exacts [⟨triangleY t, hΦy⟩, ⟨triangleZ t, hΦz⟩]
  let e : TriangleGroup t ≃* M.Aut := MulEquiv.ofBijective Φ (hsurj.bijective_of_nat_card_le
    (by have hcard : Nat.card M.Aut = 6 * t := by simpa using card_aut_eq_of_completeMultigraph hM
        rw [card_triangleGroup t, hcard]))
  obtain ⟨g⟩ := (cayleyMap_iso_iff (M.edgeInv_ne_one hM.1 d₀) hz_sq
    (M.closure_vertexGen_edgeInv_eq_top hM.1 d₀) (triangleZ_ne_one t) (triangleZ_sq hodd)).mpr
    ⟨e.symm, e.symm_apply_eq.mpr hΦy.symm, e.symm_apply_eq.mpr hΦz.symm⟩
  exact ⟨hodd, ⟨(isoCayleyMap hM.1 d₀).trans g⟩⟩

/-- Exact enumeration of orientably-regular embeddings of `K_3^{(t)}`: `1` if `t` is odd and `0`
if `t` is even. -/
theorem card_completeMultigraphMapClass_three {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (CompleteMultigraphMapClass 3 t) = if Odd t then 1 else 0 := by
  split_ifs with hodd
  · have _ : Unique (CompleteMultigraphMapClass 3 t) :=
      { default := Quotient.mk (CompleteMapSetoid 3 t)
          ⟨triangleMap t hodd, isOrientablyRegularCompleteMultigraph_triangleMap t hodd⟩
        uniq := fun q ↦ Quotient.inductionOn q fun ⟨_, hM⟩ ↦ by
          obtain ⟨_, ⟨iso⟩⟩ := triangle_exists_iso ht hM
          exact (completeMultigraphMapClass_eq_iff _ _).mpr ⟨iso⟩ }
    exact Nat.card_unique
  · have _ : IsEmpty (CompleteMultigraphMapClass 3 t) :=
      ⟨fun q ↦ Quotient.inductionOn q fun ⟨_, hM⟩ ↦ hodd (odd_of_completeMultigraph_three ht hM)⟩
    exact Nat.card_of_isEmpty

private lemma schlafliType_and_faceCount_triangleMap {t : ℕ} (ht : Odd t) :
    SchlafliType (triangleMap t ht) (triangleFaceLen t) (2 * t) ∧
      (triangleMap t ht).faceCount * triangleFaceLen t = 6 * t := by
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  have hS := schlafliType_cayleyMap (triangleZ_ne_one t) (triangleZ_sq ht)
    (closure_triangleY_triangleZ_eq_top ht)
  rw [show triangleZ t * (triangleY t)⁻¹ = triangleX t from rfl,
    orderOf_triangleX ht, orderOf_triangleY t] at hS
  have hF := RibbonGraph.faceCount_cayleyMap_mul_orderOf (triangleY t) (triangleZ t)
    (triangleZ_ne_one t) (triangleZ_sq ht)
  rw [← Nat.card_eq_fintype_card, card_triangleGroup t] at hF
  exact ⟨hS, by simpa [triangleMap, ← orderOf_triangleX ht, triangleX] using hF⟩

/-- **Table 2 (`J:tab:3vert`), `3 ∣ t` row**: for odd `t` divisible by `3`, `triangleMap t ht`
has Schläfli type `{t, 2 * t}` and genus `(3 * t - 7) / 2`. -/
theorem table2_dvd_three {t : ℕ} (ht : Odd t) (h3 : 3 ∣ t) :
    SchlafliType (triangleMap t ht) t (2 * t) ∧ (triangleMap t ht).genus = (3 * t - 7) / 2 := by
  have hM := isOrientablyRegularCompleteMultigraph_triangleMap t ht
  obtain ⟨hsch, hFmul⟩ := schlafliType_and_faceCount_triangleMap ht
  rw [show triangleFaceLen t = t by simp [triangleFaceLen, h3]] at hsch hFmul
  have hF : (triangleMap t ht).faceCount = 6 := Nat.eq_of_mul_eq_mul_right ht.pos hFmul
  have hE := two_mul_edgeCount_eq_of_completeMultigraph hM.2
  have hχ := hM.1.isConnected.two_sub_two_mul_genus
  rw [RibbonGraph.eulerChar_def, hM.2.1, hF] at hχ
  have := Nat.le_of_dvd ht.pos h3; exact ⟨hsch, by omega⟩

/-- **Table 2 (`J:tab:3vert`), `¬ 3 ∣ t` row**: for odd `t` not divisible by `3`, `triangleMap t ht`
has Schläfli type `{3 * t, 2 * t}` and genus `(3 * t - 3) / 2`. -/
theorem table2_not_dvd_three {t : ℕ} (ht : Odd t) (h3 : ¬ 3 ∣ t) :
    SchlafliType (triangleMap t ht) (3 * t) (2 * t) ∧
      (triangleMap t ht).genus = (3 * t - 3) / 2 := by
  have hM := isOrientablyRegularCompleteMultigraph_triangleMap t ht
  obtain ⟨hsch, hFmul⟩ := schlafliType_and_faceCount_triangleMap ht
  rw [show triangleFaceLen t = 3 * t by simp [triangleFaceLen, h3]] at hsch hFmul
  have hF : (triangleMap t ht).faceCount = 2 :=
    Nat.eq_of_mul_eq_mul_right (by have := ht.pos; omega : 0 < 3 * t) (by linarith)
  have hE := two_mul_edgeCount_eq_of_completeMultigraph hM.2
  have hχ := hM.1.isConnected.two_sub_two_mul_genus
  rw [RibbonGraph.eulerChar_def, hM.2.1, hF] at hχ
  have := ht.pos; exact ⟨hsch, by omega⟩

/-- Every orientably-regular embedding of `K_3^{(t)}` (`t` odd) is reflexible. -/
theorem isReflexible_triangleMap {t : ℕ} (ht : Odd t) : (triangleMap t ht).IsReflexible := by
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  let ψ : MulAut (TriangleGroup t) :=
    { toFun := fun g ↦ ⟨g.left, g.right⁻¹⟩, invFun := fun g ↦ ⟨g.left, g.right⁻¹⟩
      left_inv := fun g ↦ SemidirectProduct.ext rfl (inv_inv g.right)
      right_inv := fun g ↦ SemidirectProduct.ext rfl (inv_inv g.right)
      map_mul' := fun a b ↦ SemidirectProduct.ext
        (by simp only [SemidirectProduct.mul_left, triangleAct_inv_eq])
        (by simp only [SemidirectProduct.mul_right, mul_inv_rev, mul_comm]) }
  refine isReflexible_cayleyMap_of_mulAut_inv (triangleZ_ne_one t) (triangleZ_sq ht)
    (closure_triangleY_triangleZ_eq_top ht) ψ (SemidirectProduct.ext (by simp [triangleY, ψ]) rfl)
    (SemidirectProduct.ext rfl (Multiplicative.toAdd.injective ?_))
  change -(t : ZMod (2 * t)) = (t : ZMod (2 * t))
  rw [neg_eq_iff_add_eq_zero,
    show (t : ZMod (2 * t)) + (t : ZMod (2 * t)) = ((2 * t : ℕ) : ZMod (2 * t)) by push_cast; ring,
    ZMod.natCast_self]

/-- No orientably-regular embedding of `K_3^{(t)}` (`t` odd) is self-dual. -/
theorem not_isSelfDual_triangleMap {t : ℕ} (ht : Odd t) : ¬ IsSelfDual (triangleMap t ht) := by
  rintro ⟨f⟩
  have hV := f.vertexCount_eq
  rw [RibbonGraph.vertexCount_dual, (isOrientablyRegularCompleteMultigraph_triangleMap t ht).2.1]
    at hV
  have hFmul := (schlafliType_and_faceCount_triangleMap ht).2; rw [← hV] at hFmul
  by_cases h3 : 3 ∣ t <;>
    (simp only [triangleFaceLen, h3, ↓reduceIte] at hFmul; have := ht.pos; omega)

/-- Every orientably-regular embedding of `K_3^{(t)}` (`t` odd) is a balanced Cayley map. -/
theorem isBalancedCayleyMap_triangleMap {t : ℕ} (ht : Odd t) :
    IsBalancedCayleyMap (triangleMap t ht) := by
  have _ : NeZero t := ⟨ht.pos.ne'⟩
  rw [triangleMap, isBalancedCayleyMap_cayleyMap_iff (triangleZ_ne_one t) (triangleZ_sq ht)
    (closure_triangleY_triangleZ_eq_top ht)]
  refine ⟨(SemidirectProduct.inl : Multiplicative (ZMod 3) →* TriangleGroup t).range,
    by rw [SemidirectProduct.range_inl_eq_ker_rightHom]; exact MonoidHom.normal_ker _,
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [Subgroup.disjoint_def]; intro g ⟨a, ha⟩ hgY; subst ha
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgY; rw [triangleY_zpow] at hk
    have ha1 : a = 1 := (congrArg SemidirectProduct.left hk).symm; rw [ha1, map_one]
  · refine Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_mul.mpr
      ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩, SemidirectProduct.inr g.right, ?_,
        SemidirectProduct.inl_left_mul_inr_right g⟩
    rw [SetLike.mem_coe, inr_eq_triangleY_pow t g.right]; exact pow_mem (Subgroup.mem_zpowers _) _

end Triangle

end Papers.arxiv_2311_09666
