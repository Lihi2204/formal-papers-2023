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

public import Papers.arxiv_2310_19370.AbelianCayleySum

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Classification of Finite Abelian Groups with Connected Integral Cubic Generalized Cayley Graphs

This module classifies all finite commutative groups admitting a cubic (`3`-regular) generalized
Cayley graph whose cubic generalized Cayley graphs are all connected and integral:

1. **Elementary abelian `2`-groups ($\mathbb{Z}_2^2$ and $\mathbb{Z}_2^3$)**:
   $\mathbb{Z}_2^2$ admits no cubic generalized Cayley graph, while $\mathbb{Z}_2^3$ admits a cubic
   generalized Cayley graph and every such graph is isomorphic to `hypercubeGraph 3` ($Q_3$).
2. **Non-elementary-`2` abelian groups without size-`3` square-free subsets ($\mathbb{Z}_4$)**:
   any such group of Bussemaker–Cvetković order is isomorphic to $\mathbb{Z}_4$, which admits no
   cubic generalized Cayley graph.
3. **Non-elementary-`2` abelian groups with size-`3` square-free subsets ($\mathbb{Z}_6$ and
   $\mathbb{Z}_8$)**: reducing via `invAut G` leaves $\mathbb{Z}_6$ and $\mathbb{Z}_8$, on both of
   which every cubic generalized Cayley graph is a Cayley sum graph, hence connected and integral.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:

* `not_exists_cubic_genCayleyGraph_zmod_two_sq`,
  `exists_cubic_genCayleyGraph_zmod_two_cube`,
  `nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_zmod_two_cube`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_two_cube`.
* `nonempty_mulEquiv_zmod_four_of_not_exists_isSquareFreeSet_card_three`,
  `not_exists_cubic_genCayleyGraph_zmod_four`.
* `exists_cubic_genCayleyGraph_zmod_six`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_six`,
  `exists_cubic_genCayleyGraph_zmod_eight`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_eight`.
* `forall_cubic_genCayleyGraph_connected_and_isIntegral_comm_finset_iff`,
  `forall_cubic_genCayleyGraph_connected_and_isIntegral_comm_iff`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4, Theorem 4.6 (`\label{thm4.6}`, Cases 1–3).
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph

/-! ### 1. Order-`4` Obstruction and Elementary Abelian `2`-Groups -/

section ElementaryAbelianTwo

private abbrev Z2Sq := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
private abbrev Z2Cube :=
  Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private lemma z2Sq_mul_self (x : Z2Sq) : x * x = 1 := by decide +revert
private lemma z2Cube_mul_self (x : Z2Cube) : x * x = 1 := by decide +revert

private lemma z2Cube_inv (x : Z2Cube) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (z2Cube_mul_self x)

private lemma z2Cube_mul_eq_one_iff {x y : Z2Cube} : x * y = 1 ↔ x = y :=
  ⟨fun h ↦ by
    calc x = x * (x * y) := by rw [h, mul_one]
      _ = y := by rw [← mul_assoc, z2Cube_mul_self, one_mul],
   fun h ↦ h ▸ z2Cube_mul_self x⟩

private lemma not_exists_cubic_genCayleyGraph_of_card_four {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G = 4) :
    ¬ ∃ (α : MulAut G) (S : Finset G), IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 := by
  rintro ⟨α, S, hα, hS, hReg⟩
  have hScard : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  obtain ⟨g, hg⟩ : ∃ g : G, α g ≠ g := by
    by_contra! hall
    exact hα.ne_one (DFunLike.ext _ _ hall)
  have hw_ne : α g⁻¹ * g ≠ 1 := fun h1 ↦ hg (inv_mul_eq_one.mp (by rwa [map_inv] at h1))
  have hsub : S ⊆ (Finset.univ.erase 1).erase (α g⁻¹ * g) := fun s hs ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hS.notMem_omega g (h ▸ hs),
      Finset.mem_erase.mpr ⟨fun h ↦ hS.one_notMem (h ▸ hs), Finset.mem_univ s⟩⟩
  have hle := Finset.card_le_card hsub
  have her1 : (Finset.univ.erase (1 : G)).card + 1 = Fintype.card G :=
    Finset.card_erase_add_one (Finset.mem_univ 1)
  have her2 : ((Finset.univ.erase (1 : G)).erase (α g⁻¹ * g)).card + 1 =
      (Finset.univ.erase (1 : G)).card :=
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ _⟩)
  omega

/-- `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` ($\mathbb{Z}_2^2$) admits no cubic
generalized Cayley graph. -/
theorem not_exists_cubic_genCayleyGraph_zmod_two_sq :
    ¬ ∃ (α : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (S : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))),
      IsInvolutory α ∧
        IsGenCayleySet α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
        (genCayleyGraph α
          (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))).IsRegularOfDegree 3 :=
  not_exists_cubic_genCayleyGraph_of_card_four (by decide)

private def z2CubeAutFun : Z2Cube → Z2Cube
  | (x, y, z) => (x, y * z, z)

private def z2CubeAut : MulAut Z2Cube where
  toFun := z2CubeAutFun
  invFun := z2CubeAutFun
  left_inv x := by revert x; decide +revert
  right_inv x := by revert x; decide +revert
  map_mul' x y := by revert x y; decide +revert

private def z2CubeGenSet : Finset Z2Cube :=
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  {(a, 1, 1), (1, 1, a), (1, a, a)}

/-- `Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`
($\mathbb{Z}_2^3$) admits a cubic generalized Cayley graph. -/
theorem exists_cubic_genCayleyGraph_zmod_two_cube :
    ∃ (α : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (S : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))),
      IsInvolutory α ∧
        IsGenCayleySet α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2))) ∧
        (genCayleyGraph α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)))).IsRegularOfDegree 3 := by
  have hsq : z2CubeAut * z2CubeAut = 1 := MulEquiv.ext fun x ↦ by
    change z2CubeAutFun (z2CubeAutFun x) = x; revert x; decide +revert
  have hne : z2CubeAut ≠ 1 := fun h1 ↦ by
    have h := DFunLike.congr_fun h1 (1, 1, Multiplicative.ofAdd 1)
    exact absurd (h : z2CubeAutFun (1, 1, Multiplicative.ofAdd 1) = _) (by decide)
  have hS : IsGenCayleySet z2CubeAut (z2CubeGenSet : Set Z2Cube) := by
    refine ⟨hsq, fun g hg ↦ ?_, fun g h hgh ↦ ?_⟩
    · have hg' : z2CubeAutFun g⁻¹ * g ∈ z2CubeGenSet := Finset.mem_coe.mp hg
      clear hg; revert g hg'; decide
    · have hgh' : z2CubeAutFun h⁻¹ * g ∈ z2CubeGenSet := Finset.mem_coe.mp hgh
      have goal : z2CubeAutFun g⁻¹ * h ∈ z2CubeGenSet := by clear hgh; revert g h hgh'; decide
      exact Finset.mem_coe.mpr goal
  exact ⟨z2CubeAut, z2CubeGenSet, ⟨hsq, hne⟩, hS, hS.isRegularOfDegree_coe_iff.mpr (by decide)⟩

private lemma z2Cube_cancel_left (x y : Z2Cube) : x * (x * y) = y := by
  rw [← mul_assoc, z2Cube_mul_self, one_mul]

private def z2CubeKleinSubgroup (w c : Z2Cube) : Subgroup Z2Cube where
  carrier := ({1, w, c, c * w} : Finset Z2Cube)
  one_mem' := by simp
  inv_mem' {x} hx := by rwa [z2Cube_inv]
  mul_mem' {a b} ha hb := by
    have ha' : a = 1 ∨ a = w ∨ a = c ∨ a = c * w := by simpa using ha
    have hb' : b = 1 ∨ b = w ∨ b = c ∨ b = c * w := by simpa using hb
    have hmem : a * b = 1 ∨ a * b = w ∨ a * b = c ∨ a * b = c * w := by
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
        simp [mul_comm, mul_left_comm, z2Cube_mul_self]
    simpa using hmem

/-- Every cubic generalized Cayley graph on
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` ($\mathbb{Z}_2^3$)
is isomorphic to `hypercubeGraph 3` ($Q_3$). -/
theorem nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_zmod_two_cube
    {α : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))}
    {S : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))}
    (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2))))
    (hReg : (genCayleyGraph α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2)))).IsRegularOfDegree 3) :
    Nonempty (genCayleyGraph α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2))) ≃g hypercubeGraph 3) := by
  classical
  have hCardS : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  let ωHom : Z2Cube →* Z2Cube :=
    { toFun := fun g ↦ α g * g
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [map_mul]; ac_rfl }
  have hRange_eq : (ωHom.range : Set Z2Cube) = genCayleyOmega α := by
    ext x; simp [ωHom, mem_genCayleyOmega, z2Cube_inv]
  have hKer_iff (g : Z2Cube) : g ∈ ωHom.ker ↔ α g = g := z2Cube_mul_eq_one_iff
  have hRange_le : ωHom.range ≤ ωHom.ker := by
    rintro _ ⟨g, rfl⟩; rw [hKer_iff]
    change α (α g * g) = α g * g
    rw [map_mul, hα.apply_apply, mul_comm]
  obtain ⟨g₀, hg₀⟩ : ∃ g : Z2Cube, α g ≠ g := by
    by_contra! hall; exact hα.ne_one (DFunLike.ext _ _ hall)
  let w₀ : Z2Cube := ωHom g₀
  have hw₀_ne : w₀ ≠ 1 := mt (hKer_iff g₀).mp hg₀
  have hw₀_mem : w₀ ∈ ωHom.range := ⟨g₀, rfl⟩
  have hw₀_fix : α w₀ = w₀ := (hKer_iff w₀).mp (hRange_le hw₀_mem)
  have hMul8 : Nat.card ωHom.range * Nat.card ωHom.ker = 8 := by
    have hIdx : ωHom.ker.index = Nat.card ωHom.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ωHom).toEquiv
    calc Nat.card ωHom.range * Nat.card ωHom.ker
        = ωHom.ker.index * Nat.card ωHom.ker := by rw [hIdx]
      _ = Nat.card Z2Cube := ωHom.ker.index_mul_card
      _ = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have : Nontrivial ωHom.range :=
    ⟨⟨1, ωHom.range.one_mem⟩, ⟨w₀, hw₀_mem⟩, fun h ↦ hw₀_ne (congrArg Subtype.val h).symm⟩
  have hRange_gt1 : 1 < Nat.card ωHom.range := Finite.one_lt_card
  have hLeCard : Nat.card ωHom.range ≤ Nat.card ωHom.ker := Subgroup.card_le_of_le hRange_le
  have hRange2 : Nat.card ωHom.range = 2 := by nlinarith
  have hKer4 : Nat.card ωHom.ker = 4 := by rw [hRange2] at hMul8; omega
  let W : Finset Z2Cube := (ωHom.range : Set Z2Cube).toFinset
  have hW_card : W.card = 2 := by
    rw [Set.toFinset_card]; exact Nat.card_eq_fintype_card.symm.trans hRange2
  have hW_eq : W = {1, w₀} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [hW_card]; simp [hw₀_ne.symm])).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Set.mem_toFinset.mpr ωHom.range.one_mem
    · exact Set.mem_toFinset.mpr hw₀_mem
  have hω_cases (g : Z2Cube) : α g * g = 1 ∨ α g * g = w₀ := by
    have hm : ωHom g ∈ W := Set.mem_toFinset.mpr ⟨g, rfl⟩
    rwa [hW_eq, Finset.mem_insert, Finset.mem_singleton] at hm
  obtain ⟨s₀, hs₀S, hs₀Big⟩ :=
    hS.exists_mem_genCayleyBigOmega_of_odd (by rw [hCardS]; decide)
  have hs₀_notOm : s₀ ∉ ωHom.range := fun hm ↦ hs₀Big.1 (hRange_eq ▸ hm)
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ hs₀_notOm (h ▸ ωHom.range.one_mem)
  have hs₀_new : s₀ ≠ w₀ := fun h ↦ hs₀_notOm (h ▸ hw₀_mem)
  have hs₀_fix : α s₀ = s₀ := hs₀Big.2.trans (z2Cube_inv s₀)
  obtain ⟨u, huS, hu_notKer⟩ : ∃ u ∈ S, u ∉ ωHom.ker := by
    by_contra! hall_ker
    let Kfin : Finset Z2Cube := (ωHom.ker : Set Z2Cube).toFinset
    have hK_card : Kfin.card = 4 := by
      rw [Set.toFinset_card]; exact Nat.card_eq_fintype_card.symm.trans hKer4
    have hDisj : Disjoint S W := Finset.disjoint_left.mpr fun s hs hW ↦
      Set.disjoint_left.mp hS.disjoint_genCayleyOmega hs (hRange_eq ▸ Set.mem_toFinset.mp hW)
    have hSub : S ∪ W ⊆ Kfin := Finset.union_subset
      (fun s hs ↦ Set.mem_toFinset.mpr (hall_ker s hs))
      (fun w hw ↦ Set.mem_toFinset.mpr (hRange_le (Set.mem_toFinset.mp hw)))
    have hle := Finset.card_le_card hSub
    rw [Finset.card_union_of_disjoint hDisj, hCardS, hW_card, hK_card] at hle
    omega
  have hu_ne1 : u ≠ 1 := fun h ↦ hu_notKer (h ▸ ωHom.ker.one_mem)
  have hu_new : u ≠ w₀ := fun h ↦ hu_notKer (h ▸ hRange_le hw₀_mem)
  have hu_nes : u ≠ s₀ := fun h ↦ hu_notKer (h ▸ (hKer_iff s₀).mpr hs₀_fix)
  have hu_nesw : u ≠ s₀ * w₀ := fun h ↦ hu_notKer (by
    rw [h, hKer_iff, map_mul, hs₀_fix, hw₀_fix])
  have hαu_mul : α u * u = w₀ := (hω_cases u).resolve_left hu_notKer
  have hαu : α u = u * w₀ := by
    calc α u = (α u * u) * u := by rw [mul_assoc, z2Cube_mul_self, mul_one]
      _ = u * w₀ := by rw [hαu_mul, mul_comm]
  have huwS : u * w₀ ∈ S := by
    have hm := hS.apply_inv_mem (Finset.mem_coe.mpr huS)
    rwa [z2Cube_inv, hαu, Finset.mem_coe] at hm
  have hS_eq : S = {s₀, u, u * w₀} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · have hne_suw : s₀ ≠ u * w₀ := fun h ↦ hu_nesw (by
        calc u = (u * w₀) * w₀ := by rw [mul_assoc, z2Cube_mul_self, mul_one]
          _ = s₀ * w₀ := by rw [← h])
      have hne_uuw : u ≠ u * w₀ := fun h ↦ hw₀_ne (mul_left_cancel (h.symm.trans (mul_one u).symm))
      rw [hCardS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hne_uuw]
      · simp [hu_nes.symm, hne_suw]
  let A : Finset Z2Cube := {1, w₀, s₀ * u, s₀ * u * w₀}
  have hsu_ne1 : s₀ * u ≠ 1 := fun h ↦ hu_nes (z2Cube_mul_eq_one_iff.mp h).symm
  have hsu_new : s₀ * u ≠ w₀ := fun h ↦ hu_nesw (by
    calc u = s₀ * (s₀ * u) := by rw [← mul_assoc, z2Cube_mul_self, one_mul]
      _ = s₀ * w₀ := by rw [h])
  have hsuw_ne1 : s₀ * u * w₀ ≠ 1 := fun h ↦ hu_nesw <| by
    have hcalc : s₀ * (s₀ * u * w₀) * w₀ = u := by
      calc s₀ * (s₀ * u * w₀) * w₀ = (s₀ * (s₀ * u)) * (w₀ * w₀) := by ac_rfl
        _ = u := by rw [z2Cube_cancel_left, z2Cube_mul_self, mul_one]
    rw [← hcalc, h, mul_one]
  have hsuw_new : s₀ * u * w₀ ≠ w₀ := fun h ↦ hsu_ne1 (mul_right_cancel (h.trans (one_mul w₀).symm))
  have hsu_ne_suw : s₀ * u ≠ s₀ * u * w₀ :=
    fun h ↦ hw₀_ne (mul_left_cancel (h.symm.trans (mul_one (s₀ * u)).symm))
  have hA_card : A.card = 4 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hsu_ne_suw]
    · simp [hsu_new.symm, hsuw_new.symm]
    · simp [hw₀_ne.symm, hsu_ne1.symm, hsuw_ne1.symm]
  have hDisjSA : ∀ x ∈ S, x ∉ A := by
    rw [hS_eq]; intro x hx hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hx with hxs | hxu | hxuw
    · subst x; rcases hA with h | h | h | h
      · exact hs₀_ne1 h
      · exact hs₀_new h
      · exact hu_ne1 (mul_left_cancel (h.symm.trans (mul_one s₀).symm))
      · exact hu_new <| z2Cube_mul_eq_one_iff.mp <| by
          calc u * w₀ = s₀ * (s₀ * (u * w₀)) := (z2Cube_cancel_left s₀ (u * w₀)).symm
            _ = s₀ * s₀ := by rw [← mul_assoc s₀ u w₀, ← h]
            _ = 1 := z2Cube_mul_self s₀
    · subst x; rcases hA with h | h | h | h
      · exact hu_ne1 h
      · exact hu_new h
      · exact hs₀_ne1 (mul_right_cancel (h.symm.trans (one_mul u).symm))
      · exact hs₀_new <| by
          have hc : (s₀ * u * w₀) * (u * w₀) = s₀ := by
            calc (s₀ * u * w₀) * (u * w₀) = s₀ * (u * u) * (w₀ * w₀) := by ac_rfl
              _ = s₀ := by rw [z2Cube_mul_self, z2Cube_mul_self, mul_one, mul_one]
          rw [← hc, ← h, z2Cube_cancel_left]
    · subst x; rcases hA with h | h | h | h
      · exact hu_new (z2Cube_mul_eq_one_iff.mp h)
      · exact hu_ne1 (mul_right_cancel (h.trans (one_mul w₀).symm))
      · exact hs₀_new <| by
          have hc : (s₀ * u) * u = s₀ := by rw [mul_assoc, z2Cube_mul_self, mul_one]
          rw [← hc, ← h, mul_comm, z2Cube_cancel_left]
      · exact hs₀_ne1 (mul_right_cancel (by rw [← mul_assoc]; exact h.symm.trans (one_mul _).symm))
  let H : Subgroup Z2Cube := z2CubeKleinSubgroup w₀ (s₀ * u)
  have hH_coe : (H : Set Z2Cube) = (A : Set Z2Cube) := rfl
  have hH_card : Nat.card H = 4 :=
    (Nat.card_coe_set_eq (H : Set Z2Cube)).trans (by rw [hH_coe, Set.ncard_coe_finset, hA_card])
  have hH_idx : H.index = 2 := by
    have hm := H.index_mul_card
    have hc8 : Nat.card Z2Cube = 8 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hH_card, hc8] at hm; omega
  have hSame (x y : Z2Cube) (hiff : x ∈ A ↔ y ∈ A) :
      ¬ (genCayleyGraph α (S : Set Z2Cube)).Adj x y := by
    intro hadj
    have hmemS : α x⁻¹ * y ∈ S := Finset.mem_coe.mp (hS.genCayleyGraph_adj.mp hadj)
    have hxyH : x * y ∈ H := (Subgroup.mul_mem_iff_of_index_two hH_idx).mpr
      (by simpa [← Finset.mem_coe, ← hH_coe] using hiff)
    have hωH : α x * x ∈ H := by
      change α x * x ∈ (A : Set Z2Cube)
      rcases hω_cases x with h | h <;> simp [A, h]
    have hprodH : α x⁻¹ * y ∈ H := by
      rw [z2Cube_inv, show α x * y = (α x * x) * (x * y) by
        rw [mul_assoc, ← mul_assoc x x, z2Cube_mul_self, one_mul]]
      exact H.mul_mem hωH hxyH
    exact hDisjSA _ hmemS (Finset.mem_coe.mp (hH_coe ▸ hprodH))
  exact nonempty_iso_hypercube_three_of_bipartite_four (by decide) hReg A hA_card
    (fun x hx y hy ↦ hSame x y (iff_of_true hx hy))
    (fun x hx y hy ↦ hSame x y (iff_of_false hx hy))

/-- Every cubic generalized Cayley graph on
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` ($\mathbb{Z}_2^3$)
is connected and integral. -/
theorem connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_two_cube
    {α : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))}
    {S : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))}
    (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2))))
    (hReg : (genCayleyGraph α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2)))).IsRegularOfDegree 3) :
    (genCayleyGraph α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2)))).Connected ∧
    (genCayleyGraph α (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2)))).IsIntegral := by
  obtain ⟨e⟩ := nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_zmod_two_cube hα hS hReg
  exact ⟨e.connected_iff.mpr connected_cubic_isIntegral_hypercubeGraph_three.1,
    e.isIntegral_iff.mpr (isIntegral_hypercubeGraph 3)⟩

end ElementaryAbelianTwo

/-! ### 2. Group Reductions for Elementary `2`-Groups and Order-`4` Cyclic Groups (Case 2) -/

section CaseOneAndTwoReductions

private def piSingletonEquiv (a : ℕ) :
    (∀ i : Fin [a].length, Multiplicative (ZMod [a][i])) ≃* Multiplicative (ZMod a) where
  toFun f := f ⟨0, by simp⟩
  invFun x i := match i with | ⟨0, _⟩ => x
  left_inv f := by ext ⟨i, _⟩; match i with | 0 => rfl
  right_inv _ := rfl; map_mul' _ _ := rfl

private def piPairEquiv (a b : ℕ) :
    (∀ i : Fin [a, b].length, Multiplicative (ZMod [a, b][i])) ≃*
      Multiplicative (ZMod a) × Multiplicative (ZMod b) where
  toFun f := (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv f := by ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
  right_inv _ := rfl; map_mul' _ _ := rfl

private def piTripleEquiv (a b c : ℕ) :
    (∀ i : Fin [a, b, c].length, Multiplicative (ZMod [a, b, c][i])) ≃*
      Multiplicative (ZMod a) × Multiplicative (ZMod b) × Multiplicative (ZMod c) where
  toFun f := (f ⟨0, by simp⟩, (f ⟨1, by simp⟩, f ⟨2, by simp⟩))
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv f := by ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  right_inv _ := rfl; map_mul' _ _ := rfl

private lemma list_eq_replicate_two {d : List ℕ} (h : ∀ x ∈ d, x = 2) :
    d.prod = 2 ^ d.length ∧ d = List.replicate d.length 2 := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 2 := h x List.mem_cons_self
    obtain ⟨hp, hr⟩ := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    exact ⟨by simp [hx, hp, pow_succ'], by rw [List.length_cons, List.replicate_succ, hx, ← hr]⟩

private lemma elementary_two_group_bussemakerCvetkovic {G : Type*} [CommGroup G] [Finite G]
    (hord : Nat.card G ∈ SimpleGraph.bussemakerCvetkovicOrders) (hsq1 : ∀ g : G, g ^ 2 = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2)) := by
  let d := CommGroup.invariantFactors G
  have hd_chain : AddCommGroup.IsInvariantFactorChain d :=
    CommGroup.isInvariantFactorChain_invariantFactors G
  have hall2 : ∀ x ∈ d, x = 2 := fun x hx ↦ by
    have hne : d ≠ [] := List.ne_nil_of_mem hx
    have h1lt : 1 < x := hd_chain.one_lt hx
    have hdvd_last : x ∣ d.getLast hne := hd_chain.dvd_getLast hne hx
    rw [CommGroup.getLast_invariantFactors_eq_exponent hne] at hdvd_last
    have hle2 : x ≤ 2 := Nat.le_of_dvd (by decide)
      (dvd_trans hdvd_last (Monoid.exponent_dvd_of_forall_pow_eq_one hsq1))
    omega
  obtain ⟨hp, hr⟩ := list_eq_replicate_two hall2
  have hp_mem : 2 ^ d.length ∈ SimpleGraph.bussemakerCvetkovicOrders := by
    rwa [← hp, CommGroup.prod_invariantFactors]
  obtain ⟨-, h30, -, -⟩ :=
    SimpleGraph.mem_bussemakerCvetkovicOrders_iff_bounds_even_dvd.mp hp_mem
  rw [SimpleGraph.mem_bussemakerCvetkovicOrders] at hp_mem
  have hlen_le : d.length ≤ 4 := by
    by_contra! hge5
    have h32 : 32 ≤ 2 ^ d.length :=
      le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hge5)
    omega
  have hlen23 : d.length = 2 ∨ d.length = 3 := by
    generalize d.length = k at hlen_le hp_mem; interval_cases k <;> simp at hp_mem ⊢
  rcases hlen23 with h2 | h3
  · obtain ⟨e⟩ := (CommGroup.invariantFactors_eq_iff.mp (by simpa [d, h2] using hr)).2
    exact Or.inl ⟨e.trans (piPairEquiv 2 2)⟩
  · obtain ⟨e⟩ := (CommGroup.invariantFactors_eq_iff.mp (by simpa [d, h3] using hr)).2
    exact Or.inr ⟨e.trans (piTripleEquiv 2 2 2)⟩

private lemma odd_list_prod_of_forall_odd {l : List ℕ} (h : ∀ x ∈ l, Odd x) : Odd l.prod := by
  induction l with
  | nil => exact odd_one
  | cons x xs ih =>
    exact (h x List.mem_cons_self).mul (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- If a finite commutative group `G` of Bussemaker–Cvetković order is not an elementary abelian
`2`-group (`∃ g : G, g ^ 2 ≠ 1`) and admits no `3`-element square-free subset, then `G` is
isomorphic to `Multiplicative (ZMod 4)` ($\mathbb{Z}_4$). -/
theorem nonempty_mulEquiv_zmod_four_of_not_exists_isSquareFreeSet_card_three
    {G : Type*} [CommGroup G] [Finite G]
    (hord : Nat.card G ∈ SimpleGraph.bussemakerCvetkovicOrders) (hnot2 : ∃ g : G, g ^ 2 ≠ 1)
    (hnosq : ¬ ∃ S : Finset G, S.card = 3 ∧ IsSquareFreeSet (S : Set G)) :
    Nonempty (G ≃* Multiplicative (ZMod 4)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨_, -, hEven, -⟩ :=
    SimpleGraph.mem_bussemakerCvetkovicOrders_iff_bounds_even_dvd.mp hord
  let d := CommGroup.invariantFactors G
  have hd_chain : AddCommGroup.IsInvariantFactorChain d :=
    CommGroup.isInvariantFactorChain_invariantFactors G
  have hd_prod : d.prod = Nat.card G := CommGroup.prod_invariantFactors G
  obtain ⟨x₀, hx₀d, hx₀_even⟩ : ∃ x ∈ d, Even x := by
    by_contra! hall_odd
    have hodd : Odd d.prod :=
      odd_list_prod_of_forall_odd hall_odd
    rw [hd_prod] at hodd; exact (Nat.not_even_iff_odd.mpr hodd) hEven
  obtain ⟨i₀, hi₀_lt, rfl⟩ := List.getElem_of_mem hx₀d
  let idx : Fin d.length := ⟨i₀, hi₀_lt⟩
  have hpos_i₀ : 1 < d[idx] := hd_chain.one_lt (List.getElem_mem hi₀_lt)
  obtain ⟨k, hk0⟩ := hx₀_even
  have hk : d[idx] = k + k := hk0
  obtain ⟨eInv⟩ := CommGroup.nonempty_mulEquiv_invariantFactors (G := G)
  let tPi : ∀ i : Fin d.length, Multiplicative (ZMod d[i]) := fun i ↦
    if h : i = idx then h ▸ Multiplicative.ofAdd (k : ZMod d[idx]) else 1
  have htPi_ne : tPi ≠ 1 := fun h1 ↦ by
    have hi := congrFun h1 idx; simp only [tPi, dite_true, Pi.one_apply] at hi
    have : NeZero d[idx] := ⟨by omega⟩
    have hv := congrArg (fun z ↦ (Multiplicative.toAdd z).val) hi
    rw [toAdd_ofAdd, toAdd_one, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have htPi_sq : tPi * tPi = 1 := by
    ext i; by_cases h : i = idx
    · subst h; simp only [Pi.mul_apply, Pi.one_apply, tPi, dite_true]
      change Multiplicative.ofAdd ((k : ZMod d[idx]) + (k : ZMod d[idx])) = 1
      rw [show (k : ZMod d[idx]) + (k : ZMod d[idx]) = ((d[idx] : ℕ) : ZMod d[idx]) by
        rw [hk]; push_cast; ring, ZMod.natCast_self]; rfl
    · simp [tPi, h]
  let t₀ : G := eInv.symm tPi
  have ht₀_ne : t₀ ≠ 1 := fun h1 ↦ htPi_ne (eInv.symm.injective (h1.trans (map_one _).symm))
  have ht₀_sq : t₀ * t₀ = 1 := by rw [← map_mul, htPi_sq, map_one]
  let sqHom : G →* G :=
    { toFun := fun g ↦ g * g
      map_one' := mul_one 1
      map_mul' := fun _ _ ↦ by ac_rfl }
  have : Nontrivial sqHom.ker :=
    ⟨⟨1, sqHom.ker.one_mem⟩, ⟨t₀, ht₀_sq⟩, fun h ↦ ht₀_ne (congrArg Subtype.val h).symm⟩
  have hKer_ge2 : 2 ≤ Nat.card sqHom.ker := Finite.one_lt_card
  have hIdx : sqHom.ker.index = Nat.card sqHom.range :=
    (Subgroup.index_eq_card sqHom.ker).trans
      (Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv)
  have hMul : Nat.card sqHom.range * Nat.card sqHom.ker = Nat.card G := by
    rw [← hIdx, sqHom.ker.index_mul_card]
  have hRange_le : 2 * Nat.card sqHom.range ≤ Nat.card G := by nlinarith
  let N : Finset G := Finset.univ.filter fun x : G ↦ ¬ IsSquare x
  have hCompl : Nᶜ = (sqHom.range : Set G).toFinset := by
    ext x
    rw [Finset.mem_compl, Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe,
      MonoidHom.mem_range]
    exact ⟨fun h ↦ by
      have ⟨y, hy⟩ : IsSquare x := by by_contra hns; exact h ⟨Finset.mem_univ x, hns⟩
      exact ⟨y, hy.symm⟩,
    fun ⟨y, hy⟩ hN ↦ hN.2 ⟨y, hy.symm⟩⟩
  have hN_add : N.card + Nat.card sqHom.range = Nat.card G := by
    have hc := Finset.card_add_card_compl N
    rwa [hCompl, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  have hCard4 : Nat.card G = 4 := by
    by_contra hne4; rw [SimpleGraph.mem_bussemakerCvetkovicOrders] at hord
    have hge6 : 6 ≤ Nat.card G := by omega
    obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq (s := N) (by omega : 3 ≤ N.card)
    exact hnosq ⟨S, hScard, fun x hx ↦ (Finset.mem_filter.mp (hSN hx)).2⟩
  rw [hCard4] at hd_prod
  match hd_eq : d with
  | [] => simp [hd_eq] at hd_prod
  | [a] =>
    simp only [hd_eq, List.prod_singleton] at hd_prod; subst hd_prod
    obtain ⟨e⟩ := (CommGroup.invariantFactors_eq_iff.mp hd_eq).2
    exact ⟨e.trans (piSingletonEquiv 4)⟩
  | [a, b] =>
    rw [hd_eq] at hd_chain hd_prod
    obtain ⟨ha1, _, hb_c⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp hd_chain
    have hb1 : 1 < b := AddCommGroup.isInvariantFactorChain_singleton_iff.mp hb_c
    simp only [List.prod_cons, List.prod_nil, mul_one] at hd_prod
    have ha2 : a = 2 := by nlinarith
    have hb2 : b = 2 := by nlinarith
    subst ha2 hb2; obtain ⟨e⟩ := (CommGroup.invariantFactors_eq_iff.mp hd_eq).2
    let e2 := e.trans (piPairEquiv 2 2); obtain ⟨g, hg⟩ := hnot2
    exact absurd (e2.injective (by rw [sq, map_mul, z2Sq_mul_self, map_one])) hg
  | a :: b :: c :: rest =>
    rw [hd_eq] at hd_chain hd_prod
    have ha2 : 2 ≤ a := hd_chain.one_lt List.mem_cons_self
    have hb2 : 2 ≤ b := hd_chain.one_lt (List.mem_cons_of_mem a List.mem_cons_self)
    have hc2 : 2 ≤ c :=
      hd_chain.one_lt (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
    have hpos : 1 ≤ rest.prod := Nat.one_le_iff_ne_zero.mpr <| List.prod_ne_zero fun h0 ↦
      absurd (hd_chain.one_lt (List.mem_cons_of_mem a
        (List.mem_cons_of_mem b (List.mem_cons_of_mem c h0)))) (by decide)
    simp only [List.prod_cons] at hd_prod
    have hcr2 : 2 ≤ c * rest.prod := by nlinarith
    have hbcr4 : 4 ≤ b * (c * rest.prod) := by nlinarith
    nlinarith

/-- `Multiplicative (ZMod 4)` ($\mathbb{Z}_4$) admits no cubic generalized Cayley graph. -/
theorem not_exists_cubic_genCayleyGraph_zmod_four :
    ¬ ∃ (α : MulAut (Multiplicative (ZMod 4))) (S : Finset (Multiplicative (ZMod 4))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (Multiplicative (ZMod 4))) ∧
        (genCayleyGraph α (S : Set (Multiplicative (ZMod 4)))).IsRegularOfDegree 3 :=
  not_exists_cubic_genCayleyGraph_of_card_four (by decide)

end CaseOneAndTwoReductions

/-! ### 3. Cyclic Groups $\mathbb{Z}_6$ and $\mathbb{Z}_8$ (Case 3) and Main Classification -/

section CaseThreeAndMainTheorem

private lemma mulAut_zmod_apply {n : ℕ} [NeZero n] (α : MulAut (Multiplicative (ZMod n)))
    (x : ZMod n) :
    α (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (x * Multiplicative.toAdd (α (Multiplicative.ofAdd 1))) := by
  let u := Multiplicative.toAdd (α (Multiplicative.ofAdd 1))
  have hnat : ∀ k : ℕ, α (Multiplicative.ofAdd (k : ZMod n)) =
      Multiplicative.ofAdd ((k : ZMod n) * u) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hmul : Multiplicative.ofAdd (((k + 1 : ℕ) : ZMod n)) =
          Multiplicative.ofAdd (k : ZMod n) * Multiplicative.ofAdd 1 := by
        push_cast; rfl
      rw [hmul, map_mul, ih]
      change Multiplicative.ofAdd ((k : ZMod n) * u + u) = _
      push_cast; ring_nf
  have hx : x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [hx]
  rw [hnat x.val, ← hx]

private lemma zmod6_sq_eq_one (u : ZMod 6) (h : u * u = 1) : u = 1 ∨ u = 5 := by
  decide +revert

private lemma zmod8_sq_eq_one (u : ZMod 8) (h : u * u = 1) :
    u = 1 ∨ (u = 3 ∨ u = 5) ∨ u = 7 := by decide +revert

private lemma zmod8_coboundary_three_five (u x : ZMod 8) (hu : u = 3 ∨ u = 5) (h : x * u = -x) :
    ∃ g : ZMod 8, -(g * u) + g = x := by decide +revert

/-- `Multiplicative (ZMod 6)` ($\mathbb{Z}_6$) admits a cubic generalized Cayley graph. -/
theorem exists_cubic_genCayleyGraph_zmod_six :
    ∃ (α : MulAut (Multiplicative (ZMod 6))) (S : Finset (Multiplicative (ZMod 6))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (Multiplicative (ZMod 6))) ∧
        (genCayleyGraph α (S : Set (Multiplicative (ZMod 6)))).IsRegularOfDegree 3 := by
  let S : Finset (Multiplicative (ZMod 6)) :=
    {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3, Multiplicative.ofAdd 5}
  have hsq : IsSquareFreeSet (S : Set (Multiplicative (ZMod 6))) := by
    intro x hx ⟨y, hy⟩; have hx' : x ∈ S := Finset.mem_coe.mp hx; revert x y hx' hy; decide +revert
  have hα : IsInvolutory (invAut (Multiplicative (ZMod 6))) :=
    isInvolutory_invAut_iff.mpr ⟨Multiplicative.ofAdd 1, by decide⟩
  exact ⟨invAut _, S, hα, hsq.isGenCayleySet_invAut,
    hsq.isGenCayleySet_invAut.isRegularOfDegree_coe_iff.mpr (by decide)⟩

/-- Every cubic generalized Cayley graph of `Multiplicative (ZMod 6)` ($\mathbb{Z}_6$) is
connected and integral. -/
theorem connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_six
    {α : MulAut (Multiplicative (ZMod 6))} {S : Finset (Multiplicative (ZMod 6))}
    (hα : IsInvolutory α) (hS : IsGenCayleySet α (S : Set (Multiplicative (ZMod 6))))
    (hReg : (genCayleyGraph α (S : Set (Multiplicative (ZMod 6)))).IsRegularOfDegree 3) :
    (genCayleyGraph α (S : Set (Multiplicative (ZMod 6)))).Connected ∧
      (genCayleyGraph α (S : Set (Multiplicative (ZMod 6)))).IsIntegral := by
  let u := Multiplicative.toAdd (α (Multiplicative.ofAdd 1))
  have hu2 : u * u = 1 := by
    have h := hα.apply_apply (Multiplicative.ofAdd 1)
    rw [mulAut_zmod_apply, mulAut_zmod_apply, one_mul] at h; exact congrArg Multiplicative.toAdd h
  have hα_inv : α = invAut (Multiplicative (ZMod 6)) := by
    rcases zmod6_sq_eq_one u hu2 with hu1 | hu5
    · exfalso; apply hα.ne_one; ext g
      simpa [u, hu1] using mulAut_zmod_apply α (Multiplicative.toAdd g)
    · ext g; have hg := mulAut_zmod_apply α (Multiplicative.toAdd g)
      rw [ofAdd_toAdd] at hg; rw [hg, invAut_apply]
      change Multiplicative.ofAdd (Multiplicative.toAdd g * u) =
        Multiplicative.ofAdd (-Multiplicative.toAdd g)
      rw [hu5]; congr 1; rw [show (5 : ZMod 6) = -1 by decide]; ring
  subst hα_inv
  have hcard : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  have hsq : IsSquareFreeSet (S : Set (Multiplicative (ZMod 6))) := isGenCayleySet_invAut_iff.mp hS
  have hall := (forall_cayleySumGraph_card_three_connected_and_isIntegral_iff
    ⟨S, hcard, hsq⟩).mpr (Or.inr (Or.inl ⟨MulEquiv.refl _⟩)) S hcard hsq
  let eIso : cayleySumGraph (S : Set (Multiplicative (ZMod 6))) ≃g
      genCayleyGraph (invAut (Multiplicative (ZMod 6))) (S : Set (Multiplicative (ZMod 6))) :=
    cayleySumGraph_eq_genCayleyGraph_invAut (S : Set (Multiplicative (ZMod 6))) ▸
      SimpleGraph.Iso.refl
  exact ⟨eIso.connected_iff.mp hall.1, eIso.isIntegral_iff.mp hall.2⟩

/-- `Multiplicative (ZMod 8)` ($\mathbb{Z}_8$) admits a cubic generalized Cayley graph. -/
theorem exists_cubic_genCayleyGraph_zmod_eight :
    ∃ (α : MulAut (Multiplicative (ZMod 8))) (S : Finset (Multiplicative (ZMod 8))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (Multiplicative (ZMod 8))) ∧
        (genCayleyGraph α (S : Set (Multiplicative (ZMod 8)))).IsRegularOfDegree 3 := by
  let S : Finset (Multiplicative (ZMod 8)) :=
    {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3, Multiplicative.ofAdd 5}
  have hsq : IsSquareFreeSet (S : Set (Multiplicative (ZMod 8))) := by
    intro x hx ⟨y, hy⟩; have hx' : x ∈ S := Finset.mem_coe.mp hx; revert x y hx' hy; decide +revert
  have hα : IsInvolutory (invAut (Multiplicative (ZMod 8))) :=
    isInvolutory_invAut_iff.mpr ⟨Multiplicative.ofAdd 1, by decide⟩
  exact ⟨invAut _, S, hα, hsq.isGenCayleySet_invAut,
    hsq.isGenCayleySet_invAut.isRegularOfDegree_coe_iff.mpr (by decide)⟩

/-- Every cubic generalized Cayley graph of `Multiplicative (ZMod 8)` ($\mathbb{Z}_8$) is
connected and integral. -/
theorem connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_eight
    {α : MulAut (Multiplicative (ZMod 8))} {S : Finset (Multiplicative (ZMod 8))}
    (hα : IsInvolutory α) (hS : IsGenCayleySet α (S : Set (Multiplicative (ZMod 8))))
    (hReg : (genCayleyGraph α (S : Set (Multiplicative (ZMod 8)))).IsRegularOfDegree 3) :
    (genCayleyGraph α (S : Set (Multiplicative (ZMod 8)))).Connected ∧
      (genCayleyGraph α (S : Set (Multiplicative (ZMod 8)))).IsIntegral := by
  have hcard : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  let u := Multiplicative.toAdd (α (Multiplicative.ofAdd 1))
  have hu2 : u * u = 1 := by
    have h := hα.apply_apply (Multiplicative.ofAdd 1)
    rw [mulAut_zmod_apply, mulAut_zmod_apply, one_mul] at h; exact congrArg Multiplicative.toAdd h
  have hα_inv : α = invAut (Multiplicative (ZMod 8)) := by
    rcases zmod8_sq_eq_one u hu2 with hu1 | hu35 | hu7
    · exfalso; apply hα.ne_one; ext g
      simpa [u, hu1] using mulAut_zmod_apply α (Multiplicative.toAdd g)
    · exfalso
      have hΩ : genCayleyBigOmega α = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z hzBig ↦ ?_
        obtain ⟨hnotOm, hz⟩ := mem_genCayleyBigOmega.mp hzBig
        apply hnotOm; rw [mem_genCayleyOmega]
        have hz' := mulAut_zmod_apply α (Multiplicative.toAdd z)
        rw [ofAdd_toAdd, hz] at hz'
        obtain ⟨g, hg⟩ := zmod8_coboundary_three_five u (Multiplicative.toAdd z) hu35
          (congrArg Multiplicative.toAdd hz'.symm)
        refine ⟨Multiplicative.ofAdd g, ?_⟩
        rw [map_inv, mulAut_zmod_apply]
        change Multiplicative.ofAdd (-(g * u) + g) = Multiplicative.ofAdd (Multiplicative.toAdd z)
        rw [hg, ofAdd_toAdd]
      exact not_exists_isGenCayleySet_coe_odd_of_genCayleyBigOmega_eq_empty hΩ
        ⟨S, hS, by rw [hcard]; decide⟩
    · ext g; have hg := mulAut_zmod_apply α (Multiplicative.toAdd g)
      rw [ofAdd_toAdd] at hg; rw [hg, invAut_apply]
      change Multiplicative.ofAdd (Multiplicative.toAdd g * u) =
        Multiplicative.ofAdd (-Multiplicative.toAdd g)
      rw [hu7]; congr 1; rw [show (7 : ZMod 8) = -1 by decide]; ring
  subst hα_inv
  have hsq : IsSquareFreeSet (S : Set (Multiplicative (ZMod 8))) := isGenCayleySet_invAut_iff.mp hS
  have hall := (forall_cayleySumGraph_card_three_connected_and_isIntegral_iff
    ⟨S, hcard, hsq⟩).mpr (Or.inr (Or.inr ⟨MulEquiv.refl _⟩)) S hcard hsq
  let eIso : cayleySumGraph (S : Set (Multiplicative (ZMod 8))) ≃g
      genCayleyGraph (invAut (Multiplicative (ZMod 8))) (S : Set (Multiplicative (ZMod 8))) :=
    cayleySumGraph_eq_genCayleyGraph_invAut (S : Set (Multiplicative (ZMod 8))) ▸
      SimpleGraph.Iso.refl
  exact ⟨eIso.connected_iff.mp hall.1, eIso.isIntegral_iff.mp hall.2⟩

/-- **Classification of finite commutative groups whose cubic generalized Cayley graphs are all
connected and integral (`Finset` form)**: assuming a finite commutative group `G` admits a cubic
generalized Cayley graph, all cubic generalized Cayley graphs of `G` are connected and integral if
and only if `G` is isomorphic to $\mathbb{Z}_6$, $\mathbb{Z}_2^3$, or $\mathbb{Z}_8$. -/
theorem forall_cubic_genCayleyGraph_connected_and_isIntegral_comm_finset_iff
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hex : ∃ (α : MulAut G) (S : Finset G), IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3) :
    (∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧
        (genCayleyGraph α (S : Set G)).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  constructor
  · intro hall
    have hord : Nat.card G ∈ SimpleGraph.bussemakerCvetkovicOrders :=
      natCard_mem_bussemakerCvetkovicOrders_of_all_cubic_genCayley hex hall
    by_cases helem : ∀ g : G, g ^ 2 = 1
    · rcases elementary_two_group_bussemakerCvetkovic hord helem with h22 | h222
      · obtain ⟨e⟩ := h22
        exact absurd (exists_cubic_genCayleyGraph_of_mulEquiv e hex)
          not_exists_cubic_genCayleyGraph_zmod_two_sq
      · exact Or.inr (Or.inl h222)
    · push Not at helem
      by_cases hexSq : ∃ S : Finset G, S.card = 3 ∧ IsSquareFreeSet (S : Set G)
      · have hInv : IsInvolutory (invAut G) := isInvolutory_invAut_iff.mpr helem
        have hallCay : ∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
            (cayleySumGraph (S : Set G)).Connected ∧
              (cayleySumGraph (S : Set G)).IsIntegral := by
          intro S hcard hsq
          have hSgen : IsGenCayleySet (invAut G) (S : Set G) := hsq.isGenCayleySet_invAut
          have hReg : (genCayleyGraph (invAut G) (S : Set G)).IsRegularOfDegree 3 :=
            hSgen.isRegularOfDegree_coe_iff.mpr hcard
          obtain ⟨hConn, hInt⟩ := hall (invAut G) S hInv hSgen hReg
          have heq := cayleySumGraph_eq_genCayleyGraph_invAut (S : Set G)
          let eIso : cayleySumGraph (S : Set G) ≃g genCayleyGraph (invAut G) (S : Set G) :=
            heq ▸ SimpleGraph.Iso.refl
          exact ⟨eIso.connected_iff.mpr hConn, eIso.isIntegral_iff.mpr hInt⟩
        rcases (forall_cayleySumGraph_card_three_connected_and_isIntegral_iff hexSq).mp hallCay
          with h22 | h6 | h8
        · obtain ⟨e⟩ := h22
          obtain ⟨g, hg⟩ := helem
          exact absurd (e.injective (by rw [sq, map_mul, z2Sq_mul_self, map_one])) hg
        · exact Or.inl h6
        · exact Or.inr (Or.inr h8)
      · obtain ⟨e⟩ := nonempty_mulEquiv_zmod_four_of_not_exists_isSquareFreeSet_card_three
          hord helem hexSq
        exact absurd (exists_cubic_genCayleyGraph_of_mulEquiv e hex)
          not_exists_cubic_genCayleyGraph_zmod_four
  · intro hor; rcases hor with h6 | h222 | h8
    · obtain ⟨e⟩ := h6
      exact forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e.symm
        fun _ _ hα hS hReg ↦ connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_six hα hS hReg
    · obtain ⟨e⟩ := h222
      exact forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e.symm
        fun _ _ hα hS hReg ↦
          connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_two_cube hα hS hReg
    · obtain ⟨e⟩ := h8
      exact forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e.symm
        fun _ _ hα hS hReg ↦ connected_and_isIntegral_of_cubic_genCayleyGraph_zmod_eight hα hS hReg

/-- **Classification of finite commutative groups whose cubic generalized Cayley graphs are all
connected and integral (`Set` form)**: assuming a finite commutative group `G` admits a cubic
generalized Cayley graph, all cubic generalized Cayley graphs of `G` are connected and integral if
and only if `G` is isomorphic to $\mathbb{Z}_6$, $\mathbb{Z}_2^3$, or $\mathbb{Z}_8$. -/
theorem forall_cubic_genCayleyGraph_connected_and_isIntegral_comm_iff
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hex : ∃ (α : MulAut G) (S : Set G) (_ : DecidablePred (· ∈ S)),
      IsInvolutory α ∧ IsGenCayleySet α S ∧ (genCayleyGraph α S).IsRegularOfDegree 3) :
    (∀ (α : MulAut G) (S : Set G) [DecidablePred (· ∈ S)],
      IsInvolutory α → IsGenCayleySet α S → (genCayleyGraph α S).IsRegularOfDegree 3 →
      (genCayleyGraph α S).Connected ∧ (genCayleyGraph α S).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  rw [forall_cubic_genCayleyGraph_set_iff_finset]
  exact forall_cubic_genCayleyGraph_connected_and_isIntegral_comm_finset_iff
    (exists_cubic_genCayleyGraph_set_iff_finset.mp hex)

end CaseThreeAndMainTheorem

end Papers.arxiv_2310_19370
