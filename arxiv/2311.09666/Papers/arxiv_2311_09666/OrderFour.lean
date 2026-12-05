module

public import Papers.arxiv_2311_09666.RegularCompleteMap
public import Papers.arxiv_2311_09666.FrobeniusAffine
public import Papers.arxiv_2311_09666.CentralExtAGL
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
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
# Orientably-Regular Embeddings of $K_4^{(t)}$ (Section 6, Proposition 3, Table 3)

Formalization of the exceptional case $q = 4$ of Gyürki–Pavlíková–Širáň (`arXiv:2311.09666`):
1. Presentation `\eqref{eq:q=4}` (`orderFourRelators`), `orderFourQuotientMulEquiv` onto
   $\mathrm{AGL}(1, 4)$, finiteness, $|G| \le 12t$, and congruence invariance mod $t$.
2. Explicit group models `OrderFourGroupA` ($V_4 \rtimes C_{3t}$) and `OrderFourGroupB`
   ($(Q_8 \rtimes C_{3t}) / Z_0$) with explicit presentation isomorphisms.
3. Proposition 3: `prop_q_eq_four_forward`, `prop_q_eq_four_converse`,
   and `prop_q_eq_four_commutator_of_admissible`.
4. Complete classification of $K_4^{(t)}$ maps (`orderFourMap`, `exists_iso_orderFourMap`,
   `orderFourMap_iso_iff`, `card_completeMultigraphMapClass_four`), Schläfli type, genus,
   and all nine rows of Table 3.
5. Section 7 properties for $q = 4$: `isReflexible_orderFourMap`, `isSelfDual_orderFourMap_iff`,
   `isBalancedCayleyMap_orderFour_caseA`, and `not_isCayleyMap_orderFour_caseB`.
-/

public section

namespace Papers.arxiv_2311_09666

open PaperLib TauCeti
open scoped PaperLib.RibbonGraph

/-! ### 1. Presentation `\eqref{eq:q=4}` and the `AGL(1, 4)` Quotient Bound -/

section Presentation

/-- Existence of a primitive element `ω` of order `3` in `(GaloisField 2 2)ˣ`. -/
theorem exists_primitive_gf4 : ∃ ω : (GaloisField 2 2)ˣ, orderOf ω = 3 := by
  have hcard : Nat.card (GaloisField 2 2)ˣ = 3 := by
    rw [Nat.card_units, GaloisField.card 2 2 (by decide)]; norm_num
  have _ : Nontrivial (GaloisField 2 2)ˣ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ω, hω⟩ := exists_ne (1 : (GaloisField 2 2)ˣ)
  exact ⟨ω, (Nat.prime_three.eq_one_or_self_of_dvd _ (hcard ▸ orderOf_dvd_natCard ω)).resolve_left
    fun h1 ↦ hω (orderOf_eq_one_iff.mp h1)⟩

private lemma gf4_one_add_add_sq {ω : (GaloisField 2 2)ˣ} (hω : orderOf ω = 3) :
    (1 : GaloisField 2 2) + ω + (ω : GaloisField 2 2) ^ 2 = 0 := by
  have hpow : ((ω : (GaloisField 2 2)ˣ) : GaloisField 2 2) ^ 3 = 1 := by
    have h := congrArg Units.val (hω ▸ pow_orderOf_eq_one ω)
    simpa [Units.val_pow_eq_pow_val, Units.val_one] using h
  have hne : (ω : GaloisField 2 2) ≠ 1 := fun h1 ↦ by
    have : ω = 1 := Units.ext h1; rw [this, orderOf_one] at hω; omega
  exact (mul_eq_zero.mp (show ((ω : GaloisField 2 2) - 1) * (1 + ω + (ω : GaloisField 2 2) ^ 2) = 0
    by linear_combination hpow)).resolve_left (sub_ne_zero.mpr hne)

private lemma gf4_cases {ω : (GaloisField 2 2)ˣ} (hω : orderOf ω = 3) (v : GaloisField 2 2) :
    v = 0 ∨ v = 1 ∨ v = ω ∨ v = 1 + ω := by
  classical
  have hω1 : (ω : GaloisField 2 2) ≠ 1 := fun h ↦ by
    have : ω = 1 := Units.ext h; rw [this, orderOf_one] at hω; omega
  have h1ω0 : (1 : GaloisField 2 2) + ω ≠ 0 := fun h ↦ hω1 (CharTwo.add_eq_zero.mp h).symm
  have h1ω1 : (1 : GaloisField 2 2) + ω ≠ 1 := fun h ↦ ω.ne_zero (by linear_combination h)
  have h1ωω : (1 : GaloisField 2 2) + ω ≠ ω := fun h ↦ one_ne_zero (by linear_combination h)
  have _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let S : Finset (GaloisField 2 2) := {0, 1, (ω : GaloisField 2 2), 1 + (ω : GaloisField 2 2)}
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S <| by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide),
      Finset.card_insert_of_notMem (by simp [zero_ne_one, ω.ne_zero.symm, h1ω0.symm]),
      Finset.card_insert_of_notMem (by simp [hω1.symm, h1ω1.symm]),
      Finset.card_pair h1ωω.symm]; norm_num
  simpa [S] using (hSu.symm ▸ Finset.mem_univ v : v ∈ S)

/-- Relators of `\eqref{eq:q=4}` in `FreeGroup (Fin 2)` (`0` = $x$, `1` = $y$). -/
@[expose] def orderFourRelators (t : ℕ) (a e : ℤ) : Set (FreeGroup (Fin 2)) :=
  { FreeGroup.of 0 ^ 3 * FreeGroup.of 1 ^ (-3 * a), FreeGroup.of 1 ^ (3 * t),
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 2, rcomm (FreeGroup.of 0) (FreeGroup.of 1 ^ 3),
    rcomm (FreeGroup.of 0 * FreeGroup.of 1) (FreeGroup.of 1 * FreeGroup.of 0) *
      FreeGroup.of 1 ^ (-3 * e) }

/-- Universal homomorphism out of `PresentedGroup (orderFourRelators t a e)` sending `of 0 ↦ x`
and `of 1 ↦ y`. -/
def orderFourLift {H : Type*} [Group H] {t : ℕ} {a e : ℤ} (x y : H)
    (hx3 : x ^ 3 = y ^ (3 * a)) (hy3t : y ^ (3 * t) = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hcomm : Commute x (y ^ 3)) (hrc : rcomm (x * y) (y * x) = y ^ (3 * e)) :
    PresentedGroup (orderFourRelators t a e) →* H :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then x else y) <| by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;>
      simp [hx3, hy3t, hxy2, map_rcomm, rcomm_eq_one_iff_commute, hcomm, hrc, neg_mul, zpow_neg]

@[simp] theorem orderFourLift_of_zero {H : Type*} [Group H] {t : ℕ} {a e : ℤ} (x y : H)
    (hx3 : x ^ 3 = y ^ (3 * a)) (hy3t : y ^ (3 * t) = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hcomm : Commute x (y ^ 3)) (hrc : rcomm (x * y) (y * x) = y ^ (3 * e)) :
    orderFourLift x y hx3 hy3t hxy2 hcomm hrc (PresentedGroup.of 0) = x := by simp [orderFourLift]

@[simp] theorem orderFourLift_of_one {H : Type*} [Group H] {t : ℕ} {a e : ℤ} (x y : H)
    (hx3 : x ^ 3 = y ^ (3 * a)) (hy3t : y ^ (3 * t) = 1) (hxy2 : (x * y) ^ 2 = 1)
    (hcomm : Commute x (y ^ 3)) (hrc : rcomm (x * y) (y * x) = y ^ (3 * e)) :
    orderFourLift x y hx3 hy3t hxy2 hcomm hrc (PresentedGroup.of 1) = y := by simp [orderFourLift]

private lemma orderFour_rel_cube (t : ℕ) (a e : ℤ) :
    (PresentedGroup.of 0 : PresentedGroup (orderFourRelators t a e)) ^ 3 =
      (PresentedGroup.of 1) ^ (3 * a) := by
  have h := PresentedGroup.one_of_mem (rels := orderFourRelators t a e)
    (show FreeGroup.of 0 ^ 3 * FreeGroup.of 1 ^ (-3 * a) ∈ _ by simp [orderFourRelators])
  rw [map_mul, map_pow, map_zpow, neg_mul, zpow_neg] at h; exact eq_of_mul_inv_eq_one h

private lemma orderFour_rel_y_pow (t : ℕ) (a e : ℤ) :
    (PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ (3 * t) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := orderFourRelators t a e)
    (show FreeGroup.of 1 ^ (3 * t) ∈ _ by simp [orderFourRelators])
  rwa [map_pow] at h

private lemma orderFour_rel_xy_sq (t : ℕ) (a e : ℤ) :
    ((PresentedGroup.of 0 : PresentedGroup (orderFourRelators t a e)) *
      PresentedGroup.of 1) ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := orderFourRelators t a e)
    (show (FreeGroup.of 0 * FreeGroup.of 1) ^ 2 ∈ _ by simp [orderFourRelators])
  rwa [map_pow, map_mul] at h

private lemma orderFour_rel_comm_y3 (t : ℕ) (a e : ℤ) :
    Commute (PresentedGroup.of 0 : PresentedGroup (orderFourRelators t a e))
      (PresentedGroup.of 1 ^ 3) := by
  have h := PresentedGroup.one_of_mem (rels := orderFourRelators t a e)
    (show rcomm (FreeGroup.of 0) (FreeGroup.of 1 ^ 3) ∈ _ by simp [orderFourRelators])
  rwa [map_rcomm, map_pow, rcomm_eq_one_iff_commute] at h

private lemma orderFour_rel_comm_xy_yx (t : ℕ) (a e : ℤ) :
    rcomm ((PresentedGroup.of 0 : PresentedGroup (orderFourRelators t a e)) * PresentedGroup.of 1)
      (PresentedGroup.of 1 * PresentedGroup.of 0) = PresentedGroup.of 1 ^ (3 * e) := by
  have h := PresentedGroup.one_of_mem (rels := orderFourRelators t a e)
    (show rcomm (FreeGroup.of 0 * FreeGroup.of 1) (FreeGroup.of 1 * FreeGroup.of 0) *
      FreeGroup.of 1 ^ (-3 * e) ∈ _ by simp [orderFourRelators])
  rw [map_mul, map_rcomm, map_mul, map_mul, map_zpow, neg_mul, zpow_neg] at h
  exact eq_of_mul_inv_eq_one h

private lemma orderFour_closure_eq_top (t : ℕ) (a e : ℤ) :
    Subgroup.closure ({(PresentedGroup.of 0 : PresentedGroup (orderFourRelators t a e)),
      PresentedGroup.of 1} : Set _) = ⊤ := by
  rw [← PresentedGroup.closure_range_of (orderFourRelators t a e)]
  congr 1; ext g; simp [Fin.exists_fin_two, eq_comm]

private lemma orderFour_closure_y_z_eq_top (t : ℕ) (a e : ℤ) :
    Subgroup.closure ({(PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)),
      PresentedGroup.of 0 * PresentedGroup.of 1} : Set _) = ⊤ := by
  rw [eq_top_iff, ← orderFour_closure_eq_top t a e, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [show (PresentedGroup.of 0 : PresentedGroup (orderFourRelators t a e)) =
        (PresentedGroup.of 0 * PresentedGroup.of 1) * (PresentedGroup.of 1)⁻¹ by group]
    exact mul_mem (Subgroup.subset_closure (by simp)) (inv_mem (Subgroup.subset_closure (by simp)))
  · exact Subgroup.subset_closure (by simp)

/-- In `PresentedGroup (orderFourRelators t a e)`, `N = ⟨y^3⟩` is central. -/
theorem orderFour_zpowers_y_cube_le_center (t : ℕ) (a e : ℤ) :
    Subgroup.zpowers ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3) ≤
      Subgroup.center (PresentedGroup (orderFourRelators t a e)) := by
  rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
  have hle : (⊤ : Subgroup (PresentedGroup (orderFourRelators t a e))) ≤
      Subgroup.centralizer {PresentedGroup.of 1 ^ 3} := by
    rw [← orderFour_closure_eq_top t a e, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (orderFour_rel_comm_y3 t a e).eq
    · exact Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl _).pow_right 3).eq
  exact fun g ↦ Subgroup.mem_centralizer_singleton_iff.mp (hle trivial)

/-- `N = ⟨y^3⟩` is normal in `PresentedGroup (orderFourRelators t a e)`. -/
theorem orderFour_normal_zpowers_y_cube (t : ℕ) (a e : ℤ) :
    (Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3)).Normal :=
  Subgroup.normal_of_le_center (orderFour_zpowers_y_cube_le_center t a e)

/-- The central subgroup `N = ⟨y^3⟩` has cardinality dividing `t`. -/
theorem orderFour_card_zpowers_y_cube_dvd {t : ℕ} (ht : 1 ≤ t) (a e : ℤ) :
    Nat.card (Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3)) ∣ t := by
  have hpow : ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3) ^ t = 1 := by
    rw [← pow_mul]; exact orderFour_rel_y_pow t a e
  have _ : Finite (Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3)) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨t, by omega, hpow⟩).finite_zpowers
  rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hpow

private lemma card_le_twelve_of_two_three_three {Q : Type*} [Group Q] {u v : Q}
    (hu3 : u ^ 3 = 1) (hv3 : v ^ 3 = 1) (huv2 : (u * v) ^ 2 = 1)
    (hgen : Subgroup.closure ({u, v} : Set Q) = ⊤) : Finite Q ∧ Nat.card Q ≤ 12 := by
  classical
  have hvuv : v * u * v = u⁻¹ := by
    have h1 : u * v * u * v = 1 := by simpa [sq, mul_assoc] using huv2
    calc v * u * v = u⁻¹ * (u * v * u * v) := by group
      _ = u⁻¹ := by rw [h1, mul_one]
  have huinv : u⁻¹ = u * u :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_succ, sq, mul_assoc] using hu3)
  have hvinv : v⁻¹ = v * v :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_succ, sq, mul_assoc] using hv3)
  let a₁ : Q := u * v; let a₂ : Q := v * u; let a₃ : Q := v⁻¹ * u * v⁻¹
  have ha₁_sq : a₁ * a₁ = 1 := by simpa [a₁, sq] using huv2
  have ha₂_eq : v * a₁ * v⁻¹ = a₂ := by simp [a₁, a₂, mul_assoc]
  have ha₃_eq : v * a₂ * v⁻¹ = a₃ := by
    change v * (v * u) * v⁻¹ = _; rw [← mul_assoc v v u, ← hvinv]
  have hva₃ : v * a₃ * v⁻¹ = a₁ := by
    calc v * (v⁻¹ * u * v⁻¹) * v⁻¹ = u * (v⁻¹ * v⁻¹ * v ^ 3) := by rw [hv3]; group
      _ = u * v := by group
  have ha₁a₂ : a₁ * a₂ = a₃ := by
    have h1 : v * (a₁ * a₂) * v = u := by
      calc v * (a₁ * a₂) * v = (v * u * v) * (v * u * v) := by simp [a₁, a₂, mul_assoc]
        _ = u⁻¹ * u⁻¹ * u ^ 3 := by rw [hvuv, hu3, mul_one]
        _ = u := by group
    rw [show a₁ * a₂ = v⁻¹ * (v * (a₁ * a₂) * v) * v⁻¹ by group, h1]
  have ha₁a₃ : a₁ * a₃ = a₂ := by rw [← ha₁a₂, ← mul_assoc, ha₁_sq, one_mul]
  let f : ({1, a₁, a₂, a₃} : Finset Q) × Fin 3 → Q := fun p ↦ p.1.1 * v ^ p.2.1
  let T : Set Q := Set.range f
  have hvT : ∀ t ∈ T, v * t ∈ T := by
    rintro _ ⟨⟨⟨k, hk⟩, i⟩, rfl⟩
    have hvk : v * k * v⁻¹ ∈ ({1, a₁, a₂, a₃} : Finset Q) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      rcases hk with rfl | rfl | rfl | rfl <;> simp [ha₂_eq, ha₃_eq, hva₃]
    refine ⟨(⟨v * k * v⁻¹, hvk⟩, ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩), ?_⟩
    have hvpow : v ^ ((i.1 + 1) % 3) = v ^ (i.1 + 1) := by fin_cases i <;> simp [hv3]
    simp only [f, hvpow, pow_succ']; group
  have ha₁T : ∀ t ∈ T, a₁ * t ∈ T := by
    rintro _ ⟨⟨⟨k, hk⟩, i⟩, rfl⟩
    have hka : a₁ * k ∈ ({1, a₁, a₂, a₃} : Finset Q) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      rcases hk with rfl | rfl | rfl | rfl <;> simp [ha₁_sq, ha₁a₂, ha₁a₃]
    exact ⟨(⟨a₁ * k, hka⟩, i), by simp [f, mul_assoc]⟩
  have huT : ∀ t ∈ T, u * t ∈ T := fun t ht ↦ by
    rw [show u * t = a₁ * (v * (v * t)) by rw [← mul_assoc v v t, ← hvinv]; simp [a₁, mul_assoc]]
    exact ha₁T _ (hvT _ (hvT _ ht))
  have hall : ∀ g ∈ Subgroup.closure ({u, v} : Set Q),
      (∀ t ∈ T, g * t ∈ T) ∧ (∀ t ∈ T, g⁻¹ * t ∈ T) := fun g hg ↦
    Subgroup.closure_induction (fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact ⟨huT, fun t h ↦ by rw [huinv, mul_assoc]; exact huT _ (huT _ h)⟩
      · exact ⟨hvT, fun t h ↦ by rw [hvinv, mul_assoc]; exact hvT _ (hvT _ h)⟩)
      ⟨fun _ h ↦ by simpa using h, fun _ h ↦ by simpa using h⟩
      (fun _ _ _ _ ha hb ↦ ⟨fun t h ↦ by rw [mul_assoc]; exact ha.1 _ (hb.1 _ h),
        fun t h ↦ by rw [mul_inv_rev, mul_assoc]; exact hb.2 _ (ha.2 _ h)⟩)
      (fun _ _ ha ↦ ⟨ha.2, by simpa using ha.1⟩) hg
  have hf_surj : Function.Surjective f := fun g ↦ by
    simpa [T, mul_one] using (hall g (hgen ▸ Subgroup.mem_top g)).1 1
      ⟨(⟨1, by simp⟩, ⟨0, by decide⟩), by simp [f]⟩
  have hcardK : ({1, a₁, a₂, a₃} : Finset Q).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right ((Finset.card_insert_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1) 1
  have hle := Nat.card_le_card_of_surjective f hf_surj
  rw [Nat.card_prod, Nat.card_fin] at hle
  have hcardS : Nat.card ↥({1, a₁, a₂, a₃} : Finset Q) = ({1, a₁, a₂, a₃} : Finset Q).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcardS] at hle
  exact ⟨Finite.of_surjective f hf_surj, hle.trans (by omega)⟩

private lemma affineU_mul_affineV_comm_gf4 (ω : (GaloisField 2 2)ˣ) :
    rcomm (affineU ω * affineV ω) (affineV ω * affineU ω) = 1 := by
  rw [rcomm_eq_one_iff_commute, Commute, SemiconjBy]
  have h1 : (affineU ω * affineV ω).right = 1 := by
    rw [affineU_mul_affineV]; exact Units.ext (CharTwo.neg_eq (1 : GaloisField 2 2))
  have h2 : (affineV ω * affineU ω).right = 1 := by
    rw [show affineV ω * affineU ω = affineV ω * (affineU ω * affineV ω) * (affineV ω)⁻¹ by group]
    simp [h1]
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by
    simp [SemidirectProduct.mul_left, h1, h2, add_comm])) (by simp [h1, h2])

/-- Canonical surjective homomorphism `PresentedGroup (orderFourRelators t a e) →* AGL(1, 4)`
sending `of 0 ↦ affineU ω` and `of 1 ↦ affineV ω`. -/
noncomputable def orderFourToAffineHom (t : ℕ) (a e : ℤ)
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    PresentedGroup (orderFourRelators t a e) →* TauCeti.AffineGroup (GaloisField 2 2) :=
  have hv3 : (affineV ω) ^ 3 = 1 := by
    simpa [orderOf_affineV (p := 2) (k := 2) hω] using pow_orderOf_eq_one (affineV ω)
  have hu3 : (affineU ω) ^ 3 = 1 := by
    have h := orderOf_affineU (p := 2) (k := 2) hω
    rw [show 2 ^ 2 = 4 by decide, expectedFaceLen_of_even (by decide) (by decide)] at h
    simpa [h] using pow_orderOf_eq_one (affineU ω)
  have hvz : ∀ m : ℤ, (affineV ω) ^ (3 * m) = 1 := fun m ↦ by
    rw [zpow_mul, show (affineV ω) ^ (3 : ℤ) = 1 from by exact_mod_cast hv3, one_zpow]
  orderFourLift (affineU ω) (affineV ω) (by rw [hu3, hvz]) (by rw [pow_mul, hv3, one_pow])
    (affineU_mul_affineV_sq ω) (by rw [hv3]; exact Commute.one_right _)
    (by rw [affineU_mul_affineV_comm_gf4, hvz])

@[simp] theorem orderFourToAffineHom_of_zero (t : ℕ) (a e : ℤ)
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    orderFourToAffineHom t a e ω hω (PresentedGroup.of 0) = affineU ω := by
  simp [orderFourToAffineHom]

@[simp] theorem orderFourToAffineHom_of_one (t : ℕ) (a e : ℤ)
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    orderFourToAffineHom t a e ω hω (PresentedGroup.of 1) = affineV ω := by
  simp [orderFourToAffineHom]

/-- `orderFourToAffineHom` is surjective onto `TauCeti.AffineGroup (GaloisField 2 2)`. -/
theorem orderFourToAffineHom_surjective (t : ℕ) (a e : ℤ)
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    Function.Surjective (orderFourToAffineHom t a e ω hω) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_affineU_affineV_eq_top (p := 2) (k := 2) hω,
    Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact ⟨PresentedGroup.of 0, orderFourToAffineHom_of_zero t a e ω hω⟩
  · exact ⟨PresentedGroup.of 1, orderFourToAffineHom_of_one t a e ω hω⟩

private lemma card_affineGroup_gf4 : Nat.card (TauCeti.AffineGroup (GaloisField 2 2)) = 12 := by
  rw [TauCeti.card_affineGroup, GaloisField.card 2 2 (by decide)]; norm_num

/-- The kernel of `orderFourToAffineHom` equals `N = ⟨y^3⟩`. -/
theorem ker_orderFourToAffineHom (t : ℕ) (a e : ℤ)
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    (orderFourToAffineHom t a e ω hω).ker =
      Subgroup.zpowers ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3) := by
  set G := PresentedGroup (orderFourRelators t a e)
  set N := Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ 3)
  have _ : N.Normal := orderFour_normal_zpowers_y_cube t a e
  have hN_le : N ≤ (orderFourToAffineHom t a e ω hω).ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, orderFourToAffineHom_of_one]
    simpa [orderOf_affineV (p := 2) (k := 2) hω] using pow_orderOf_eq_one (affineV ω)
  let φ := QuotientGroup.lift N (orderFourToAffineHom t a e ω hω) (fun _ hx ↦ hN_le hx)
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨g, rfl⟩ := orderFourToAffineHom_surjective t a e ω hω z; exact ⟨QuotientGroup.mk g, rfl⟩
  let u : G ⧸ N := QuotientGroup.mk (PresentedGroup.of 0)
  let v : G ⧸ N := QuotientGroup.mk (PresentedGroup.of 1)
  have hv3 : v ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact Subgroup.mem_zpowers _
  have hu3 : u ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow, orderFour_rel_cube, zpow_mul,
      show ((PresentedGroup.of 1 : G) ^ (3 : ℤ)) = PresentedGroup.of 1 ^ 3 from rfl,
      QuotientGroup.eq_one_iff]
    exact Subgroup.zpow_mem N (Subgroup.mem_zpowers _) a
  have huv2 : (u * v) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, orderFour_rel_xy_sq, QuotientGroup.mk_one]
  have hgenQ : Subgroup.closure ({u, v} : Set (G ⧸ N)) = ⊤ := by
    simpa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] using
      congrArg (Subgroup.map (QuotientGroup.mk' N)) (orderFour_closure_eq_top t a e)
  obtain ⟨_, hcardQ⟩ := card_le_twelve_of_two_three_three hu3 hv3 huv2 hgenQ
  have hφ_bij := hφ_surj.bijective_of_nat_card_le (hcardQ.trans card_affineGroup_gf4.ge)
  ext g; simp only [MonoidHom.mem_ker]; rw [← QuotientGroup.eq_one_iff]
  exact ⟨fun hg ↦ hφ_bij.1 (hg.trans (map_one φ).symm),
    fun hg ↦ by change φ (QuotientGroup.mk g) = 1; rw [hg, map_one]⟩

/-- Explicit isomorphism `(PresentedGroup (orderFourRelators t a e) ⧸ ⟨y^3⟩) ≃* AGL(1, 4)`. -/
noncomputable def orderFourQuotientMulEquiv (t : ℕ) (a e : ℤ)
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3)
    [(Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3)).Normal] :
    (PresentedGroup (orderFourRelators t a e) ⧸
      Subgroup.zpowers ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3)) ≃*
      TauCeti.AffineGroup (GaloisField 2 2) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_orderFourToAffineHom t a e ω hω).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (orderFourToAffineHom t a e ω hω)
      (orderFourToAffineHom_surjective t a e ω hω))

/-- For any `t ≥ 1` and `a, e : ℤ`, `PresentedGroup (orderFourRelators t a e)` is finite. -/
theorem orderFour_finite {t : ℕ} (ht : 1 ≤ t) (a e : ℤ) :
    Finite (PresentedGroup (orderFourRelators t a e)) := by
  obtain ⟨ω, hω⟩ := exists_primitive_gf4
  set N := Subgroup.zpowers ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3)
  have _ : N.Normal := orderFour_normal_zpowers_y_cube t a e
  have hpow : ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3) ^ t = 1 := by
    rw [← pow_mul]; exact orderFour_rel_y_pow t a e
  have _ : Finite N := (isOfFinOrder_iff_pow_eq_one.mpr ⟨t, by omega, hpow⟩).finite_zpowers
  have _ : Finite (PresentedGroup (orderFourRelators t a e) ⧸ N) :=
    Finite.of_equiv _ (orderFourQuotientMulEquiv t a e ω hω).symm.toEquiv
  exact Finite.of_equiv ((PresentedGroup (orderFourRelators t a e) ⧸ N) × N)
    (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm

/-- For any `t ≥ 1` and `a, e : ℤ`, `Nat.card (PresentedGroup (orderFourRelators t a e)) ≤ 12 * t`.
-/
theorem orderFour_card_le {t : ℕ} (ht : 1 ≤ t) (a e : ℤ) :
    Nat.card (PresentedGroup (orderFourRelators t a e)) ≤ 12 * t := by
  obtain ⟨ω, hω⟩ := exists_primitive_gf4
  set N := Subgroup.zpowers ((PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) ^ 3)
  have _ : N.Normal := orderFour_normal_zpowers_y_cube t a e
  have _ : Finite (PresentedGroup (orderFourRelators t a e)) := orderFour_finite ht a e
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N,
    Nat.card_congr (orderFourQuotientMulEquiv t a e ω hω).toEquiv, card_affineGroup_gf4]
  exact Nat.mul_le_mul_left 12 (Nat.le_of_dvd (by omega) (orderFour_card_zpowers_y_cube_dvd ht a e))

/-- In `PresentedGroup (orderFourRelators t a e)` (`t ≥ 1`), `|G| = 12 * t` iff `orderOf y = 3 * t`.
-/
theorem orderFour_card_eq_iff_orderOf_y {t : ℕ} (ht : 1 ≤ t) (a e : ℤ) :
    Nat.card (PresentedGroup (orderFourRelators t a e)) = 12 * t ↔
      orderOf (PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) = 3 * t := by
  obtain ⟨ω, hω⟩ := exists_primitive_gf4
  set G := PresentedGroup (orderFourRelators t a e); set y : G := PresentedGroup.of 1
  set N := Subgroup.zpowers (y ^ 3)
  have _ : N.Normal := orderFour_normal_zpowers_y_cube t a e
  have _ : Finite G := orderFour_finite ht a e
  have h3_dvd : 3 ∣ orderOf y := by
    have h1 : (affineV ω) ^ orderOf y = 1 := by
      rw [← orderFourToAffineHom_of_one t a e ω hω, ← map_pow, pow_orderOf_eq_one, map_one]
    simpa [orderOf_affineV (p := 2) (k := 2) hω] using orderOf_dvd_of_pow_eq_one h1
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N,
    Nat.card_congr (orderFourQuotientMulEquiv t a e ω hω).toEquiv, card_affineGroup_gf4,
    Nat.card_zpowers, orderOf_pow' y (by decide : 3 ≠ 0), Nat.gcd_eq_right h3_dvd]
  have := Nat.mul_div_cancel' h3_dvd; omega

private def orderFourModHom {t : ℕ} {a₁ a₂ e₁ e₂ : ℤ}
    (ha : (a₁ : ZMod t) = a₂) (he : (e₁ : ZMod t) = e₂) :
    PresentedGroup (orderFourRelators t a₁ e₁) →* PresentedGroup (orderFourRelators t a₂ e₂) :=
  have hz : ∀ {u v : ℤ}, (u : ZMod t) = v →
      (PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a₂ e₂)) ^ (3 * u) =
        (PresentedGroup.of 1) ^ (3 * v) := fun {u v} huv ↦ by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v u t).mp huv.symm
    have hpow : (PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a₂ e₂)) ^
        ((3 * t : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact orderFour_rel_y_pow t a₂ e₂
    rw [show 3 * u = 3 * v + ((3 * t : ℕ) : ℤ) * k by push_cast; linarith, zpow_add,
      zpow_mul _ ((3 * t : ℕ) : ℤ) k, hpow, one_zpow, mul_one]
  orderFourLift (PresentedGroup.of 0) (PresentedGroup.of 1)
    ((orderFour_rel_cube t a₂ e₂).trans (hz ha).symm) (orderFour_rel_y_pow t a₂ e₂)
    (orderFour_rel_xy_sq t a₂ e₂) (orderFour_rel_comm_y3 t a₂ e₂)
    ((orderFour_rel_comm_xy_yx t a₂ e₂).trans (hz he).symm)

/-- Congruence invariance: if `a₁ ≡ a₂ (mod t)` and `e₁ ≡ e₂ (mod t)`, then the presentations
`orderFourRelators t a₁ e₁` and `orderFourRelators t a₂ e₂` are canonically isomorphic, preserving
`of 0` and `of 1`. -/
def orderFourRelators_mulEquiv_of_modEq {t : ℕ} {a₁ a₂ e₁ e₂ : ℤ}
    (ha : (a₁ : ZMod t) = a₂) (he : (e₁ : ZMod t) = e₂) :
    PresentedGroup (orderFourRelators t a₁ e₁) ≃* PresentedGroup (orderFourRelators t a₂ e₂) where
  toFun := orderFourModHom ha he; invFun := orderFourModHom ha.symm he.symm
  left_inv g := DFunLike.congr_fun
    (PresentedGroup.ext (φ := (orderFourModHom ha.symm he.symm).comp (orderFourModHom ha he))
      (ψ := MonoidHom.id _) fun i ↦ by fin_cases i <;> simp [orderFourModHom]) g
  right_inv g := DFunLike.congr_fun
    (PresentedGroup.ext (φ := (orderFourModHom ha he).comp (orderFourModHom ha.symm he.symm))
      (ψ := MonoidHom.id _) fun i ↦ by fin_cases i <;> simp [orderFourModHom]) g
  map_mul' := map_mul (orderFourModHom ha he)

@[simp] theorem orderFourRelators_mulEquiv_of_modEq_of {t : ℕ} {a₁ a₂ e₁ e₂ : ℤ}
    (ha : (a₁ : ZMod t) = a₂) (he : (e₁ : ZMod t) = e₂) (i : Fin 2) :
    orderFourRelators_mulEquiv_of_modEq ha he (PresentedGroup.of i) = PresentedGroup.of i := by
  fin_cases i <;> simp [orderFourRelators_mulEquiv_of_modEq, orderFourModHom]

end Presentation

/-! ### 2. Explicit Group Models for Cases (A) and (B) -/

section ExplicitModels

private lemma zpow_three_mul_sub_one_eq {G : Type*} [Group G] {g : G} (hg3 : g ^ (3 : ℤ) = 1)
    (m : ℤ) : g ^ (3 * m - 1) = g⁻¹ ∧ g ^ (3 * m - 1 + (3 * m - 1)) = g := by
  have h1 : g ^ (3 * m - 1) = g⁻¹ := by rw [zpow_sub, zpow_mul, hg3, one_zpow, zpow_one, one_mul]
  refine ⟨h1, ?_⟩
  rw [zpow_add, h1, ← zpow_neg_one, ← zpow_add]
  calc g ^ (-1 + -1 : ℤ) = g ^ (3 : ℤ) * g ^ (-1 + -1 : ℤ) := by rw [hg3, one_mul]
    _ = g := by rw [← zpow_add]; norm_num

private lemma inr_ofAdd_one_zpow {N : Type*} [Group N] {n : ℕ}
    {φ : Multiplicative (ZMod n) →* MulAut N} (k : ℤ) :
    (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ZMod n))) ^ k =
      ⟨1, Multiplicative.ofAdd (k : ZMod n)⟩ := by
  rw [← map_zpow SemidirectProduct.inr]
  refine SemidirectProduct.ext rfl (Multiplicative.toAdd.injective ?_)
  rw [SemidirectProduct.right_inr, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]; rfl

/-- Action of `Multiplicative (ZMod (3 * t))` on `Multiplicative (GaloisField 2 2)` sending
`ofAdd 1` to multiplication by `ω` (of order `3`). -/
noncomputable def v4Act (t : ℕ) (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    Multiplicative (ZMod (3 * t)) →* MulAut (Multiplicative (GaloisField 2 2)) :=
  (TauCeti.affineAction (GaloisField 2 2)).comp <|
    (ZMod.lift (3 * t) ⟨zmultiplesHom (Additive (GaloisField 2 2)ˣ) (Additive.ofMul ω), by
      change Additive.ofMul (ω ^ ((3 * t : ℕ) : ℤ)) = 0
      rw [zpow_natCast, pow_mul, ← hω, pow_orderOf_eq_one, one_pow]; rfl⟩).toMultiplicativeLeft

private lemma v4Act_intCast_toAdd (t : ℕ) (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3)
    (j : ℤ) (v : Multiplicative (GaloisField 2 2)) :
    (v4Act t ω hω (Multiplicative.ofAdd (j : ZMod (3 * t))) v).toAdd =
      ((ω ^ j : (GaloisField 2 2)ˣ) : GaloisField 2 2) * v.toAdd := by
  have h := ZMod.lift_coe (3 * t)
    ⟨zmultiplesHom (Additive (GaloisField 2 2)ˣ) (Additive.ofMul ω), by
      change Additive.ofMul (ω ^ ((3 * t : ℕ) : ℤ)) = 0
      rw [zpow_natCast, pow_mul, ← hω, pow_orderOf_eq_one, one_pow]; rfl⟩ j
  change (TauCeti.affineAction (GaloisField 2 2)
    (Additive.toMul (ZMod.lift (3 * t) _ (j : ZMod (3 * t)))) v).toAdd = _
  rw [TauCeti.affineAction_apply_toAdd, h]; rfl

/-- Case (A) model group `V_4 ⋊ C_{3t}` of order `12 * t`. -/
abbrev OrderFourGroupA (t : ℕ) (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :=
  Multiplicative (GaloisField 2 2) ⋊[v4Act t ω hω] Multiplicative (ZMod (3 * t))

/-- Cardinality of `OrderFourGroupA t ω hω` equals `12 * t` for `t ≥ 1`. -/
theorem card_orderFourGroupA {t : ℕ} (ht : 1 ≤ t)
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    Nat.card (OrderFourGroupA t ω hω) = 12 * t := by
  have _ : NeZero (3 * t) := ⟨by omega⟩
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    GaloisField.card 2 2 (by decide), Nat.card_zmod]; ring

/-- Explicit isomorphism from `PresentedGroup (orderFourRelators t a 0)` to `OrderFourGroupA`
in Case (A). -/
noncomputable def orderFourPresentedMulEquivA {t : ℕ} (ht : 1 ≤ t) {a : ℤ}
    (ha : (a : ZMod t) = -1 ∨ (Even t ∧ (a : ZMod t) = -1 + ((t / 2 : ℕ) : ZMod t)))
    (ω : (GaloisField 2 2)ˣ) (hω : orderOf ω = 3) :
    PresentedGroup (orderFourRelators t a 0) ≃* OrderFourGroupA t ω hω := by
  let m : ℤ := a + 1
  have h6m : ((6 * m : ℤ) : ZMod (3 * t)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases ha with h1 | ⟨⟨k, rfl⟩, h2⟩
    · obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) a t).mp
        (by push_cast; exact h1.symm)
      exact ⟨2 * q, by simp only [m]; push_cast; linarith⟩
    · rw [show (k + k) / 2 = k by omega] at h2
      obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1 + (k : ℤ)) a (k + k)).mp
        (by push_cast; exact h2.symm)
      exact ⟨2 * r + 1, by simp only [m]; push_cast at hr ⊢; linarith⟩
  have hω3 : ω ^ (3 : ℤ) = 1 := by exact_mod_cast (hω ▸ pow_orderOf_eq_one ω)
  let mkA (u : GaloisField 2 2) (r : ℤ) : OrderFourGroupA t ω hω :=
    ⟨Multiplicative.ofAdd u, Multiplicative.ofAdd (r : ZMod (3 * t))⟩
  have hmulA : ∀ u v r s, mkA u r * mkA v s =
      mkA (u + ((ω ^ r : (GaloisField 2 2)ˣ) : GaloisField 2 2) * v) (r + s) := fun u v r s ↦
    SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [mkA, v4Act_intCast_toAdd]))
      (Multiplicative.toAdd.injective (by simp [mkA]))
  let xA := mkA 1 (3 * m - 1); let yA := mkA 0 1
  have hyA_zpow : ∀ n : ℤ, yA ^ n = mkA 0 n := fun n ↦ by
    have hy1 : yA = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (3 * t))) :=
      SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (by simp [yA, mkA]))
    rw [hy1, inr_ofAdd_one_zpow]; rfl
  have hxyA : xA * yA = mkA 1 (3 * m) := by simp [xA, yA, hmulA]
  have hyxA : yA * xA = mkA (ω : GaloisField 2 2) (3 * m) := by simp [xA, yA, hmulA]
  have hxA3 : xA ^ 3 = yA ^ (3 * a) := by
    obtain ⟨hωm, hω2m⟩ := zpow_three_mul_sub_one_eq hω3 m
    have hωinv : ((ω⁻¹ : (GaloisField 2 2)ˣ) : GaloisField 2 2) =
        ((ω : (GaloisField 2 2)ˣ) : GaloisField 2 2) ^ 2 := by
      rw [show ω⁻¹ = ω ^ 2 from inv_eq_of_mul_eq_one_right (by
        rw [show ω * ω ^ 2 = ω ^ 3 by group, ← hω, pow_orderOf_eq_one]), Units.val_pow_eq_pow_val]
    rw [pow_succ, sq, hmulA, hmulA, hyA_zpow]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · simp only [mkA, toAdd_ofAdd, mul_one, hωm, hω2m, hωinv]
      linear_combination gf4_one_add_add_sq hω
    · simp only [mkA, toAdd_ofAdd]; rw [← sub_eq_zero,
        show (((3 * m - 1 + (3 * m - 1) + (3 * m - 1) : ℤ) : ZMod (3 * t)) -
          ((3 * a : ℤ) : ZMod (3 * t))) = ((6 * m : ℤ) : ZMod (3 * t)) by
          simp only [m]; push_cast; ring, h6m]
  have hyA3t : yA ^ (3 * t) = 1 := by
    rw [← zpow_natCast, hyA_zpow]
    exact SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (by
      simp only [mkA, SemidirectProduct.one_right, toAdd_ofAdd, toAdd_one, Int.cast_natCast,
        ZMod.natCast_self]))
  have hxyA2 : (xA * yA) ^ 2 = 1 := by
    rw [hxyA, sq, hmulA, zpow_mul, hω3, one_zpow, Units.val_one, one_mul, CharTwo.add_self_eq_zero]
    exact SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (by
      simp only [mkA, SemidirectProduct.one_right, toAdd_ofAdd, toAdd_one]
      rw [show ((3 * m + 3 * m : ℤ) : ZMod (3 * t)) = ((6 * m : ℤ) : ZMod (3 * t)) by
        push_cast; ring, h6m]))
  have hcommA : Commute xA (yA ^ 3) := by
    rw [Commute, SemiconjBy, ← zpow_natCast, hyA_zpow]
    change mkA 1 (3 * m - 1) * mkA 0 (3 : ℤ) = mkA 0 (3 : ℤ) * mkA 1 (3 * m - 1)
    rw [hmulA, hmulA, hω3]; simp [add_comm]
  have hrcA : rcomm (xA * yA) (yA * xA) = yA ^ (3 * (0 : ℤ)) := by
    rw [mul_zero, zpow_zero, rcomm_eq_one_iff_commute, Commute, SemiconjBy, hxyA, hyxA, hmulA,
      hmulA, zpow_mul, hω3, one_zpow, Units.val_one, one_mul, one_mul,
      add_comm (1 : GaloisField 2 2)]
  let φ := orderFourLift (t := t) (a := a) (e := 0) xA yA hxA3 hyA3t hxyA2 hcommA hrcA
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]; intro g _
    have hxM : xA ∈ φ.range := ⟨PresentedGroup.of 0, orderFourLift_of_zero ..⟩
    have hyM : yA ∈ φ.range := ⟨PresentedGroup.of 1, orderFourLift_of_one ..⟩
    have hR : (SemidirectProduct.inr g.right : OrderFourGroupA t ω hω) ∈ φ.range := by
      have heq : (SemidirectProduct.inr g.right : OrderFourGroupA t ω hω) =
          yA ^ (ZMod.cast g.right.toAdd : ℤ) := by
        rw [hyA_zpow]
        exact SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (by simp [mkA]))
      rw [heq]; exact zpow_mem hyM _
    have h1M : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField 2 2)) :
        OrderFourGroupA t ω hω) ∈ φ.range := by
      have heq : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField 2 2)) :
          OrderFourGroupA t ω hω) = xA * yA * yA ^ (-3 * m) := by
        rw [hxyA, hyA_zpow, hmulA]
        exact SemidirectProduct.ext (by simp [mkA])
          (Multiplicative.toAdd.injective (by simp [mkA]))
      rw [heq]
      exact mul_mem (mul_mem hxM hyM) (zpow_mem hyM _)
    have hωM : (SemidirectProduct.inl (Multiplicative.ofAdd (ω : GaloisField 2 2)) :
        OrderFourGroupA t ω hω) ∈ φ.range := by
      have heq : (SemidirectProduct.inl (Multiplicative.ofAdd (ω : GaloisField 2 2)) :
          OrderFourGroupA t ω hω) = yA * xA * yA ^ (-3 * m) := by
        rw [hyxA, hyA_zpow, hmulA]
        exact SemidirectProduct.ext (by simp [mkA]) (Multiplicative.toAdd.injective (by simp [mkA]))
      rw [heq]
      exact mul_mem (mul_mem hyM hxM) (zpow_mem hyM _)
    have hL : (SemidirectProduct.inl g.left : OrderFourGroupA t ω hω) ∈ φ.range := by
      rcases gf4_cases hω g.left.toAdd with h0 | h1 | h2 | h3
      · rw [show g.left = 1 from Multiplicative.toAdd.injective h0, map_one]; exact one_mem _
      · exact (Multiplicative.toAdd.injective h1 : g.left = Multiplicative.ofAdd 1) ▸ h1M
      · exact (Multiplicative.toAdd.injective h2 :
          g.left = Multiplicative.ofAdd (ω : GaloisField 2 2)) ▸ hωM
      · rw [show g.left = Multiplicative.ofAdd 1 * Multiplicative.ofAdd (ω : GaloisField 2 2) from
          Multiplicative.toAdd.injective (by simpa using h3), map_mul]; exact mul_mem h1M hωM
    rw [← SemidirectProduct.inl_left_mul_inr_right g]; exact mul_mem hL hR
  have _ : Finite (PresentedGroup (orderFourRelators t a 0)) := orderFour_finite ht a 0
  exact MulEquiv.ofBijective φ (hφ_surj.bijective_of_nat_card_le
    ((orderFour_card_le ht a 0).trans (card_orderFourGroupA ht ω hω).ge))

private def q8CycleFun : QuaternionGroup 2 → QuaternionGroup 2
  | .a 0 => .a 0   | .a 1 => .xa 0 | .a 2 => .a 2  | .a 3 => .xa 2
  | .xa 0 => .xa 3 | .xa 1 => .a 3 | .xa 2 => .xa 1 | .xa 3 => .a 1

private def q8CycleInvFun : QuaternionGroup 2 → QuaternionGroup 2
  | .a 0 => .a 0  | .a 1 => .xa 3 | .a 2 => .a 2  | .a 3 => .xa 1
  | .xa 0 => .a 1 | .xa 1 => .xa 2 | .xa 2 => .a 3 | .xa 3 => .xa 0

/-- Order-3 automorphism of `QuaternionGroup 2` cycling `I = a 1 ↦ J = xa 0 ↦ K = xa 3 ↦ I`. -/
def q8CycleAut : MulAut (QuaternionGroup 2) where
  toFun := q8CycleFun; invFun := q8CycleInvFun
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- `q8CycleAut` has cube equal to `1`. -/
theorem q8CycleAut_pow_three : q8CycleAut ^ 3 = 1 := by ext x; revert x; decide

/-- Action of `Multiplicative (ZMod (3 * t))` on `QuaternionGroup 2` via `q8CycleAut`. -/
def q8Act (t : ℕ) : Multiplicative (ZMod (3 * t)) →* MulAut (QuaternionGroup 2) :=
  (ZMod.lift (3 * t) ⟨zmultiplesHom (Additive (MulAut (QuaternionGroup 2)))
    (Additive.ofMul q8CycleAut), by
      change Additive.ofMul (q8CycleAut ^ ((3 * t : ℕ) : ℤ)) = 0
      rw [zpow_natCast, pow_mul, q8CycleAut_pow_three, one_pow]; rfl⟩).toMultiplicativeLeft

private lemma q8Act_intCast (t : ℕ) (j : ℤ) :
    q8Act t (Multiplicative.ofAdd (j : ZMod (3 * t))) = q8CycleAut ^ j := by
  have h := ZMod.lift_coe (3 * t) ⟨zmultiplesHom (Additive (MulAut (QuaternionGroup 2)))
    (Additive.ofMul q8CycleAut), by
      change Additive.ofMul (q8CycleAut ^ ((3 * t : ℕ) : ℤ)) = 0
      rw [zpow_natCast, pow_mul, q8CycleAut_pow_three, one_pow]; rfl⟩ j
  change Additive.toMul (ZMod.lift (3 * t) _ (j : ZMod (3 * t))) = q8CycleAut ^ j; rw [h]; rfl

private lemma q8Act_three_mul (t : ℕ) (m : ℤ) :
    q8Act t (Multiplicative.ofAdd ((3 * m : ℤ) : ZMod (3 * t))) = 1 := by
  rw [q8Act_intCast, zpow_mul,
    show (q8CycleAut : MulAut (QuaternionGroup 2)) ^ (3 : ℤ) = 1 from by
      exact_mod_cast q8CycleAut_pow_three, one_zpow]

private lemma q8Act_fix_a2 (t : ℕ) (r : Multiplicative (ZMod (3 * t))) :
    q8Act t r (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by
  rw [show r = Multiplicative.ofAdd ((ZMod.cast r.toAdd : ℤ) : ZMod (3 * t)) by
    rw [ZMod.intCast_zmod_cast]; rfl, q8Act_intCast]
  induction (ZMod.cast r.toAdd : ℤ) using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply, ih]; rfl
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, MulAut.mul_apply, ih]; rfl

/-- Ambient semidirect product `Q_8 ⋊ C_{3t}` of order `24 * t` used in Case (B). -/
abbrev OrderFourSemiB (t : ℕ) := QuaternionGroup 2 ⋊[q8Act t] Multiplicative (ZMod (3 * t))

/-- Central subgroup `Z₀ = ⟨(a 2, 3 * (t / 2))⟩` of `OrderFourSemiB t`. -/
@[expose] def orderFourCenterB (t : ℕ) : Subgroup (OrderFourSemiB t) :=
  Subgroup.zpowers (⟨QuaternionGroup.a 2,
    Multiplicative.ofAdd ((3 * (t / 2) : ℕ) : ZMod (3 * t))⟩ : OrderFourSemiB t)

/-- `orderFourCenterB t` lies in the center of `OrderFourSemiB t`. -/
theorem orderFourCenterB_le_center (t : ℕ) :
    orderFourCenterB t ≤ Subgroup.center (OrderFourSemiB t) := by
  rw [orderFourCenterB, Subgroup.zpowers_le, Subgroup.mem_center_iff]; intro g
  have h3 : ((3 * (t / 2) : ℕ) : ZMod (3 * t)) = ((3 * (↑(t / 2) : ℤ) : ℤ) : ZMod (3 * t)) := by
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]; norm_num
  have ha2 : ∀ q : QuaternionGroup 2, q * QuaternionGroup.a 2 = QuaternionGroup.a 2 * q := by decide
  refine SemidirectProduct.ext ?_ (Multiplicative.toAdd.injective (by simp [add_comm]))
  simp only [SemidirectProduct.mul_left, h3, q8Act_three_mul, MulAut.one_apply, q8Act_fix_a2]
  exact ha2 g.left

/-- Local normality instance for `orderFourCenterB t` in `OrderFourSemiB t`. -/
local instance instNormalOrderFourCenterB (t : ℕ) : (orderFourCenterB t).Normal :=
  Subgroup.normal_of_le_center (orderFourCenterB_le_center t)

/-- For `t ≥ 1` with `Even t`, `orderFourCenterB t` has cardinality `2`. -/
theorem card_orderFourCenterB {t : ℕ} (ht1 : 1 ≤ t) (ht : Even t) :
    Nat.card (orderFourCenterB t) = 2 := by
  set z0 : OrderFourSemiB t :=
    ⟨QuaternionGroup.a 2, Multiplicative.ofAdd ((3 * (t / 2) : ℕ) : ZMod (3 * t))⟩
  have h3 : ((3 * (t / 2) : ℕ) : ZMod (3 * t)) = ((3 * (↑(t / 2) : ℤ) : ℤ) : ZMod (3 * t)) := by
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]; norm_num
  have hsq : z0 ^ 2 = 1 := by
    rw [sq]; refine SemidirectProduct.ext ?_ (Multiplicative.toAdd.injective ?_)
    · simp only [z0, SemidirectProduct.mul_left, SemidirectProduct.one_left, h3, q8Act_three_mul,
        MulAut.one_apply]; decide
    · simp only [z0, SemidirectProduct.mul_right, SemidirectProduct.one_right, toAdd_mul,
        toAdd_ofAdd, toAdd_one]
      rw [← Nat.cast_add, show 3 * (t / 2) + 3 * (t / 2) = 3 * t by obtain ⟨k, rfl⟩ := ht; omega,
        ZMod.natCast_self]
  have hne : z0 ≠ 1 := fun h ↦
    (by decide : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1) (congrArg SemidirectProduct.left h)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderFourCenterB, Nat.card_zpowers]; exact orderOf_eq_prime hsq hne

/-- Case (B) central-product model group `(Q_8 ⋊ C_{3t}) ⧸ Z₀` of order `12 * t`. -/
abbrev OrderFourGroupB (t : ℕ) := OrderFourSemiB t ⧸ orderFourCenterB t

/-- For `t ≥ 1` with `Even t`, `OrderFourGroupB t` has cardinality `12 * t`. -/
theorem card_orderFourGroupB {t : ℕ} (ht1 : 1 ≤ t) (ht : Even t) :
    Nat.card (OrderFourGroupB t) = 12 * t := by
  have _ : NeZero (3 * t) := ⟨by omega⟩
  have hS : Nat.card (OrderFourSemiB t) = 24 * t := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_eq_fintype_card,
      QuaternionGroup.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; ring
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (orderFourCenterB t)
  change Nat.card (OrderFourSemiB t) =
    Nat.card (OrderFourGroupB t) * Nat.card (orderFourCenterB t) at hmul
  rw [hS, card_orderFourCenterB ht1 ht] at hmul; omega

/-- Explicit isomorphism from `PresentedGroup (orderFourRelators t a (t / 2))` to
`OrderFourGroupB t` in Case (B). -/
noncomputable def orderFourPresentedMulEquivB {t : ℕ} (ht : 1 ≤ t) (h4 : 4 ∣ t) {a : ℤ}
    (ha : (a : ZMod t) = -1 + ((t / 4 : ℕ) : ZMod t) ∨
      (a : ZMod t) = -1 - ((t / 4 : ℕ) : ZMod t)) :
    PresentedGroup (orderFourRelators t a ((t / 2 : ℕ) : ℤ)) ≃* OrderFourGroupB t := by
  have ht_ev : Even t := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  let m : ℕ := t / 4
  have htm : t = 4 * m := by obtain ⟨k, rfl⟩ := h4; omega
  have ht_div2 : t / 2 = 2 * m := by omega
  have hq_ex : ∃ q : ℤ, a + 1 = (m : ℤ) * (4 * q + 1) ∨ a + 1 = (m : ℤ) * (4 * q - 1) := by
    rcases ha with h | h
    · obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1 + (m : ℤ)) a t).mp
        (by push_cast; exact h.symm)
      exact ⟨q, Or.inl (by rw [htm] at hq; push_cast at hq; linarith)⟩
    · obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1 - (m : ℤ)) a t).mp
        (by push_cast; exact h.symm)
      exact ⟨q, Or.inr (by rw [htm] at hq; push_cast at hq; linarith)⟩
  let k : ℤ := -(a + 1)
  have h6k : ((6 * k : ℤ) : ZMod (3 * t)) = ((3 * (t / 2) : ℕ) : ZMod (3 * t)) := by
    rw [← sub_eq_zero]
    have hd : ((3 * t : ℕ) : ℤ) ∣ 6 * k - ((3 * (t / 2) : ℕ) : ℤ) := by
      obtain ⟨q, hq | hq⟩ := hq_ex
      · exact ⟨-2 * q - 1, by rw [ht_div2, htm]; simp only [k]; push_cast; linarith⟩
      · exact ⟨-2 * q, by rw [ht_div2, htm]; simp only [k]; push_cast; linarith⟩
    simpa only [Int.cast_sub, Int.cast_natCast] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have h9k : ((3 * (3 * k - 1) : ℤ) : ZMod (3 * t)) = ((3 * a : ℤ) : ZMod (3 * t)) := by
    rw [← sub_eq_zero]
    have hd : ((3 * t : ℕ) : ℤ) ∣ 3 * (3 * k - 1) - 3 * a := by
      obtain ⟨q, hq | hq⟩ := hq_ex
      · exact ⟨-4 * q - 1, by simp only [k, htm]; push_cast; linarith⟩
      · exact ⟨-4 * q + 1, by simp only [k, htm]; push_cast; linarith⟩
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  let mkB (q : QuaternionGroup 2) (r : ℤ) : OrderFourSemiB t :=
    ⟨q, Multiplicative.ofAdd (r : ZMod (3 * t))⟩
  have hmulB : ∀ q₁ q₂ r₁ r₂, mkB q₁ r₁ * mkB q₂ r₂ = mkB (q₁ * (q8CycleAut ^ r₁) q₂) (r₁ + r₂) :=
    fun q₁ q₂ r₁ r₂ ↦ SemidirectProduct.ext (by simp [mkB, q8Act_intCast])
      (Multiplicative.toAdd.injective (by simp [mkB]))
  let xS := mkB (QuaternionGroup.a 1) (3 * k - 1); let yS := mkB 1 1
  have hyS_zpow : ∀ n : ℤ, yS ^ n = mkB 1 n := fun n ↦ by
    have hy1 : yS = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (3 * t))) :=
      SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (by simp [yS, mkB]))
    rw [hy1, inr_ofAdd_one_zpow]
  have hxyS : xS * yS = mkB (QuaternionGroup.a 1) (3 * k) := by simp [xS, yS, hmulB]
  have hyxS : yS * xS = mkB (QuaternionGroup.xa 0) (3 * k) := by
    rw [hmulB]; exact SemidirectProduct.ext (by rw [one_mul, zpow_one]; rfl)
      (Multiplicative.toAdd.injective (by simp [mkB]))
  let qB : OrderFourSemiB t →* OrderFourGroupB t := QuotientGroup.mk' (orderFourCenterB t)
  let xB := qB xS; let yB := qB yS
  have hz0_one : qB ⟨QuaternionGroup.a 2,
      Multiplicative.ofAdd ((3 * (t / 2) : ℕ) : ZMod (3 * t))⟩ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have hq8_3 : (q8CycleAut : MulAut (QuaternionGroup 2)) ^ (3 : ℤ) = 1 := by
    exact_mod_cast q8CycleAut_pow_three
  have hxB3 : xB ^ 3 = yB ^ (3 * a) := by
    obtain ⟨hq8_m1, hq8_m2⟩ := zpow_three_mul_sub_one_eq hq8_3 k
    have hq8_cube : QuaternionGroup.a 1 * q8CycleAut⁻¹ (QuaternionGroup.a 1) *
        q8CycleAut (QuaternionGroup.a 1) = 1 := by decide
    rw [← map_pow, ← map_zpow]; apply congrArg qB
    rw [pow_succ, sq, hmulB, hmulB, hyS_zpow, hq8_m1, hq8_m2]
    exact SemidirectProduct.ext hq8_cube (Multiplicative.toAdd.injective (by
      simp only [mkB, toAdd_ofAdd]
      rw [show ((3 * k - 1 + (3 * k - 1) + (3 * k - 1) : ℤ) : ZMod (3 * t)) =
        ((3 * (3 * k - 1) : ℤ) : ZMod (3 * t)) by push_cast; ring, h9k]))
  have hyB3t : yB ^ (3 * t) = 1 := by
    rw [← map_pow, ← zpow_natCast, hyS_zpow]
    have h1 : mkB 1 ((3 * t : ℕ) : ℤ) = 1 := SemidirectProduct.ext rfl
      (Multiplicative.toAdd.injective (by
        simp only [mkB, SemidirectProduct.one_right, toAdd_ofAdd, toAdd_one, Int.cast_natCast,
          ZMod.natCast_self]))
    rw [h1, map_one]
  have hxyB2 : (xB * yB) ^ 2 = 1 := by
    rw [← map_mul, ← map_pow, hxyS, sq, hmulB, zpow_mul, hq8_3, one_zpow, MulAut.one_apply]
    have ha1_sq : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.a 1 =
        QuaternionGroup.a 2 := by decide
    have h1 : mkB (QuaternionGroup.a 1 * QuaternionGroup.a 1) (3 * k + 3 * k) =
        ⟨QuaternionGroup.a 2, Multiplicative.ofAdd ((3 * (t / 2) : ℕ) : ZMod (3 * t))⟩ :=
      SemidirectProduct.ext ha1_sq (Multiplicative.toAdd.injective (by
        simp only [mkB, toAdd_ofAdd]; rw [← h6k]; push_cast; ring))
    rw [h1]; exact hz0_one
  have hcommB : Commute xB (yB ^ 3) := by
    rw [Commute, SemiconjBy, ← map_pow, ← map_mul, ← map_mul]; apply congrArg qB
    rw [← zpow_natCast, hyS_zpow]
    change mkB (QuaternionGroup.a 1) (3 * k - 1) * mkB 1 (3 : ℤ) =
      mkB 1 (3 : ℤ) * mkB (QuaternionGroup.a 1) (3 * k - 1)
    rw [hmulB, hmulB, hq8_3]; simp [add_comm]
  have hrcB : rcomm (xB * yB) (yB * xB) = yB ^ (3 * ((t / 2 : ℕ) : ℤ)) := by
    have hm3 : ∀ q₁ q₂ r₁ r₂, mkB q₁ (3 * r₁) * mkB q₂ (3 * r₂) = mkB (q₁ * q₂) (3 * (r₁ + r₂)) :=
      fun _ _ _ _ ↦ by rw [hmulB, zpow_mul, hq8_3, one_zpow]; simp [mul_add]
    have hinv : ∀ q, (mkB q (3 * k))⁻¹ = mkB q⁻¹ (3 * (-k)) := fun _ ↦
      inv_eq_of_mul_eq_one_right (by rw [hm3]; simp [mkB])
    have hrc_q8 : (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ * (QuaternionGroup.xa 0)⁻¹ *
        QuaternionGroup.a 1 * QuaternionGroup.xa 0 = QuaternionGroup.a 2 := by decide
    have hrcS : rcomm (xS * yS) (yS * xS) = mkB (QuaternionGroup.a 2) 0 := by
      rw [hxyS, hyxS, rcomm_def, hinv, hinv, hm3, hm3, hm3]
      exact SemidirectProduct.ext hrc_q8 (Multiplicative.toAdd.injective (by simp [mkB]))
    apply eq_of_mul_inv_eq_one
    rw [← zpow_neg, ← map_mul, ← map_mul, ← map_rcomm, ← map_zpow, ← map_mul, hrcS, hyS_zpow, hmulB]
    have h1 : mkB (QuaternionGroup.a 2 * (q8CycleAut ^ (0 : ℤ)) 1) (0 + -(3 * ((t / 2 : ℕ) : ℤ))) =
        ⟨QuaternionGroup.a 2, Multiplicative.ofAdd ((3 * (t / 2) : ℕ) : ZMod (3 * t))⟩ :=
      SemidirectProduct.ext (by simp [mkB]) (Multiplicative.toAdd.injective (by
        simp only [mkB, toAdd_ofAdd, zero_add]; rw [← sub_eq_zero,
          show ((-(3 * ((t / 2 : ℕ) : ℤ)) : ℤ) : ZMod (3 * t)) -
            ((3 * (t / 2) : ℕ) : ZMod (3 * t)) = -(((3 * t : ℕ) : ZMod (3 * t))) by
            rw [ht_div2, htm]; push_cast; ring, ZMod.natCast_self, neg_zero]))
    rw [h1]; exact hz0_one
  let φ : PresentedGroup (orderFourRelators t a ((t / 2 : ℕ) : ℤ)) →* OrderFourGroupB t :=
    orderFourLift xB yB hxB3 hyB3t hxyB2 hcommB hrcB
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]; intro g _
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (orderFourCenterB t) g
    have hxM : xB ∈ φ.range := ⟨PresentedGroup.of 0, orderFourLift_of_zero ..⟩
    have hyM : yB ∈ φ.range := ⟨PresentedGroup.of 1, orderFourLift_of_one ..⟩
    have hR : qB (SemidirectProduct.inr s.right) ∈ φ.range := by
      rw [show qB (SemidirectProduct.inr s.right) = yB ^ (ZMod.cast s.right.toAdd : ℤ) by
        rw [← map_zpow, hyS_zpow]; congr 1
        exact SemidirectProduct.ext rfl (Multiplicative.toAdd.injective (by simp [mkB]))]
      exact zpow_mem hyM _
    have hI : qB (SemidirectProduct.inl (QuaternionGroup.a 1)) ∈ φ.range := by
      have heq : qB (SemidirectProduct.inl (QuaternionGroup.a 1)) = xB * yB * yB ^ (-3 * k) := by
        simp only [xB, yB, ← map_zpow, ← map_mul, hxyS, hyS_zpow, hmulB]; congr 1
        exact SemidirectProduct.ext (by simp [mkB])
          (Multiplicative.toAdd.injective (by simp [mkB]))
      rw [heq]; exact mul_mem (mul_mem hxM hyM) (zpow_mem hyM _)
    have hJ : qB (SemidirectProduct.inl (QuaternionGroup.xa 0)) ∈ φ.range := by
      have heq : qB (SemidirectProduct.inl (QuaternionGroup.xa 0)) = yB * xB * yB ^ (-3 * k) := by
        simp only [xB, yB, ← map_zpow, ← map_mul, hyxS, hyS_zpow, hmulB]; congr 1
        exact SemidirectProduct.ext (by simp [mkB])
          (Multiplicative.toAdd.injective (by simp [mkB]))
      rw [heq]; exact mul_mem (mul_mem hyM hxM) (zpow_mem hyM _)
    have hq_cases : ∀ q : QuaternionGroup 2, q = 1 ∨ q = QuaternionGroup.a 1 ∨
        q = QuaternionGroup.a 1 * QuaternionGroup.a 1 ∨ q = (QuaternionGroup.a 1)⁻¹ ∨
        q = QuaternionGroup.xa 0 ∨ q = QuaternionGroup.xa 0 * QuaternionGroup.a 1 ∨
        q = (QuaternionGroup.xa 0)⁻¹ ∨ q = QuaternionGroup.a 1 * QuaternionGroup.xa 0 := by decide
    have hL : qB (SemidirectProduct.inl s.left) ∈ φ.range := by
      rcases hq_cases s.left with h | h | h | h | h | h | h | h
      · rw [h, map_one, map_one]; exact one_mem _
      · rw [h]; exact hI
      · rw [h, map_mul, map_mul]; exact mul_mem hI hI
      · rw [h, map_inv, map_inv]; exact inv_mem hI
      · rw [h]; exact hJ
      · rw [h, map_mul, map_mul]; exact mul_mem hJ hI
      · rw [h, map_inv, map_inv]; exact inv_mem hJ
      · rw [h, map_mul, map_mul]; exact mul_mem hI hJ
    rw [← SemidirectProduct.inl_left_mul_inr_right s, map_mul]; exact mul_mem hL hR
  have _ : Finite (PresentedGroup (orderFourRelators t a ((t / 2 : ℕ) : ℤ))) :=
    orderFour_finite ht a _
  exact MulEquiv.ofBijective φ (hφ_surj.bijective_of_nat_card_le
    ((orderFour_card_le ht a _).trans (card_orderFourGroupB ht ht_ev).ge))

end ExplicitModels

/-! ### 3. Proposition 3: Classification and Commutator Subgroups -/

section PropositionThree

/-- Admissibility predicate for Case (A) of Proposition 3 (`q = 4`, commutator `C_2 × C_2`). -/
@[expose] def IsAdmissibleOrderFourA (t : ℕ) (a e : ℤ) : Prop :=
  1 ≤ t ∧ ((a : ZMod t) = -1 ∨ (Even t ∧ (a : ZMod t) = -1 + ((t / 2 : ℕ) : ZMod t))) ∧
    (e : ZMod t) = 0

/-- Admissibility predicate for Case (B) of Proposition 3 (`q = 4`, commutator `Q_8`). -/
@[expose] def IsAdmissibleOrderFourB (t : ℕ) (a e : ℤ) : Prop :=
  1 ≤ t ∧ 4 ∣ t ∧
    ((a : ZMod t) = -1 + ((t / 4 : ℕ) : ZMod t) ∨ (a : ZMod t) = -1 - ((t / 4 : ℕ) : ZMod t)) ∧
    (e : ZMod t) = ((t / 2 : ℕ) : ZMod t)

/-- Combined admissibility predicate for Proposition 3: Case (A) or (B). -/
@[expose] def IsAdmissibleOrderFour (t : ℕ) (a e : ℤ) : Prop :=
  IsAdmissibleOrderFourA t a e ∨ IsAdmissibleOrderFourB t a e

/-- Any admissible parameter triple `(t, a, e)` has `1 ≤ t`. -/
theorem IsAdmissibleOrderFour.one_le {t : ℕ} {a e : ℤ} (h : IsAdmissibleOrderFour t a e) :
    1 ≤ t := h.elim (fun hA ↦ hA.1) (fun hB ↦ hB.1)

private lemma isAdmissibleOrderFour_e_eq {t : ℕ} {a e : ℤ} (h : IsAdmissibleOrderFour t a e) :
    (e : ZMod t) = 2 * ((a : ZMod t) + 1) := by
  rcases h with ⟨_, ha | ⟨⟨k, rfl⟩, ha⟩, he⟩ | ⟨_, ⟨k, rfl⟩, ha | ha, he⟩
  · rw [he, ha]; ring
  · rw [he, ha, show (k + k) / 2 = k by omega]
    have hk : ((k + k : ℕ) : ZMod (k + k)) = 0 := ZMod.natCast_self (k + k)
    push_cast at hk ⊢; linear_combination -hk
  · rw [he, ha, show 4 * k / 2 = 2 * k by omega, show 4 * k / 4 = k by omega]; push_cast; ring
  · rw [he, ha, show 4 * k / 2 = 2 * k by omega, show 4 * k / 4 = k by omega]
    have hk : ((4 * k : ℕ) : ZMod (4 * k)) = 0 := ZMod.natCast_self (4 * k)
    push_cast at hk ⊢; linear_combination hk

/-- **Proposition 3 (Converse)**: if `(t, a, e)` satisfies Case (A) or (B),
then `PresentedGroup (orderFourRelators t a e)` has order `12 * t` and `y` has order `3 * t`. -/
theorem prop_q_eq_four_converse {t : ℕ} {a e : ℤ} (hadm : IsAdmissibleOrderFour t a e) :
    Nat.card (PresentedGroup (orderFourRelators t a e)) = 12 * t ∧
      orderOf (PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) = 3 * t := by
  have hcard : Nat.card (PresentedGroup (orderFourRelators t a e)) = 12 * t := by
    rcases hadm with ⟨ht, ha, he⟩ | ⟨ht, h4, ha, he⟩
    · obtain ⟨ω, hω⟩ := exists_primitive_gf4
      rw [Nat.card_congr ((orderFourRelators_mulEquiv_of_modEq rfl (by simpa using he)).trans
        (orderFourPresentedMulEquivA ht ha ω hω)).toEquiv, card_orderFourGroupA ht ω hω]
    · have ht_ev : Even t := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
      have _ : (orderFourCenterB t).Normal :=
        Subgroup.normal_of_le_center (orderFourCenterB_le_center t)
      have he' : (e : ZMod t) = (((t / 2 : ℕ) : ℤ) : ZMod t) := by rw [Int.cast_natCast]; exact he
      rw [Nat.card_congr ((orderFourRelators_mulEquiv_of_modEq rfl he').trans
        (orderFourPresentedMulEquivB ht h4 ha)).toEquiv, card_orderFourGroupB ht ht_ev]
  exact ⟨hcard, (orderFour_card_eq_iff_orderOf_y hadm.one_le a e).mp hcard⟩

private lemma orderFour_commutator_identities (t : ℕ) (a e : ℤ) :
    let G := PresentedGroup (orderFourRelators t a e)
    let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1
    let c : G := x ^ 3 * y ^ 3
    let g₁ : G := rcomm x⁻¹ y; let g₂ : G := rcomm y⁻¹ x; let g₃ : G := rcomm x y
    c = y ^ (3 * (a + 1)) ∧ c ∈ Subgroup.center G ∧
    g₁ ^ 2 = c ^ 2 ∧ g₂ ^ 2 = c ^ 2 ∧ g₃ ^ 2 = (c ^ 2)⁻¹ ∧
    rcomm (x * y) (y * x) = c ^ 2 ∧ g₁ * g₂ = c ^ 2 * g₃ ∧ g₂ * g₁ = c ^ 2 * g₃⁻¹ ∧
    commutator G = Subgroup.closure {g₁, g₂} ∧
    commutator G = Subgroup.closure {g₁, g₃, g₂} ∧
    commutator G ⊔ Subgroup.zpowers y = ⊤ := by
  intro G x y c g₁ g₂ g₃
  have hx3 : x ^ 3 = y ^ (3 * a) := orderFour_rel_cube t a e
  have hy3c : y ^ 3 ∈ Subgroup.center G :=
    orderFour_zpowers_y_cube_le_center t a e (Subgroup.mem_zpowers _)
  have hc_eq : c = y ^ (3 * (a + 1)) := by
    change x ^ 3 * y ^ 3 = _; rw [hx3, show y ^ 3 = y ^ (3 : ℤ) from rfl, ← zpow_add]; congr 1; ring
  have hcc : c ∈ Subgroup.center G :=
    hc_eq ▸ zpow_mul y 3 (a + 1) ▸ Subgroup.zpow_mem (Subgroup.center G) hy3c (a + 1)
  have hx3c : x ^ 3 ∈ Subgroup.center G :=
    hx3 ▸ zpow_mul y 3 a ▸ Subgroup.zpow_mem (Subgroup.center G) hy3c a
  have hxy2 : (x * y) ^ 2 = 1 := orderFour_rel_xy_sq t a e
  have hyx2 : (y * x) ^ 2 = 1 := by
    rw [show y * x = y * (x * y) * y⁻¹ by group, conj_pow, hxy2]; group
  have hxy_inv : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (by simpa [sq] using hxy2)
  have hyx_inv : (y * x)⁻¹ = y * x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hyx2)
  have hyx_eq : y⁻¹ * x⁻¹ = x * y := by rw [← mul_inv_rev, hxy_inv]
  have hxy_eq : x⁻¹ * y⁻¹ = y * x := by rw [← mul_inv_rev, hyx_inv]
  have hcy := Subgroup.mem_center_iff.mp hy3c; have hcx := Subgroup.mem_center_iff.mp hx3c
  have hcc_m := Subgroup.mem_center_iff.mp hcc
  have hmul_c : ∀ u v : G, (c * u) * (c * v) = c ^ 2 * (u * v) := fun u v ↦ by
    rw [mul_assoc c u, ← mul_assoc u c, hcc_m u, sq]; group
  have hx3_inv : x ^ 3 * x⁻¹ = x * x := by rw [pow_succ, mul_inv_cancel_right, sq]
  have hy3_inv : y ^ 3 * y⁻¹ = y * y := by rw [pow_succ, mul_inv_cancel_right, sq]
  have hg₁ : g₁ = c * (y * x) := by
    calc rcomm x⁻¹ y = x * (y⁻¹ * x⁻¹) * y := by simp only [rcomm_def, inv_inv, mul_assoc]
      _ = (x ^ 3 * x⁻¹) * (y ^ 3 * y⁻¹) := by rw [hyx_eq, hx3_inv, hy3_inv]; simp only [mul_assoc]
      _ = x ^ 3 * (y ^ 3 * x⁻¹) * y⁻¹ := by rw [← hcy x⁻¹]; group
      _ = c * (y * x) := by rw [← hxy_eq]; simp only [c, mul_assoc]
  have hg₂ : g₂ = c * (x * y) := by
    calc rcomm y⁻¹ x = y * (x⁻¹ * y⁻¹) * x := by simp only [rcomm_def, inv_inv, mul_assoc]
      _ = (y ^ 3 * y⁻¹) * (x ^ 3 * x⁻¹) := by rw [hxy_eq, hx3_inv, hy3_inv]; simp only [mul_assoc]
      _ = (y ^ 3 * x ^ 3) * (y⁻¹ * x⁻¹) := by
            rw [mul_assoc (y ^ 3), ← mul_assoc y⁻¹, hcx y⁻¹]; group
      _ = c * (x * y) := by rw [hyx_eq, hcx (y ^ 3)]
  have hg₃_raw : g₃ = (y * x) * (x * y) := by change x⁻¹ * y⁻¹ * x * y = _; rw [hxy_eq, mul_assoc]
  have hg₃ : g₃ = g₁⁻¹ * g₂ := by
    rw [hg₁, hg₂, mul_inv_rev, hyx_inv, mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel, one_mul,
      hg₃_raw]
  have hg₁2 : g₁ ^ 2 = c ^ 2 := by rw [hg₁, sq, hmul_c, ← sq, hyx2, mul_one]
  have hg₂2 : g₂ ^ 2 = c ^ 2 := by rw [hg₂, sq, hmul_c, ← sq, hxy2, mul_one]
  have hrc : rcomm (x * y) (y * x) = c ^ 2 := by
    have h1 : rcomm (x * y) (y * x) = x * y ^ 2 * x ^ 2 * y ^ 2 * x := by
      simp only [rcomm_def, hxy_inv, hyx_inv, sq, mul_assoc]
    rw [h1, show x ^ 2 = x ^ 3 * x⁻¹ by group, show y ^ 2 = y ^ 3 * y⁻¹ by group]
    calc x * (y ^ 3 * y⁻¹) * (x ^ 3 * x⁻¹) * (y ^ 3 * y⁻¹) * x
        = y ^ 3 * (x * y⁻¹ * (x ^ 3 * x⁻¹) * (y ^ 3 * y⁻¹) * x) := by
            rw [← mul_assoc x (y ^ 3), hcy x]; group
      _ = y ^ 3 * (x ^ 3 * (x * y⁻¹ * x⁻¹ * (y ^ 3 * y⁻¹) * x)) := by
            congr 1; rw [← mul_assoc (x * y⁻¹) (x ^ 3), hcx (x * y⁻¹)]; group
      _ = y ^ 3 * (x ^ 3 * (y ^ 3 * (x * (y⁻¹ * x⁻¹) * y⁻¹ * x))) := by
            congr 2; rw [← mul_assoc (x * y⁻¹ * x⁻¹) (y ^ 3), hcy (x * y⁻¹ * x⁻¹)]; group
      _ = y ^ 3 * (x ^ 3 * (y ^ 3 * x ^ 3)) := by
            congr 3; rw [hyx_eq, show x * (x * y) * y⁻¹ * x = x * x * x by group, pow_succ, sq]
      _ = c ^ 2 := by
            rw [sq]; simp only [c]
            rw [show y ^ 3 * (x ^ 3 * (y ^ 3 * x ^ 3)) = (y ^ 3 * x ^ 3) * (y ^ 3 * x ^ 3) by
              group, hcx (y ^ 3)]
  have hg₃2 : g₃ ^ 2 = (c ^ 2)⁻¹ := by
    rw [← hrc, rcomm_inv, rcomm_def, hyx_inv, hxy_inv, hg₃_raw, sq]; group
  have hg₁g₂ : g₁ * g₂ = c ^ 2 * g₃ := by rw [hg₁, hg₂, hg₃_raw, hmul_c]
  have hg₂g₁ : g₂ * g₁ = c ^ 2 * g₃⁻¹ := by
    rw [hg₁, hg₂, hg₃_raw, mul_inv_rev, hxy_inv, hyx_inv, hmul_c]
  let H : Subgroup G := Subgroup.closure {g₁, g₂}
  have hg₁H : g₁ ∈ H := Subgroup.subset_closure (by simp)
  have hg₂H : g₂ ∈ H := Subgroup.subset_closure (by simp)
  have hy_g₂ : y * g₂ * y⁻¹ = g₁ := by rw [hg₁, hg₂, ← mul_assoc y c, hcc_m y]; group
  have hy_g₁ : y * g₁ * y⁻¹ = g₂ * g₁ := by
    rw [hg₂g₁, hg₁, hg₃_raw, mul_inv_rev, hxy_inv, hyx_inv]
    calc y * (c * (y * x)) * y⁻¹ = c * (y * y * x * y⁻¹) := by
            rw [← mul_assoc y c, hcc_m y]; group
      _ = c * (y ^ 3 * (y⁻¹ * (x ^ 3 * (x⁻¹ * x⁻¹)) * y⁻¹)) := by
            rw [← hy3_inv]; nth_rw 1 [show x = x ^ 3 * (x⁻¹ * x⁻¹) by group]; group
      _ = c * (y ^ 3 * (x ^ 3 * ((y⁻¹ * x⁻¹) * (x⁻¹ * y⁻¹)))) := by
            congr 2; rw [← mul_assoc y⁻¹ (x ^ 3), hcx y⁻¹]; group
      _ = c ^ 2 * (x * y * (y * x)) := by
            rw [hyx_eq, hxy_eq, sq]; simp only [c]
            rw [← mul_assoc (y ^ 3) (x ^ 3), hcx (y ^ 3)]; group
  have hy_norm : y ∈ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    have hdir : ∀ w : G, (∀ g ∈ ({g₁, g₂} : Set G), w * g * w⁻¹ ∈ H) →
        ∀ h ∈ H, w * h * w⁻¹ ∈ H := fun w hw h hh ↦
      (show H.map (MulAut.conj w).toMonoidHom ≤ H by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨g, hg, rfl⟩; exact hw g hg) ⟨h, hh, rfl⟩
    have h1 := hdir y (by rintro _ (rfl | rfl); exacts [hy_g₁ ▸ mul_mem hg₂H hg₁H, hy_g₂ ▸ hg₁H])
    have h2 : ∀ h ∈ H, y⁻¹ * h * y ∈ H := by
      simpa using hdir y⁻¹ (by
        rintro _ (rfl | rfl)
        · rw [show y⁻¹ * g₁ * y⁻¹⁻¹ = g₂ by rw [← hy_g₂]; group]; exact hg₂H
        · have hg2_conj : y⁻¹ * g₂ * y⁻¹⁻¹ = g₁ * g₂⁻¹ := by
            have hstep : y⁻¹ * (y * g₁ * y⁻¹ * g₁⁻¹) * y⁻¹⁻¹ = g₁ * (y⁻¹ * g₁ * y)⁻¹ := by group
            have hy1g1 : y⁻¹ * g₁ * y = g₂ := by rw [← hy_g₂]; group
            have hg2eq : g₂ = y * g₁ * y⁻¹ * g₁⁻¹ := by rw [hy_g₁]; group
            calc y⁻¹ * g₂ * y⁻¹⁻¹
                = y⁻¹ * (y * g₁ * y⁻¹ * g₁⁻¹) * y⁻¹⁻¹ := by rw [← hg2eq]
              _ = g₁ * (y⁻¹ * g₁ * y)⁻¹ := hstep
              _ = g₁ * g₂⁻¹ := by rw [hy1g1]
          rw [hg2_conj]
          exact mul_mem hg₁H (inv_mem hg₂H))
    exact fun h ↦ ⟨h1 h, fun hh ↦ by simpa [mul_assoc] using h2 _ hh⟩
  have hH_norm : H.Normal := by
    have htop : (⊤ : Subgroup G) ≤ Subgroup.normalizer (H : Set G) := by
      rw [← orderFour_closure_eq_top t a e, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · rw [show (PresentedGroup.of 0 : G) = c⁻¹ * g₂ * y⁻¹ by change x = _; rw [hg₂]; group]
        exact mul_mem (mul_mem (Subgroup.center_le_normalizer _ (inv_mem hcc))
          (Subgroup.le_normalizer hg₂H)) (inv_mem hy_norm)
      · exact hy_norm
    exact ⟨fun h hh g ↦ (Subgroup.mem_normalizer_iff.mp (htop trivial) h).mp hh⟩
  have hsup : H ⊔ Subgroup.zpowers y = ⊤ := by
    rw [eq_top_iff, ← orderFour_closure_eq_top t a e, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [show (PresentedGroup.of 0 : G) = g₂ * (y ^ (-(3 * (a + 1))) * y⁻¹) by
        change x = g₂ * (y ^ (-(3 * (a + 1))) * y⁻¹)
        rw [hg₂, zpow_neg, ← hc_eq, mul_assoc c, ← mul_assoc (x * y) c⁻¹,
          Subgroup.mem_center_iff.mp (inv_mem hcc) (x * y)]; group]
      exact mul_mem (Subgroup.mem_sup_left hg₂H)
        (Subgroup.mem_sup_right (mul_mem (Subgroup.zpow_mem_zpowers y _)
          (inv_mem (Subgroup.mem_zpowers y))))
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers y)
  have _ : IsMulCommutative (Subgroup.zpowers y) := ⟨⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext <| by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact Commute.zpow_zpow_self y m n⟩⟩
  have hcomm_eq : commutator G = H := le_antisymm
    (Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup)
    (by rw [Subgroup.closure_le]; rintro g (rfl | rfl) <;>
          (change rcomm _ _ ∈ commutator G; rw [rcomm_eq_commutatorElement_inv]
           exact Subgroup.commutator_mem_commutator trivial trivial))
  have hcomm_eq3 : commutator G = Subgroup.closure {g₁, g₃, g₂} := by
    rw [hcomm_eq]; refine le_antisymm (Subgroup.closure_mono (by rintro z (rfl | rfl) <;> simp)) ?_
    rw [Subgroup.closure_le]; rintro z (rfl | rfl | rfl)
    exacts [hg₁H, hg₃ ▸ mul_mem (inv_mem hg₁H) hg₂H, hg₂H]
  exact ⟨hc_eq, hcc, hg₁2, hg₂2, hg₃2, hrc, hg₁g₂, hg₂g₁, hcomm_eq, hcomm_eq3, hcomm_eq ▸ hsup⟩

private lemma zmod_two_mul_eq_zero {t : ℕ} {u : ℤ} (h : 2 * (u : ZMod t) = 0) :
    (u : ZMod t) = 0 ∨ (Even t ∧ (u : ZMod t) = ((t / 2 : ℕ) : ZMod t)) := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * u) t).mp (by push_cast; exact h)
  rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left; exact (ZMod.intCast_zmod_eq_zero_iff_dvd u t).mpr ⟨r, by linarith⟩
  · right
    have h2mul : (2 : ℤ) ∣ (t : ℤ) * (2 * r + 1) := ⟨u, by linarith⟩
    have h2t : (2 : ℤ) ∣ (t : ℤ) :=
      (Int.prime_two.dvd_mul.mp h2mul).resolve_right (fun ⟨m, hm⟩ ↦ by omega)
    have ht_ev : Even t := even_iff_two_dvd.mpr (Int.ofNat_dvd.mp h2t)
    obtain ⟨k, rfl⟩ := ht_ev
    refine ⟨⟨k, rfl⟩, ?_⟩
    rw [show (k + k) / 2 = k by omega, ← sub_eq_zero]
    simpa [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd (u - k) (k + k)).mpr
      ⟨r, by push_cast at hq ⊢; linarith⟩

private lemma pow_zmod_val_add {G : Type*} [Group G] {n : ℕ} [NeZero n] {u : G} (hu : u ^ n = 1)
    (i j : ZMod n) : u ^ i.val * u ^ j.val = u ^ (i + j).val := by
  rw [← pow_add, ZMod.val_add]; conv_lhs => rw [← Nat.div_add_mod (i.val + j.val) n]
  rw [pow_add, pow_mul, hu, one_pow, one_mul]

private lemma surjective_of_closure_pair {G H : Type*} [Group G] [Group H] {S : Subgroup G}
    {g₁ g₂ : G} (hS : S = Subgroup.closure {g₁, g₂}) (ψ : H →* S)
    (h1 : (⟨g₁, hS ▸ Subgroup.subset_closure (by simp)⟩ : S) ∈ ψ.range)
    (h2 : (⟨g₂, hS ▸ Subgroup.subset_closure (by simp)⟩ : S) ∈ ψ.range) :
    Function.Surjective ψ := fun ⟨u, hu⟩ ↦ by
  have hmem : ∀ w ∈ Subgroup.closure ({g₁, g₂} : Set G),
      ∀ hw : w ∈ S, (⟨w, hw⟩ : S) ∈ ψ.range := fun w hw ↦
    Subgroup.closure_induction (fun z hz _ ↦ by rcases hz with rfl | rfl; exacts [h1, h2])
      (fun _ ↦ one_mem _)
      (fun _ _ ha hb ih₁ ih₂ _ ↦ mul_mem (ih₁ (hS ▸ ha)) (ih₂ (hS ▸ hb)))
      (fun _ ha ih _ ↦ inv_mem (ih (hS ▸ ha))) hw
  exact hmem u (hS ▸ hu) hu

/-- **Proposition 3 (Forward)**: if
`G = PresentedGroup (orderFourRelators t a e)` has `orderOf y = 3 * t` and `Nat.card G = 12 * t`
(`t ≥ 1`), then `(a, e)` and `commutator G` fall into Case (A) (`C_2 × C_2`, trivial intersection
with `⟨y⟩`) or Case (B) (`Q_8`, intersection `⟨y^{3t/2}⟩`). -/
theorem prop_q_eq_four_forward {t : ℕ} (ht : 1 ≤ t) {a e : ℤ}
    (hy : orderOf (PresentedGroup.of 1 : PresentedGroup (orderFourRelators t a e)) = 3 * t)
    (hcard : Nat.card (PresentedGroup (orderFourRelators t a e)) = 12 * t) :
    let G := PresentedGroup (orderFourRelators t a e)
    let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1
    (((a ≡ -1 [ZMOD (t : ℤ)]) ∨ (Even t ∧ (a : ZMod t) = -1 + ((t / 2 : ℕ) : ZMod t))) ∧
      (e : ZMod t) = 0 ∧
      Nonempty (commutator G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      commutator G ⊓ Subgroup.zpowers y = ⊥ ∧
      commutator G = Subgroup.closure {rcomm x⁻¹ y, rcomm y⁻¹ x}) ∨
    (4 ∣ t ∧
      ((a : ZMod t) = -1 + ((t / 4 : ℕ) : ZMod t) ∨ (a : ZMod t) = -1 - ((t / 4 : ℕ) : ZMod t)) ∧
      (e : ZMod t) = ((t / 2 : ℕ) : ZMod t) ∧
      Nonempty (commutator G ≃* QuaternionGroup 2) ∧
      commutator G ⊓ Subgroup.zpowers y = Subgroup.zpowers (y ^ (3 * t / 2)) ∧
      commutator G = Subgroup.closure {rcomm x⁻¹ y, rcomm x y, rcomm y⁻¹ x}) := by
  intro G x y
  have _ : Finite G := orderFour_finite ht a e
  obtain ⟨ω, hω⟩ := exists_primitive_gf4
  set N := Subgroup.zpowers (y ^ 3)
  have _ : N.Normal := orderFour_normal_zpowers_y_cube t a e
  have hSchur : Nat.card ↥(commutator G ⊓ N) ≤ 2 := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact prop_Schur_q_eq_four (p := 2) (k := 2) (s := t) (by decide) ht y
      (by simpa using hy) (orderFour_zpowers_y_cube_le_center t a e)
      (orderFourQuotientMulEquiv t a e ω hω) (by decide)
  obtain ⟨hc_eq, hcc, hg₁2, hg₂2, hg₃2, hrc, hg₁g₂, hg₂g₁, hcomm2, hcomm3, hsup⟩ :=
    orderFour_commutator_identities t a e
  set c : G := x ^ 3 * y ^ 3
  set g₁ : G := rcomm x⁻¹ y; set g₂ : G := rcomm y⁻¹ x; set g₃ : G := rcomm x y
  have hc2_eq : c ^ 2 = y ^ (3 * e) := hrc.symm.trans (orderFour_rel_comm_xy_yx t a e)
  have hy3_ord : orderOf (y ^ 3) = t := by
    rw [orderOf_pow' y (by decide : 3 ≠ 0), hy, Nat.gcd_eq_right (dvd_mul_right 3 t)]; omega
  have hzpow_iff : ∀ u v : ℤ, y ^ (3 * u) = y ^ (3 * v) ↔ (u : ZMod t) = v := fun u v ↦ by
    have h1 : y ^ (3 * u) = (y ^ 3) ^ u := by rw [zpow_mul]; rfl
    have h2 : y ^ (3 * v) = (y ^ 3) ^ v := by rw [zpow_mul]; rfl
    rw [h1, h2, ← mul_inv_eq_one, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg,
      ← orderOf_dvd_iff_zpow_eq_one, hy3_ord, ← ZMod.intCast_eq_intCast_iff_dvd_sub v u t, eq_comm]
  have he_eq : (e : ZMod t) = 2 * ((a : ZMod t) + 1) := by
    have h1 : y ^ (3 * e) = y ^ (3 * (2 * (a + 1))) := by
      rw [← hc2_eq, hc_eq, sq, ← zpow_add]; congr 1; ring
    simpa [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat] using
      (hzpow_iff e (2 * (a + 1))).mp h1
  have hc2_mem : c ^ 2 ∈ commutator G ⊓ N :=
    ⟨hrc ▸ rcomm_eq_commutatorElement_inv (x * y) (y * x) ▸
      Subgroup.commutator_mem_commutator trivial trivial,
     hc2_eq ▸ by rw [zpow_mul]; exact Subgroup.zpow_mem N (Subgroup.mem_zpowers _) e⟩
  have hord_c2 : orderOf (c ^ 2) ≤ 2 := by
    rw [← Nat.card_zpowers]
    have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hc2_mem)
    exact (Nat.le_of_dvd Nat.card_pos hd).trans hSchur
  have hc4 : (c ^ 2) ^ 2 = 1 := by
    have hpos : 0 < orderOf (c ^ 2) := orderOf_pos (c ^ 2)
    rcases (by omega : orderOf (c ^ 2) = 1 ∨ orderOf (c ^ 2) = 2) with h1 | h2
    · rw [orderOf_eq_one_iff.mp h1, one_pow]
    · have h := pow_orderOf_eq_one (c ^ 2); rwa [h2] at h
  have h2e : 2 * (e : ZMod t) = 0 := by
    have h1 : y ^ (3 * (2 * e)) = y ^ (3 * (0 : ℤ)) := by
      rw [mul_zero, zpow_zero, ← hc4, hc2_eq, sq, ← zpow_add]; congr 1; ring
    simpa [Int.cast_mul, Int.cast_ofNat] using (hzpow_iff (2 * e) 0).mp h1
  have hcard_rel :
      Nat.card ↥(commutator G) = 4 * Nat.card ↥(commutator G ⊓ Subgroup.zpowers y) := by
    have hidx : (commutator G).index = (commutator G).relIndex (Subgroup.zpowers y) := by
      rw [← Subgroup.relIndex_top_right, ← hsup, Subgroup.relIndex_sup_left]
    have h1 : Nat.card ↥(commutator G) * (commutator G).index = 12 * t := by
      rw [Subgroup.card_mul_index, hcard]
    have h2 : (commutator G).index * Nat.card ↥(commutator G ⊓ Subgroup.zpowers y) = 3 * t := by
      rw [hidx, Subgroup.relIndex_mul_card, Nat.card_zpowers, hy]
    have h3 : Nat.card ↥(commutator G) * (3 * t) =
        12 * t * Nat.card ↥(commutator G ⊓ Subgroup.zpowers y) := by
      rw [← h2, ← mul_assoc, h1]
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 3 * t) (by linarith)
  let g₁' : commutator G := ⟨g₁, hcomm2 ▸ Subgroup.subset_closure (by simp)⟩
  let g₂' : commutator G := ⟨g₂, hcomm2 ▸ Subgroup.subset_closure (by simp)⟩
  rcases zmod_two_mul_eq_zero h2e with he0 | ⟨⟨k, htk⟩, he_val⟩
  · left
    have ha_cases : (a ≡ -1 [ZMOD (t : ℤ)]) ∨
        (Even t ∧ (a : ZMod t) = -1 + ((t / 2 : ℕ) : ZMod t)) := by
      have h2a : 2 * ((a + 1 : ℤ) : ZMod t) = 0 := by push_cast; rw [← he_eq, he0]
      rcases zmod_two_mul_eq_zero h2a with h1 | ⟨ht_ev, h2⟩
      · left; exact (ZMod.intCast_eq_intCast_iff a (-1) t).mp
          (by rw [Int.cast_neg, Int.cast_one]; push_cast at h1; linear_combination h1)
      · right; refine ⟨ht_ev, ?_⟩; push_cast at h2; linear_combination h2
    have hc2_one : c ^ 2 = 1 := by
      rw [hc2_eq, (hzpow_iff e 0).mpr (by simpa using he0), mul_zero, zpow_zero]
    have hg₁'2 : g₁' ^ 2 = 1 := Subtype.ext (by change g₁ ^ 2 = 1; rw [hg₁2, hc2_one])
    have hg₂'2 : g₂' ^ 2 = 1 := Subtype.ext (by change g₂ ^ 2 = 1; rw [hg₂2, hc2_one])
    have hcomm12 : g₁' * g₂' = g₂' * g₁' := Subtype.ext <| by
      change g₁ * g₂ = g₂ * g₁; rw [hg₁g₂, hg₂g₁, hc2_one, one_mul, one_mul]
      exact (inv_eq_of_mul_eq_one_right (by simpa [sq, hc2_one] using hg₃2)).symm
    let ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* commutator G :=
      { toFun := fun p ↦ g₁' ^ p.1.toAdd.val * g₂' ^ p.2.toAdd.val
        map_one' := by simp
        map_mul' := fun p q ↦ by
          change g₁' ^ (p.1.toAdd + q.1.toAdd).val * g₂' ^ (p.2.toAdd + q.2.toAdd).val = _
          have hc := (Commute.pow_right (Commute.pow_left hcomm12 q.1.toAdd.val) p.2.toAdd.val).eq
          rw [← pow_zmod_val_add hg₁'2, ← pow_zmod_val_add hg₂'2, mul_assoc (g₁' ^ p.1.toAdd.val),
            mul_assoc (g₁' ^ p.1.toAdd.val), ← mul_assoc (g₁' ^ q.1.toAdd.val),
            ← mul_assoc (g₂' ^ p.2.toAdd.val), hc] }
    have hψ_surj : Function.Surjective ψ := surjective_of_closure_pair hcomm2 ψ
      ⟨(Multiplicative.ofAdd 1, 1), by simp [ψ, g₁', ZMod.val_one]⟩
      ⟨(1, Multiplicative.ofAdd 1), by simp [ψ, g₂', ZMod.val_one]⟩
    have hcardV4 : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcard_le4 : Nat.card ↥(commutator G) ≤ 4 :=
      (Nat.card_le_card_of_surjective ψ hψ_surj).trans hcardV4.le
    have hinf_pos : 1 ≤ Nat.card ↥(commutator G ⊓ Subgroup.zpowers y) := Nat.card_pos
    have hinf_one : Nat.card ↥(commutator G ⊓ Subgroup.zpowers y) = 1 := by omega
    have hcard4 : Nat.card ↥(commutator G) = 4 := by omega
    exact ⟨ha_cases, he0,
      ⟨(MulEquiv.ofBijective ψ (hψ_surj.bijective_of_nat_card_le (by rw [hcardV4, hcard4]))).symm⟩,
      Subgroup.card_eq_one.mp hinf_one, hcomm2⟩
  · right
    have h4 : 4 ∣ t := by
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (a + 1) - k) t).mp (by
        push_cast; rw [← he_eq, he_val, htk, show (k + k) / 2 = k by omega, sub_self])
      have h2k : (2 : ℤ) ∣ (k : ℤ) :=
        ⟨a + 1 - (k : ℤ) * q, by rw [htk] at hq; push_cast at hq ⊢; linarith⟩
      obtain ⟨m, hm⟩ := Int.ofNat_dvd.mp h2k
      exact ⟨m, by rw [htk, hm]; ring⟩
    have ha_pm : (a : ZMod t) = -1 + ((t / 4 : ℕ) : ZMod t) ∨
        (a : ZMod t) = -1 - ((t / 4 : ℕ) : ZMod t) := by
      obtain ⟨m, rfl⟩ := h4
      have h2u : 2 * (((a + 1 - (m : ℤ)) : ℤ) : ZMod (4 * m)) = 0 := by
        push_cast; rw [show 2 * ((a : ZMod (4 * m)) + 1 - (m : ZMod (4 * m))) =
          2 * ((a : ZMod (4 * m)) + 1) - (2 * m : ZMod (4 * m)) by ring, ← he_eq, he_val,
          show 4 * m / 2 = 2 * m by omega]; push_cast; ring
      rw [show 4 * m / 4 = m by omega]
      rcases zmod_two_mul_eq_zero h2u with h1 | ⟨_, h2⟩
      · left; push_cast at h1; linear_combination h1
      · right; rw [show 4 * m / 2 = 2 * m by omega] at h2
        have hm0 : ((4 * m : ℕ) : ZMod (4 * m)) = 0 := ZMod.natCast_self (4 * m)
        push_cast at h2 hm0; linear_combination h2 + hm0
    have hz_eq : c ^ 2 = y ^ (3 * t / 2) := by
      rw [hc2_eq, (hzpow_iff e (t / 2 : ℕ)).mpr (by rw [Int.cast_natCast]; exact he_val),
        show (3 * ((t / 2 : ℕ) : ℤ)) = ((3 * t / 2 : ℕ) : ℤ) by
          obtain ⟨m, rfl⟩ := h4; push_cast; omega, zpow_natCast]
    have hz_ne : y ^ (3 * t / 2) ≠ 1 := fun h1 ↦ by
      have hd := orderOf_dvd_of_pow_eq_one h1; rw [hy] at hd
      have hpos : 0 < 3 * t / 2 := by obtain ⟨m, rfl⟩ := h4; omega
      have := Nat.le_of_dvd hpos hd; omega
    let z' : commutator G := ⟨c ^ 2, hc2_mem.1⟩
    have hg₁'2 : g₁' ^ 2 = z' := Subtype.ext hg₁2
    have hg₂'2 : g₂' ^ 2 = z' := Subtype.ext hg₂2
    have hg₁'4 : g₁' ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hg₁'2]; exact Subtype.ext hc4
    have hg₁'z : g₁' * g₂' = g₂' * g₁'⁻¹ := Subtype.ext <| by
      have hzc := Subgroup.mem_center_iff.mp (pow_mem hcc 2)
      have hg₃_inv : g₃⁻¹ = c ^ 2 * g₃ := inv_eq_of_mul_eq_one_right <| by
        rw [← mul_assoc, hzc g₃, mul_assoc, ← sq, hg₃2, mul_inv_cancel]
      have hg₁_inv : g₁⁻¹ = c ^ 2 * g₁ := inv_eq_of_mul_eq_one_right <| by
        rw [← mul_assoc, hzc g₁, mul_assoc, ← sq, hg₁2, ← sq, hc4]
      change g₁ * g₂ = g₂ * g₁⁻¹
      rw [hg₁_inv, ← mul_assoc, hzc g₂, mul_assoc, hg₂g₁, hg₁g₂, hg₃_inv, ← mul_assoc, ← sq, hc4,
        one_mul]
    have hconj4 : ∀ n : ℕ, g₁' ^ n * g₂' = g₂' * g₁'⁻¹ ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, hg₁'z, ← mul_assoc, ih, pow_succ, mul_assoc]
    have hinv4 : ∀ i j : ZMod 4, g₁'⁻¹ ^ i.val * g₁' ^ j.val = g₁' ^ (j - i).val := fun i j ↦
      mul_left_cancel (a := g₁' ^ i.val) <| by
        rw [← mul_assoc, inv_pow, mul_inv_cancel, one_mul, pow_zmod_val_add hg₁'4, add_sub_cancel]
    have hg₂_mul : g₂' * g₂' = g₁' ^ 2 := by rw [← sq, hg₂'2, hg₁'2]
    let ψ : QuaternionGroup 2 →* commutator G :=
      { toFun := fun q ↦ match q with | .a i => g₁' ^ i.val | .xa i => g₂' * g₁' ^ i.val
        map_one' := by change g₁' ^ (0 : ZMod 4).val = 1; simp
        map_mul' := fun p q ↦ by
          cases p with
          | a i => cases q with
            | a j => exact (pow_zmod_val_add hg₁'4 i j).symm
            | xa j =>
              change g₂' * g₁' ^ (j - i).val = g₁' ^ i.val * (g₂' * g₁' ^ j.val)
              rw [← mul_assoc, hconj4, mul_assoc, hinv4]
          | xa i => cases q with
            | a j =>
              change g₂' * g₁' ^ (i + j).val = g₂' * g₁' ^ i.val * g₁' ^ j.val
              rw [mul_assoc, pow_zmod_val_add hg₁'4]
            | xa j =>
              change g₁' ^ ((2 : ZMod 4) + j - i).val = g₂' * g₁' ^ i.val * (g₂' * g₁' ^ j.val)
              rw [mul_assoc g₂', ← mul_assoc (g₁' ^ i.val), hconj4, mul_assoc g₂', ← mul_assoc g₂',
                hg₂_mul, hinv4, add_sub_assoc]
              exact (pow_zmod_val_add hg₁'4 2 (j - i)).symm }
    have hψ_surj : Function.Surjective ψ := surjective_of_closure_pair hcomm2 ψ
      ⟨QuaternionGroup.a 1, Subtype.ext (by simp [ψ, g₁']; rfl)⟩
      ⟨QuaternionGroup.xa 0, by simp [ψ, g₂']⟩
    have hcardQ8 : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have hcard_le8 : Nat.card ↥(commutator G) ≤ 8 :=
      (Nat.card_le_card_of_surjective ψ hψ_surj).trans hcardQ8.le
    have hz_le : Subgroup.zpowers (y ^ (3 * t / 2)) ≤ commutator G ⊓ Subgroup.zpowers y :=
      Subgroup.zpowers_le.mpr ⟨hz_eq ▸ hc2_mem.1, pow_mem (Subgroup.mem_zpowers y) _⟩
    have hz_card : Nat.card ↥(Subgroup.zpowers (y ^ (3 * t / 2))) = 2 := by
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (hz_eq ▸ hc4) hz_ne
    have hinf_ge2 : 2 ≤ Nat.card ↥(commutator G ⊓ Subgroup.zpowers y) :=
      hz_card.symm.trans_le (Nat.card_mono (Set.toFinite _) hz_le)
    have hinf_eq2 : Nat.card ↥(commutator G ⊓ Subgroup.zpowers y) = 2 := by omega
    have hcard8 : Nat.card ↥(commutator G) = 8 := by omega
    exact ⟨h4, ha_pm, he_val,
      ⟨(MulEquiv.ofBijective ψ (hψ_surj.bijective_of_nat_card_le (by rw [hcardQ8, hcard8]))).symm⟩,
      (Subgroup.eq_of_le_of_card_ge hz_le (by rw [hz_card, hinf_eq2])).symm, hcomm3⟩

/-- Direct commutator-subgroup consequence of `prop_q_eq_four_forward` for admissible `(t, a, e)`.
-/
theorem prop_q_eq_four_commutator_of_admissible {t : ℕ} {a e : ℤ}
    (hadm : IsAdmissibleOrderFour t a e) :
    let G := PresentedGroup (orderFourRelators t a e)
    let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1
    (IsAdmissibleOrderFourA t a e →
      Nonempty (commutator G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      commutator G ⊓ Subgroup.zpowers y = ⊥ ∧
      commutator G = Subgroup.closure {rcomm x⁻¹ y, rcomm y⁻¹ x}) ∧
    (IsAdmissibleOrderFourB t a e →
      Nonempty (commutator G ≃* QuaternionGroup 2) ∧
      commutator G ⊓ Subgroup.zpowers y = Subgroup.zpowers (y ^ (3 * t / 2)) ∧
      commutator G = Subgroup.closure {rcomm x⁻¹ y, rcomm x y, rcomm y⁻¹ x}) := by
  obtain ⟨hcard, hy⟩ := prop_q_eq_four_converse hadm
  have hfwd := prop_q_eq_four_forward hadm.one_le hy hcard
  have hne : ∀ (h4 : 4 ∣ t), ((t / 2 : ℕ) : ZMod t) ≠ 0 := fun ⟨m, htm⟩ h0 ↦ by
    have hm : 1 ≤ m := by have := hadm.one_le; omega
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (t / 2) t).mp h0); omega
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · rcases hfwd with ⟨_, _, h1, h2, h3⟩ | ⟨h4, _, heB, _, _, _⟩
    · exact ⟨h1, h2, h3⟩
    · exact absurd (hA.2.2 ▸ heB).symm (hne h4)
  · rcases hfwd with ⟨_, heA, _, _, _⟩ | ⟨_, _, _, h1, h2, h3⟩
    · exact absurd (hB.2.2.2 ▸ heA) (hne hB.2.1)
    · exact ⟨h1, h2, h3⟩

end PropositionThree

end Papers.arxiv_2311_09666
