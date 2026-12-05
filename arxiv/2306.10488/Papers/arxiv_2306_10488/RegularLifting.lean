module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.CollinearOrder
public import Papers.arxiv_2306_10488.CycleLifting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regular `n`-Gon Cycle Lifting (`3 ≤ n`)

Formalization of the regular `n`-gon (`3 ≤ n`) cycle-lifting theorems from Shiu-Yuen Cheng and
Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing
maximum energies* (`arXiv:2306.10488`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».regular_lift_of_unitEdges`: planar regular `n`-gon cycle lifting.
* `Papers.«arxiv-2306.10488».space_regular_lift_of_unitEdges`: spatial (`ℝ³`) regular `n`-gon cycle
  lifting.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 520–547) and Section 5 (`Cheng-Wang_4.tex`, lines 656–778):
  exact unpermuted recovery when a boundary-reordered cycle is congruent to the regular `n`-gon.

## Formalization notes

None.
-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

section RegularLifting

private lemma dist_unitRegular_le_one_iff_adj {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b)
    (hle : dist (Polygon.unitRegular n 0 0 a) (Polygon.unitRegular n 0 0 b) ≤ 1) :
    b = finRotate n a ∨ b = (finRotate n).symm a := by
  obtain ⟨d, hdn, hd_eq, hd0⟩ := exists_finRotate_offset a b
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ hab (hd0.mp h)
  rcases eq_or_lt_of_le hd_pos with rfl | hd2
  · left; simpa using hd_eq.symm
  · rcases eq_or_lt_of_le (show d ≤ n - 1 by omega) with rfl | hdn2
    · right
      have hrot_n : (finRotate n)^[n] a = a := by
        ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hrb : finRotate n b = a := by
        rw [← hd_eq, ← Function.iterate_succ_apply' (finRotate n) (n - 1) a,
          show (n - 1).succ = n by omega, hrot_n]
      exact ((finRotate n).eq_symm_apply).mpr hrb
    · exfalso
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdist := Polygon.dist_unitRegular_step (by omega : 2 ≤ n) 0 0 d a
      rw [hd_eq] at hdist
      have hsin_pi : 0 < Real.sin (Real.pi / n) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
          ((div_lt_iff₀ hn_pos).mpr
            (by nlinarith [Real.pi_pos, show (3 : ℝ) ≤ n by exact_mod_cast hn]))
      have hsin_d_pos : 0 < Real.sin (d * Real.pi / n) :=
        Real.sin_pos_of_pos_of_lt_pi
          (div_pos (mul_pos (by exact_mod_cast hd_pos) Real.pi_pos) hn_pos)
          ((div_lt_iff₀ hn_pos).mpr
            (by nlinarith [Real.pi_pos, show (d : ℝ) < n by exact_mod_cast hdn]))
      rw [hdist, abs_of_pos hsin_d_pos, div_le_one hsin_pi] at hle
      let d' := min d (n - d)
      have hd'_ge2 : 2 ≤ d' := le_min hd2 (by omega)
      have hd'_half : 2 * d' ≤ n := by omega
      have hsin_eq : Real.sin (d * Real.pi / n) = Real.sin (d' * Real.pi / n) := by
        rcases min_cases d (n - d) with ⟨heq, _⟩ | ⟨heq, _⟩
        · simp [d', heq]
        · simp only [d', heq]
          rw [Nat.cast_sub hdn.le, sub_mul, sub_div, mul_div_cancel_left₀ _ hn_pos.ne',
            Real.sin_pi_sub]
      have hmono : Real.sin (Real.pi / n) < Real.sin (d' * Real.pi / n) := by
        have hd'_pos : (0 : ℝ) < d' := Nat.cast_pos.mpr (by omega)
        refine Real.strictMonoOn_sin ?_ ?_ ?_
        · exact ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos], (div_le_iff₀ hn_pos).mpr
            (by nlinarith [Real.pi_pos, show (3 : ℝ) ≤ n by exact_mod_cast hn])⟩
        · exact ⟨by linarith [div_pos (mul_pos hd'_pos Real.pi_pos) hn_pos, Real.pi_pos],
            (div_le_iff₀ hn_pos).mpr
              (by nlinarith [Real.pi_pos, show 2 * (d' : ℝ) ≤ n by exact_mod_cast hd'_half])⟩
        · exact div_lt_div_of_pos_right
            (lt_mul_of_one_lt_left Real.pi_pos (by exact_mod_cast (by omega : 1 < d'))) hn_pos
      linarith

private lemma finRotate_iterate_symm_comm (n s : ℕ) (a : Fin n) :
    (finRotate n).symm ((finRotate n)^[s] a) = (finRotate n)^[s] ((finRotate n).symm a) := by
  have h1 : finRotate n ((finRotate n)^[s] ((finRotate n).symm a)) =
      (finRotate n)^[s] (finRotate n ((finRotate n).symm a)) := by
    induction s with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
  rw [Equiv.apply_symm_apply] at h1
  exact (Equiv.symm_apply_eq _).mpr h1.symm

private lemma finRotate_symm_iterate_zero {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) :
    (finRotate n).symm^[k] ⟨0, hn⟩ = -⟨k, hk⟩ := by
  have : NeZero n := ⟨by omega⟩
  have hinv_iter : ∀ (m : ℕ) (x : Fin n), (finRotate n).symm^[m] ((finRotate n)^[m] x) = x := by
    intro m x
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Equiv.symm_apply_apply, ih]
  have hfwd_neg : (finRotate n)^[k] (-⟨k, hk⟩) = ⟨0, hn⟩ := by
    ext
    rw [finRotate_iterate_val_eq_mod]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hne0 : (⟨k, hk⟩ : Fin n) ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), Fin.val_mk,
        Nat.sub_add_cancel hk.le, Nat.mod_self, Fin.val_mk]
  rw [← hfwd_neg, hinv_iter]

/-- Regular `n`-gon cycle lifting (`3 ≤ n`): if `Γ = ⟨q ∘ σ⟩` is congruent to the regular `n`-gon
and `q` has unit-bounded edges, then `q` itself is planar convex, unit-edged, and congruent to
the regular `n`-gon. -/
theorem regular_lift_of_unitEdges {n : ℕ} (hn : 3 ≤ n)
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    {σ : Fin n ≃ Fin n}
    (hreg : IsCongruentToRegular (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n)) :
    IsPlanarConvexPolygon q ∧ IsUnitEdges q ∧ IsCongruentToRegular q := by
  have : NeZero n := ⟨by omega⟩
  rw [isCongruentToRegular_iff] at hreg
  obtain ⟨τ, hτ, hmap⟩ := hreg
  let U : Polygon (EuclideanSpace ℝ (Fin 2)) n := Polygon.unitRegular n 0 0
  let σinv : Fin n ≃ Fin n := σ.symm
  have hq_eq : ∀ i : Fin n, q i = τ (U (σinv i)) := fun i ↦ by
    have h := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) n ↦ p (σinv i)) hmap
    simpa [U, σinv, Polygon.map_apply] using h
  have hfin_ne : ∀ i : Fin n, finRotate n i ≠ i := fun i heq ↦ by
    have := congrArg Fin.val heq
    rw [Fin.coe_finRotate_eq_ite] at this
    split_ifs at this <;> omega
  have hfin2_ne : ∀ i : Fin n, (finRotate n)^[2] i ≠ i := fun i heq ↦ by
    have := congrArg Fin.val heq
    rw [finRotate_iterate_val_eq_mod] at this
    rcases lt_or_ge (i.val + 2) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at this; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at this; omega
  have hadj : ∀ i : Fin n,
      σinv (finRotate n i) = finRotate n (σinv i) ∨
        σinv (finRotate n i) = (finRotate n).symm (σinv i) := fun i ↦ by
    have hed : dist (U (σinv i)) (U (σinv (finRotate n i))) ≤ 1 := by
      rw [← hτ.dist_eq, ← hq_eq i, ← hq_eq (finRotate n i), ← Polygon.edgeLength_def]
      exact isUnitBoundedEdges_iff.mp hq i
    exact dist_unitRegular_le_one_iff_adj hn (σinv.injective.ne (hfin_ne i).symm) hed
  have hprop_fwd : ∀ i : Fin n, σinv (finRotate n i) = finRotate n (σinv i) →
      σinv (finRotate n (finRotate n i)) = finRotate n (σinv (finRotate n i)) := fun i hi ↦ by
    rcases hadj (finRotate n i) with h1 | h2
    · exact h1
    · exfalso; rw [hi, Equiv.symm_apply_apply] at h2; exact hfin2_ne i (σinv.injective h2)
  have hprop_bwd : ∀ i : Fin n, σinv (finRotate n i) = (finRotate n).symm (σinv i) →
      σinv (finRotate n (finRotate n i)) = (finRotate n).symm (σinv (finRotate n i)) :=
    fun i hi ↦ by
      rcases hadj (finRotate n i) with h1 | h2
      · exfalso; rw [hi, Equiv.apply_symm_apply] at h1; exact hfin2_ne i (σinv.injective h1)
      · exact h2
  let i0 : Fin n := ⟨0, by omega⟩
  let s : ℕ := (σinv i0).val
  have hs_lt : s < n := (σinv i0).isLt
  let θ : ℝ := 2 * Real.pi * s / n
  let L_rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := rotVec θ
      map_add' := fun x y ↦ by
        simp only [rotVec_def, rot90_def, PiLp.add_apply]
        ext c; fin_cases c <;> simp [EuclideanSpace.basisFun_apply] <;> ring
      map_smul' := fun r x ↦ by
        simp only [rotVec_def, rot90_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ext c; fin_cases c <;> simp [EuclideanSpace.basisFun_apply] <;> ring }
  let rotAff : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := L_rot.toAffineMap
  have hrotAff_iso : Isometry rotAff := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖L_rot x - L_rot y‖ = ‖x - y‖
    rw [← L_rot.map_sub]
    exact rotVec_norm θ (x - y)
  have hrotAff_U : ∀ j : Fin n, rotAff (U j) = U ((finRotate n)^[s] j) := fun j ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hq_div : ((finRotate n)^[s] j : ℝ) = (j : ℝ) + s - ((j.val + s) / n : ℕ) * (n : ℝ) := by
      have hnat : ((j.val + s) / n) * n + ((finRotate n)^[s] j : ℕ) = j.val + s := by
        rw [finRotate_iterate_val_eq_mod, Nat.div_add_mod']
      have hr : (((j.val + s) / n : ℕ) : ℝ) * n + ((finRotate n)^[s] j : ℕ) = (j : ℝ) + s := by
        exact_mod_cast hnat
      linarith
    set qn : ℕ := (j.val + s) / n
    have hang : 2 * Real.pi * j.val / n + θ =
        2 * Real.pi * ((finRotate n)^[s] j : ℕ) / n + (qn : ℤ) * (2 * Real.pi) := by
      dsimp only [θ]
      rw [hq_div]
      push_cast
      field_simp [hn_pos.ne']
      ring
    have hcos : Real.cos (2 * Real.pi * j.val / n + θ) =
        Real.cos (2 * Real.pi * ((finRotate n)^[s] j : ℕ) / n) := by
      rw [hang, Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin (2 * Real.pi * j.val / n + θ) =
        Real.sin (2 * Real.pi * ((finRotate n)^[s] j : ℕ) / n) := by
      rw [hang, Real.sin_add_int_mul_two_pi]
    have hrot_eq : rotAff (U j) = rotVec θ (U j) := rfl
    have hrot90_0 : rot90 (U j) 0 = -(U j 1) := by
      rw [rot90_def]; simp [EuclideanSpace.basisFun_apply]
    have hrot90_1 : rot90 (U j) 1 = U j 0 := by
      rw [rot90_def]; simp [EuclideanSpace.basisFun_apply]
    have hU0 : ∀ k : Fin n,
        U k 0 = Polygon.unitRegularRadius n * Real.cos (2 * Real.pi * k.val / n) := fun k ↦ by
      simp [U, Polygon.unitRegular_def, Polygon.regular_apply]
    have hU1 : ∀ k : Fin n,
        U k 1 = Polygon.unitRegularRadius n * Real.sin (2 * Real.pi * k.val / n) := fun k ↦ by
      simp [U, Polygon.unitRegular_def, Polygon.regular_apply]
    ext c; fin_cases c
    · change (rotAff (U j)) 0 = U ((finRotate n)^[s] j) 0
      rw [hrot_eq, rotVec_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, hrot90_0, hU0 j, hU1 j, hU0 ((finRotate n)^[s] j), ← hcos, Real.cos_add]
      ring
    · change (rotAff (U j)) 1 = U ((finRotate n)^[s] j) 1
      rw [hrot_eq, rotVec_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, hrot90_1, hU0 j, hU1 j, hU1 ((finRotate n)^[s] j), ← hsin, Real.sin_add]
      ring
  have hpi0 : (finRotate n)^[s] i0 = σinv i0 := by
    ext; rw [finRotate_iterate_val_eq_mod]
    have hmod : s % n = s := Nat.mod_eq_of_lt hs_lt
    simpa [i0, s] using hmod
  have hψ : ∃ ψ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Isometry ψ ∧ ∀ j : Fin n, U (σinv j) = ψ (U j) := by
    rcases hadj i0 with h0 | h0
    · have hfwd_all : ∀ k : ℕ, σinv ((finRotate n)^[k] i0) = (finRotate n)^[k] (σinv i0) :=
        fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
            clear ih
            induction k with
            | zero => exact h0
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              exact hprop_fwd ((finRotate n)^[m] i0) ihm
      refine ⟨rotAff, hrotAff_iso, fun j ↦ ?_⟩
      have hj_rot : (finRotate n)^[j.val] i0 = j := by
        ext; rw [finRotate_iterate_val_eq_mod]; simp [i0, Nat.mod_eq_of_lt j.isLt]
      have hcomm : (finRotate n)^[j.val] ((finRotate n)^[s] i0) = (finRotate n)^[s] j := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hj_rot]
      conv_rhs => rw [hrotAff_U j, ← hcomm, hpi0, ← hfwd_all j.val, hj_rot]
    · have hbwd_all : ∀ k : ℕ, σinv ((finRotate n)^[k] i0) = (finRotate n).symm^[k] (σinv i0) :=
        fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
            clear ih
            induction k with
            | zero => exact h0
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              exact hprop_bwd ((finRotate n)^[m] i0) ihm
      let L_refl : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun v ↦
            v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 -
              v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1
          map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
          map_smul' := fun r x ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul] }
      let reflY : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := L_refl.toAffineMap
      have hreflY_iso : Isometry reflY := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hsub : reflY x - reflY y = L_refl (x - y) := (L_refl.map_sub x y).symm
        rw [hsub, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [L_refl, EuclideanSpace.basisFun_apply]
        ring
      have hreflY_U : ∀ j : Fin n, reflY (U j) = U (-j) := fun j ↦ by
        have hcos_neg : Real.cos (2 * Real.pi * ((-j : Fin n) : ℕ) / n) =
            Real.cos (2 * Real.pi * j / n) := by
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hval : ((-j : Fin n) : ℕ) = n - (j : ℕ) := by rw [Fin.val_neg]; simp [hj0]
            rw [hval, Nat.cast_sub j.isLt.le,
              show 2 * Real.pi * ((n : ℝ) - j) / n = 2 * Real.pi - 2 * Real.pi * j / n by
                field_simp [hn0],
              Real.cos_two_pi_sub]
        have hsin_neg : Real.sin (2 * Real.pi * ((-j : Fin n) : ℕ) / n) =
            -Real.sin (2 * Real.pi * j / n) := by
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hval : ((-j : Fin n) : ℕ) = n - (j : ℕ) := by rw [Fin.val_neg]; simp [hj0]
            rw [hval, Nat.cast_sub j.isLt.le,
              show 2 * Real.pi * ((n : ℝ) - j) / n = 2 * Real.pi - 2 * Real.pi * j / n by
                field_simp [hn0],
              Real.sin_two_pi_sub]
        ext c; fin_cases c
        · simp [reflY, L_refl, U, Polygon.unitRegular_def, Polygon.regular_apply,
            EuclideanSpace.basisFun_apply, hcos_neg]
        · simp [reflY, L_refl, U, Polygon.unitRegular_def, Polygon.regular_apply,
            EuclideanSpace.basisFun_apply, hsin_neg]
      have hneg_rot : ∀ j : Fin n, (finRotate n).symm^[j.val] ((finRotate n)^[s] i0) =
          (finRotate n)^[s] (-j) := fun j ↦ by
        have hstep_symm : ∀ k : ℕ, (finRotate n).symm^[k] ((finRotate n)^[s] i0) =
            (finRotate n)^[s] ((finRotate n).symm^[k] i0) := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, finRotate_iterate_symm_comm,
              ← Function.iterate_succ_apply' (finRotate n).symm]
        rw [hstep_symm j.val, finRotate_symm_iterate_zero (by omega) j.isLt, Fin.eta]
      refine ⟨rotAff.comp reflY, hrotAff_iso.comp hreflY_iso, fun j ↦ ?_⟩
      have hj_rot : (finRotate n)^[j.val] i0 = j := by
        ext; rw [finRotate_iterate_val_eq_mod]; simp [i0, Nat.mod_eq_of_lt j.isLt]
      conv_rhs =>
        rw [AffineMap.comp_apply, hreflY_U j, hrotAff_U (-j), ← hneg_rot j, hpi0,
          ← hbwd_all j.val, hj_rot]
  obtain ⟨ψ, hψ_iso, hψ_eq⟩ := hψ
  have hq_map : q = U.map (τ.comp ψ) := Polygon.ext fun i ↦ by
    rw [Polygon.map_apply, AffineMap.comp_apply, ← hψ_eq i, hq_eq i]
  refine ⟨?_, ?_, ?_⟩
  · rw [hq_map]
    exact isPlanarConvexPolygon_map_isometry (hτ.comp hψ_iso) (isPlanarConvexPolygon_unitRegular hn)
  · rw [hq_map]
    exact isUnitEdges_map_isometry (hτ.comp hψ_iso)
      (isUnitEdges_iff.mpr (Polygon.edgeLength_unitRegular (by omega) 0 0))
  · exact isCongruentToRegular_iff.mpr ⟨τ.comp ψ, hτ.comp hψ_iso, hq_map⟩

/-- Spatial (`ℝ³`) regular `n`-gon cycle lifting (`3 ≤ n`): if `⟨poly ∘ σ⟩` is congruent to the
regular `n`-gon and `poly` has unit-bounded edges, then `poly` itself is a convex space `n`-gon
with all edges of length `1` and congruent to the regular `n`-gon. -/
theorem space_regular_lift_of_unitEdges {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hpoly : IsUnitBoundedEdges poly)
    {σ : Fin n ≃ Fin n}
    (hreg : IsCongruentToRegular (⟨poly ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 3)) n)) :
    IsConvexSpacePolygon poly ∧ IsUnitEdges poly ∧ IsCongruentToRegular poly := by
  rw [isCongruentToRegular_iff] at hreg
  obtain ⟨τ, hτ, hmap⟩ := hreg
  let q : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨fun i ↦ Polygon.unitRegular n 0 0 (σ.symm i)⟩
  have hpoly_eq : poly = q.map τ := Polygon.ext fun i ↦ by
    have h := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 3)) n ↦ p (σ.symm i)) hmap
    simpa [q, Polygon.map_apply] using h
  have hq_bdd : IsUnitBoundedEdges q := isUnitBoundedEdges_iff.mpr fun i ↦ by
    have hi := isUnitBoundedEdges_iff.mp hpoly i
    rwa [hpoly_eq, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, hτ.dist_eq,
      ← Polygon.edgeLength_def] at hi
  have hq_reg : IsCongruentToRegular (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) :=
    isCongruentToRegular_iff.mpr ⟨AffineMap.id ℝ _, isometry_id, Polygon.ext fun i ↦ by simp [q]⟩
  obtain ⟨hq_conv, hq_unit, hq_congr⟩ := regular_lift_of_unitEdges hn hq_bdd hq_reg
  obtain ⟨ϕ, hϕ, hq_phi⟩ := isCongruentToRegular_iff.mp hq_congr
  refine ⟨isConvexSpacePolygon_iff.mpr ⟨τ, q, hτ, hq_conv, hpoly_eq⟩,
    hpoly_eq ▸ isUnitEdges_map_isometry hτ hq_unit,
    isCongruentToRegular_iff.mpr ⟨τ.comp ϕ, hτ.comp hϕ, ?_⟩⟩
  rw [hpoly_eq, hq_phi]
  exact Polygon.ext fun i ↦ by simp [Polygon.map_apply]

end RegularLifting

end Papers.arxiv_2306_10488
