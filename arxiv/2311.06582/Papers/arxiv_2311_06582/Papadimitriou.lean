module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Papadimitriou's Small Integer Solution Lemma (`main.tex:670-672`)

This module establishes Papadimitriou's small integer solution bound (Appendix C, Lemma at
`main.tex:670-672` of Rodrigo Raya, *Combinatory Array Logic with Sums*, `arXiv:2311.06582`)
together with the conformal kernel decomposition and rational Carathéodory thinning lemmas reused
by `IntegerBounds.lean` for Pottier's Hilbert-basis bound.

## Main results

* `Papers.arxiv_2311_06582.papadimitriou_small_solution`: an `m × n` integer system `A x = b`
  with entries in `[-a, a]` has a solution in `ℕ^n` iff it has one in `[0, M]^n` with
  `M = n * (m * a) ^ (2 * m + 1)`.
* `Papers.arxiv_2311_06582.conformal_kernel_decomp`: conformal decomposition of rational kernel
  vectors into bounded sign-compatible integer kernel vectors.
* `Papers.arxiv_2311_06582.caratheodory_subspace`: rational Carathéodory thinning in a subspace.

## References

* C. H. Papadimitriou, *On the complexity of integer programming*, J. ACM 28(4), 1981, p. 767.
-/

namespace Papers.arxiv_2311_06582

public section

open Finset Matrix

/-! ### Determinant and Cramer bounds -/

private lemma int_map_det {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) := by
  change ((Int.castRingHom ℚ).mapMatrix M).det = (Int.castRingHom ℚ) M.det
  exact (RingHom.map_det (Int.castRingHom ℚ) M).symm

private lemma int_map_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℤ) (v : n → ℤ) (i : m) :
    (M.map (Int.cast : ℤ → ℚ) *ᵥ fun j => (v j : ℚ)) i = ((M *ᵥ v) i : ℚ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma cramer_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℚ) (x : n → ℚ) : M.cramer (M *ᵥ x) = M.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma factorial_mul_pow_le_mul_pow {r m a : ℕ} (hrm : r ≤ m) (ha : 1 ≤ a) :
    r.factorial * a ^ r ≤ (m * a) ^ m := by
  have hfac : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
  have h1 : r.factorial * a ^ r ≤ (r * a) ^ r := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hfac
  have h2 : (r * a) ^ r ≤ (m * a) ^ r :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right a hrm) r
  have h3 : (m * a) ^ r ≤ (m * a) ^ m := by
    rcases eq_or_ne m 0 with rfl | hm
    · have hr0 : r = 0 := Nat.le_zero.mp hrm
      simp [hr0]
    · exact Nat.pow_le_pow_right (Nat.mul_pos (Nat.pos_of_ne_zero hm) ha) hrm
  exact h1.trans (h2.trans h3)

private lemma abs_det_le_mul_pow {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℤ} {m a : ℕ} (hcard : Fintype.card α ≤ m) (ha : 1 ≤ a)
    (hM : ∀ i j, |M i j| ≤ (a : ℤ)) :
    |M.det| ≤ ((m * a) ^ m : ℕ) := by
  have hdet : |M.det| ≤ ((Fintype.card α).factorial * a ^ Fintype.card α : ℕ) := by
    simpa using Matrix.det_le (abv := AbsoluteValue.abs) hM
  exact hdet.trans (Int.ofNat_le.mpr (factorial_mul_pow_le_mul_pow hcard ha))

/-- Given an injective `r`-column rational matrix `M : Matrix (Fin m) S ℚ`, there exists a subset
of `r` rows `R ⊆ Fin m` such that the square submatrix `M.submatrix R id` is invertible. -/
private lemma exists_row_subset_det_ne_zero {m : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (M : Matrix (Fin m) S ℚ) (hinj : Function.Injective M.mulVecLin) :
    ∃ (R : Finset (Fin m)) (e : S ≃ R), (M.submatrix (fun s : S => (e s).1) id).det ≠ 0 := by
  have hspan : Submodule.span ℚ (Set.range M) = ⊤ := by
    have hsurj : Function.Surjective M.transpose.mulVecLin := by
      have hker : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      have hrank : Module.finrank ℚ (LinearMap.range M.mulVecLin) = Fintype.card S := by
        have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at h
        exact h
      have hrankT : M.transpose.rank = Fintype.card S := by
        rw [Matrix.rank_transpose]
        simpa [Matrix.rank] using hrank
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq <| by
        simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using hrankT
    rw [eq_top_iff]
    intro v _
    obtain ⟨w, hw⟩ := hsurj v
    have hv : v = ∑ i : Fin m, w i • M i := by
      ext j
      have h := congrFun hw j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct] at h
      rw [← h]
      simp [Finset.sum_apply, Pi.smul_apply, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, ht_sub, ht_basis⟩ := exists_linearIndependent ℚ (Set.range M)
  have ht_span : Submodule.span ℚ t = ⊤ := by
    rw [← hspan]
    exact le_antisymm (Submodule.span_mono ht_sub) (by rw [ht_basis.1])
  let : Fintype t := Set.Finite.fintype (Set.finite_range M |>.subset ht_sub)
  let b : Module.Basis t ℚ (S → ℚ) :=
    Module.Basis.mk ht_basis.2 (by rw [Subtype.range_coe, ht_span])
  have hcard_t : Fintype.card t = Fintype.card S := by
    have h := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact h.symm
  have hchoose : ∀ x : t, ∃ i : Fin m, M i = x.1 := fun x => ht_sub x.2
  let f : t → Fin m := fun x => (hchoose x).choose
  have hf_eq : ∀ x : t, M (f x) = x.1 := fun x => (hchoose x).choose_spec
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [← hf_eq x, ← hf_eq y, hxy]
  let R : Finset (Fin m) := Finset.univ.image f
  have hcard_R : R.card = Fintype.card S := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard_t]
  let e : S ≃ R := Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcard_R.symm)
  refine ⟨R, e, ?_⟩
  let g : t ≃ R := Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image_of_mem f (mem_univ x)⟩)
    ⟨fun x y h => hf_inj (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨x, rfl⟩⟩
  have hli : LinearIndependent ℚ (fun s : S => M (e s).1) := by
    have hcomp : (fun s : S => M (e s).1) = (fun x : t => x.1) ∘ (e.trans g.symm) := by
      funext s
      simp only [Function.comp_apply, Equiv.trans_apply]
      have hg : f (g.symm (e s)) = (e s).1 := congrArg Subtype.val (g.apply_symm_apply (e s))
      rw [← hf_eq, hg]
    rw [hcomp]
    exact ht_basis.2.comp _ (Equiv.injective _)
  intro hdet0
  have hnot : ¬ LinearIndependent ℚ (M.submatrix (fun s : S => (e s).1) id).row := by
    rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  exact hnot hli

/-- Cramer bound for a rational basic feasible solution of `A *ᵥ y = b`: if `y ≥ 0` solves
`A_ℚ *ᵥ y = b_ℚ` and `A_ℚ` is injective on `supp(y)`, then there exist a positive integer `Δ`
and nonnegative integers `p` bounded by `(m * a) ^ m` such that `y = p / Δ`. -/
private lemma basic_solution_cramer_bound {m n a : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (ha : 1 ≤ a) (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hb : ∀ i, |b i| ≤ (a : ℤ))
    {y : Fin n → ℚ} (hy : 0 ≤ y)
    (hAy : A.map (Int.cast : ℤ → ℚ) *ᵥ y = fun i => (b i : ℚ))
    (hmin : ∀ w : Fin n → ℚ, (∀ j, y j = 0 → w j = 0) →
      A.map (Int.cast : ℤ → ℚ) *ᵥ w = 0 → w = 0) :
    ∃ (Δ : ℕ) (p : Fin n → ℕ), 0 < Δ ∧ Δ ≤ (m * a) ^ m ∧
      (∀ j, p j ≤ (m * a) ^ m) ∧ ∀ j, y j = (p j : ℚ) / (Δ : ℚ) := by
  classical
  let S := {j : Fin n // y j ≠ 0}
  let AS : Matrix (Fin m) S ℤ := A.submatrix id Subtype.val
  have hinj : Function.Injective (AS.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro wS hwS
    let w : Fin n → ℚ := fun j => if hj : y j ≠ 0 then wS ⟨j, hj⟩ else 0
    have hw_supp : ∀ j, y j = 0 → w j = 0 := fun j hj => by simp [w, hj]
    have hAw : A.map (Int.cast : ℤ → ℚ) *ᵥ w = 0 := by
      ext i
      have hi : ∑ j : S, ((A i j.1 : ℤ) : ℚ) * wS j = 0 := by
        simpa [AS, Matrix.mulVec, dotProduct] using congrFun hwS i
      change ∑ j : Fin n, ((A i j : ℤ) : ℚ) * w j = 0
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => y j ≠ 0)]
      have h0 : ∑ j : {j : Fin n // ¬y j ≠ 0}, ((A i j.1 : ℤ) : ℚ) * w j.1 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [w, j.2]
      rw [h0, add_zero]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hi
      simp [w, j.2]
    have hw0 := hmin w hw_supp hAw
    ext j
    simpa [w, j.2] using congrFun hw0 j.1
  obtain ⟨R, e, hdetQ⟩ := exists_row_subset_det_ne_zero (AS.map (Int.cast : ℤ → ℚ)) hinj
  let B : Matrix S S ℤ := fun s t => A (e s).1 t.1
  have hBQ : B.map (Int.cast : ℤ → ℚ) =
      (AS.map (Int.cast : ℤ → ℚ)).submatrix (fun s : S => (e s).1) id := rfl
  have hBdet_ne : B.det ≠ 0 := by
    intro h0
    apply hdetQ
    rw [← hBQ, int_map_det, h0, Int.cast_zero]
  have hBy : B.map (Int.cast : ℤ → ℚ) *ᵥ (fun s : S => y s.1) =
      fun s : S => (b (e s).1 : ℚ) := by
    ext s
    have hi := congrFun hAy (e s).1
    change ∑ t : S, ((A (e s).1 t.1 : ℤ) : ℚ) * y t.1 = (b (e s).1 : ℚ)
    rw [← hi]
    change ∑ t : S, ((A (e s).1 t.1 : ℤ) : ℚ) * y t.1 =
      ∑ j : Fin n, ((A (e s).1 j : ℤ) : ℚ) * y j
    symm
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => y j ≠ 0)]
    have h0 : ∑ j : {j : Fin n // ¬y j ≠ 0}, ((A (e s).1 j.1 : ℤ) : ℚ) * y j.1 = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hy0 : y j.1 = 0 := by simpa using j.2
        simp [hy0]
    rw [h0, add_zero]
  have hcardS : Fintype.card S ≤ m := by
    calc Fintype.card S = Fintype.card R := Fintype.card_congr e
      _ = R.card := Fintype.card_coe R
      _ ≤ Fintype.card (Fin m) := Finset.card_le_univ R
      _ = m := Fintype.card_fin m
  have hdet_bd : |B.det| ≤ ((m * a) ^ m : ℕ) :=
    abs_det_le_mul_pow hcardS ha fun s t => hA (e s).1 t.1
  have hcramer : ∀ s : S,
      ((B.det : ℤ) : ℚ) * y s.1 = ((B.cramer (fun r : S => b (e r).1) s : ℤ) : ℚ) := by
    have h1 := cramer_mulVec (B.map (Int.cast : ℤ → ℚ)) (fun s : S => y s.1)
    rw [hBy] at h1
    intro s
    have hs := congrFun h1 s
    have hcast_cr : (B.map (Int.cast : ℤ → ℚ)).cramer (fun r : S => (b (e r).1 : ℚ)) s =
        ((B.cramer (fun r : S => b (e r).1) s : ℤ) : ℚ) := by
      simp only [Matrix.cramer_apply]
      have hupd : (B.map (Int.cast : ℤ → ℚ)).updateCol s (fun r : S => (b (e r).1 : ℚ)) =
          (B.updateCol s (fun r : S => b (e r).1)).map (Int.cast : ℤ → ℚ) := by
        ext r t
        by_cases ht : t = s <;> simp [ht]
      rw [hupd, int_map_det]
    rw [Pi.smul_apply, smul_eq_mul, int_map_det, hcast_cr] at hs
    exact hs.symm
  let Δ : ℕ := B.det.natAbs
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hBdet_ne
  have hΔ_le : Δ ≤ (m * a) ^ m := by
    rw [Int.abs_eq_natAbs] at hdet_bd
    exact_mod_cast hdet_bd
  let p : Fin n → ℕ := fun j =>
    if hj : y j ≠ 0 then (B.cramer (fun r : S => b (e r).1) ⟨j, hj⟩).natAbs else 0
  refine ⟨Δ, p, hΔ_pos, hΔ_le, ?_, ?_⟩
  · intro j
    by_cases hj : y j ≠ 0
    · have hpj : p j = (B.cramer (fun r : S => b (e r).1) ⟨j, hj⟩).natAbs := by simp [p, hj]
      rw [hpj]
      have hcr_bd : |B.cramer (fun r : S => b (e r).1) ⟨j, hj⟩| ≤ ((m * a) ^ m : ℕ) := by
        rw [Matrix.cramer_apply]
        apply abs_det_le_mul_pow hcardS ha
        intro r t
        by_cases ht : t = ⟨j, hj⟩
        · subst ht; simpa using hb (e r).1
        · simpa [ht] using hA (e r).1 t.1
      rw [Int.abs_eq_natAbs] at hcr_bd
      exact_mod_cast hcr_bd
    · have hpj : p j = 0 := by simp [p, hj]
      rw [hpj]
      exact Nat.zero_le _
  · intro j
    by_cases hj : y j ≠ 0
    · have hpj : p j = (B.cramer (fun r : S => b (e r).1) ⟨j, hj⟩).natAbs := by simp [p, hj]
      rw [hpj]
      have hcr := hcramer ⟨j, hj⟩
      have hne0 : ((B.det : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hBdet_ne
      have hy_eq : y j = ((B.cramer (fun r : S => b (e r).1) ⟨j, hj⟩ : ℤ) : ℚ) / (B.det : ℚ) :=
        eq_div_of_mul_eq hne0 (by rw [mul_comm]; exact hcr)
      have hnonneg : 0 ≤ y j := hy j
      have habs : |y j| = ((B.cramer (fun r : S => b (e r).1) ⟨j, hj⟩).natAbs : ℚ) / (Δ : ℚ) := by
        rw [hy_eq, abs_div, ← Int.cast_abs, ← Int.cast_abs,
          Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast]
      rw [abs_of_nonneg hnonneg] at habs
      exact habs
    · have hy0 : y j = 0 := not_not.mp hj
      simp [p, hy0]

/-- Minimal-support kernel vector bound: if `v ≠ 0` lies in `ker(A_ℚ)` and every kernel vector
supported in `supp(v)` is a scalar multiple of `v`, then there exists a nonzero integer vector
`c ∈ ker(A)` that is a positive rational multiple of `v` and satisfies `|c j| ≤ (m * a) ^ m`. -/
private lemma minimal_support_kernel_int_bound {m n a : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (ha : 1 ≤ a) (hA : ∀ i j, |A i j| ≤ (a : ℤ))
    {v : Fin n → ℚ} (hv0 : v ≠ 0) (hAv : A.map (Int.cast : ℤ → ℚ) *ᵥ v = 0)
    (hmin : ∀ u : Fin n → ℚ, (∀ j, v j = 0 → u j = 0) →
      A.map (Int.cast : ℤ → ℚ) *ᵥ u = 0 → ∃ α : ℚ, u = α • v) :
    ∃ (c : Fin n → ℤ) (μ : ℚ), 0 < μ ∧ c ≠ 0 ∧ A *ᵥ c = 0 ∧
      (∀ j, (c j : ℚ) = μ * v j) ∧ ∀ j, |c j| ≤ ((m * a) ^ m : ℕ) := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
  simp only [Pi.zero_apply] at hj₀
  let S' := {j : Fin n // v j ≠ 0 ∧ j ≠ j₀}
  let AS' : Matrix (Fin m) S' ℤ := A.submatrix id Subtype.val
  have hinj : Function.Injective (AS'.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro uS huS
    let u : Fin n → ℚ := fun j => if hj : v j ≠ 0 ∧ j ≠ j₀ then uS ⟨j, hj⟩ else 0
    have hu_supp : ∀ j, v j = 0 → u j = 0 := fun j hj => by simp [u, hj]
    have hAu : A.map (Int.cast : ℤ → ℚ) *ᵥ u = 0 := by
      ext i
      have hi : ∑ j : S', ((A i j.1 : ℤ) : ℚ) * uS j = 0 := by
        simpa [AS', Matrix.mulVec, dotProduct] using congrFun huS i
      change ∑ j : Fin n, ((A i j : ℤ) : ℚ) * u j = 0
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => v j ≠ 0 ∧ j ≠ j₀)]
      have h0 : ∑ j : {j : Fin n // ¬(v j ≠ 0 ∧ j ≠ j₀)}, ((A i j.1 : ℤ) : ℚ) * u j.1 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [u, j.2]
      rw [h0, add_zero]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hi
      simp [u, j.2]
    obtain ⟨α, hα⟩ := hmin u hu_supp hAu
    have hα0 : α = 0 := by
      have h0 := congrFun hα j₀
      have hu0 : u j₀ = 0 := by simp [u]
      rw [hu0, Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hj₀
    ext j
    have h1 := congrFun hα j.1
    simpa [u, j.2, hα0] using h1
  obtain ⟨R, e, hdetQ⟩ := exists_row_subset_det_ne_zero (AS'.map (Int.cast : ℤ → ℚ)) hinj
  let B : Matrix S' S' ℤ := fun s t => A (e s).1 t.1
  have hBQ : B.map (Int.cast : ℤ → ℚ) =
      (AS'.map (Int.cast : ℤ → ℚ)).submatrix (fun s : S' => (e s).1) id := rfl
  have hBdet_ne : B.det ≠ 0 := by
    intro h0
    apply hdetQ
    rw [← hBQ, int_map_det, h0, Int.cast_zero]
  have hBv : B.map (Int.cast : ℤ → ℚ) *ᵥ (fun s : S' => v s.1) =
      fun s : S' => -(((A (e s).1 j₀ : ℤ) : ℚ) * v j₀) := by
    ext s
    have hi := congrFun hAv (e s).1
    change ∑ t : S', ((A (e s).1 t.1 : ℤ) : ℚ) * v t.1 = -(((A (e s).1 j₀ : ℤ) : ℚ) * v j₀)
    have hsplit : ∑ j : Fin n, ((A (e s).1 j : ℤ) : ℚ) * v j =
        ((A (e s).1 j₀ : ℤ) : ℚ) * v j₀ + ∑ t : S', ((A (e s).1 t.1 : ℤ) : ℚ) * v t.1 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => v j ≠ 0 ∧ j ≠ j₀)]
      rw [add_comm]
      congr 1
      have hsub : ∑ j : {j : Fin n // ¬(v j ≠ 0 ∧ j ≠ j₀)}, ((A (e s).1 j.1 : ℤ) : ℚ) * v j.1 =
          ((A (e s).1 j₀ : ℤ) : ℚ) * v j₀ := by
        rw [Finset.sum_eq_single ⟨j₀, by simp⟩]
        · intro j _ hne
          have hnj : j.1 ≠ j₀ := fun h => hne (Subtype.ext h)
          have hvj : v j.1 = 0 := by
            by_contra hnv
            exact j.2 ⟨hnv, hnj⟩
          simp [hvj]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hsub
    change ∑ j : Fin n, ((A (e s).1 j : ℤ) : ℚ) * v j = 0 at hi
    linarith
  have hcardS' : Fintype.card S' ≤ m := by
    calc Fintype.card S' = Fintype.card R := Fintype.card_congr e
      _ = R.card := Fintype.card_coe R
      _ ≤ Fintype.card (Fin m) := Finset.card_le_univ R
      _ = m := Fintype.card_fin m
  let col0 : S' → ℤ := fun s => A (e s).1 j₀
  let c0 : Fin n → ℤ := fun j =>
    if j = j₀ then B.det
    else if hj : v j ≠ 0 ∧ j ≠ j₀ then -(B.cramer col0 ⟨j, hj⟩)
    else 0
  have hc0_eq : ∀ j : Fin n, (c0 j : ℚ) = ((B.det : ℚ) / v j₀) * v j := by
    have hcr : ∀ s : S',
        ((B.det : ℤ) : ℚ) * v s.1 = -(v j₀) * ((B.cramer col0 s : ℤ) : ℚ) := by
      have h1 := cramer_mulVec (B.map (Int.cast : ℤ → ℚ)) (fun s : S' => v s.1)
      rw [hBv] at h1
      intro s
      have hs := congrFun h1 s
      have hcast_cr :
          (B.map (Int.cast : ℤ → ℚ)).cramer
            (fun r : S' => -(((A (e r).1 j₀ : ℤ) : ℚ) * v j₀)) s =
          -(v j₀) * ((B.cramer col0 s : ℤ) : ℚ) := by
        have hsmul : (fun r : S' => -(((A (e r).1 j₀ : ℤ) : ℚ) * v j₀)) =
            (-v j₀) • (fun r : S' => (col0 r : ℚ)) := by
          ext r; simp [col0]; ring
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        simp only [Matrix.cramer_apply]
        have hupd : (B.map (Int.cast : ℤ → ℚ)).updateCol s (fun r : S' => (col0 r : ℚ)) =
            (B.updateCol s col0).map (Int.cast : ℤ → ℚ) := by
          ext r t
          by_cases ht : t = s <;> simp [ht]
        rw [hupd, int_map_det]
      rw [Pi.smul_apply, smul_eq_mul, int_map_det, hcast_cr] at hs
      exact hs.symm
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [c0, ↓reduceIte]
      exact (div_mul_cancel₀ (B.det : ℚ) hj₀).symm
    · by_cases hvj : v j ≠ 0
      · have hpair : v j ≠ 0 ∧ j ≠ j₀ := ⟨hvj, hj⟩
        have hc0j : c0 j = -(B.cramer col0 ⟨j, hpair⟩) := by simp [c0, hj, hvj]
        rw [hc0j, Int.cast_neg]
        have hs := hcr ⟨j, hpair⟩
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linarith
      · have hv0' : v j = 0 := not_not.mp hvj
        simp [c0, hj, hv0']
  have hc0_bd : ∀ j, |c0 j| ≤ ((m * a) ^ m : ℕ) := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simpa [c0] using abs_det_le_mul_pow hcardS' ha fun s t => hA (e s).1 t.1
    · by_cases hvj : v j ≠ 0
      · have hpair : v j ≠ 0 ∧ j ≠ j₀ := ⟨hvj, hj⟩
        have hc0j : c0 j = -(B.cramer col0 ⟨j, hpair⟩) := by simp [c0, hj, hvj]
        rw [hc0j, abs_neg, Matrix.cramer_apply]
        apply abs_det_le_mul_pow hcardS' ha
        intro r t
        by_cases ht : t = ⟨j, hpair⟩
        · subst ht; simpa [col0] using hA (e r).1 j₀
        · simpa [ht] using hA (e r).1 t.1
      · have hc0j : c0 j = 0 := by simp [c0, hj, hvj]
        rw [hc0j, abs_zero]
        exact Nat.cast_nonneg _
  have hc0_ker : A *ᵥ c0 = 0 := by
    ext i
    have hQ : ((A *ᵥ c0) i : ℚ) = 0 := by
      rw [← int_map_mulVec A c0 i]
      have hvec : (fun j => (c0 j : ℚ)) = ((B.det : ℚ) / v j₀) • v := by
        ext j; exact hc0_eq j
      rw [hvec, Matrix.mulVec_smul, hAv, smul_zero, Pi.zero_apply]
    exact_mod_cast hQ
  set α : ℚ := (B.det : ℚ) / v j₀
  have hα_ne : α ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hBdet_ne) hj₀
  rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
  · refine ⟨-c0, -α, neg_pos.mpr hα_neg, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 j₀
      simp [c0, hBdet_ne] at h1
    · simp [Matrix.mulVec_neg, hc0_ker]
    · intro j; simp [hc0_eq j, α]
    · intro j; simpa using hc0_bd j
  · refine ⟨c0, α, hα_pos, ?_, hc0_ker, hc0_eq, hc0_bd⟩
    intro h0
    have h1 := congrFun h0 j₀
    simp [c0, hBdet_ne] at h1

/-- Sign-compatibility of `w` with `d`: every coordinate of `w` has the same sign as `d`
(or is zero), and vanishes wherever `d` vanishes. -/
@[expose] def SignCompat {n : ℕ} (d : Fin n → ℚ) (w : Fin n → ℤ) : Prop :=
  ∀ j, (0 < d j → 0 ≤ w j) ∧ (d j < 0 → w j ≤ 0) ∧ (d j = 0 → w j = 0)

private lemma signCompat_of_pos_mul {n : ℕ} {d : Fin n → ℚ} {w : Fin n → ℤ} {μ : ℚ}
    (hμ : 0 < μ) (h : ∀ j, (w j : ℚ) = μ * d j) : SignCompat d w := by
  intro j
  refine ⟨fun hpos => ?_, fun hneg => ?_, fun hzero => ?_⟩
  · have : (0 : ℚ) ≤ (w j : ℚ) := by rw [h j]; positivity
    exact_mod_cast this
  · have : (w j : ℚ) ≤ 0 := by rw [h j]; nlinarith
    exact_mod_cast this
  · have : (w j : ℚ) = 0 := by rw [h j, hzero, mul_zero]
    exact_mod_cast this

private lemma signCompat_trans {n : ℕ} {d d' : Fin n → ℚ} {w : Fin n → ℤ}
    (h1 : ∀ j, (0 < d j → 0 ≤ d' j) ∧ (d j < 0 → d' j ≤ 0) ∧ (d j = 0 → d' j = 0))
    (h2 : SignCompat d' w) : SignCompat d w := by
  intro j
  obtain ⟨hp1, hn1, hz1⟩ := h1 j
  obtain ⟨hp2, hn2, hz2⟩ := h2 j
  refine ⟨fun hpos => ?_, fun hneg => ?_, fun hzero => hz2 (hz1 hzero)⟩
  · rcases lt_or_eq_of_le (hp1 hpos) with hlt | heq
    · exact hp2 hlt
    · simp [hz2 heq.symm]
  · rcases lt_or_eq_of_le (hn1 hneg) with hlt | heq
    · exact hn2 hlt
    · simp [hz2 heq]

/-- **Conformal kernel decomposition**: every `d ∈ ker(A_ℚ)` is a finite positive rational
combination of sign-compatible nonzero integer kernel vectors of `A` bounded by `(m * a) ^ m`. -/
theorem conformal_kernel_decomp {m n a : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (ha : 1 ≤ a) (hA : ∀ i j, |A i j| ≤ (a : ℤ))
    {d : Fin n → ℚ} (hAd : A.map (Int.cast : ℤ → ℚ) *ᵥ d = 0) :
    ∃ (L : List (ℚ × (Fin n → ℤ))),
      (∀ p ∈ L, 0 < p.1 ∧ p.2 ≠ 0 ∧ A *ᵥ p.2 = 0 ∧ SignCompat d p.2 ∧
        ∀ j, |p.2 j| ≤ ((m * a) ^ m : ℕ)) ∧
      ∀ j, d j = (L.map fun p => p.1 * (p.2 j : ℚ)).sum := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨[], by simp, by simp⟩
  by_cases hmin : ∀ u : Fin n → ℚ, (∀ j, d j = 0 → u j = 0) →
      A.map (Int.cast : ℤ → ℚ) *ᵥ u = 0 → ∃ α : ℚ, u = α • d
  · obtain ⟨c, μ, hμ, hc0, hAc, hc_eq, hc_bd⟩ :=
      minimal_support_kernel_int_bound ha hA hd0 hAd hmin
    refine ⟨[(μ⁻¹, c)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨inv_pos.mpr hμ, hc0, hAc, signCompat_of_pos_mul hμ hc_eq, hc_bd⟩
    · intro j
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hc_eq j, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  · push Not at hmin
    obtain ⟨u0, hu0_supp, hu0_ker, hu0_not_smul⟩ := hmin
    have hex_u : ∃ u : Fin n → ℚ, (∀ j, d j = 0 → u j = 0) ∧
        A.map (Int.cast : ℤ → ℚ) *ᵥ u = 0 ∧
        (∃ j₁, d j₁ ≠ 0 ∧ 0 < u j₁ / d j₁) ∧ (∃ j₂, d j₂ ≠ 0 ∧ u j₂ / d j₂ < 0) := by
      let S : Finset (Fin n) := Finset.univ.filter fun j => d j ≠ 0
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hd0
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      obtain ⟨jmin, hjmin_mem, hjmin⟩ := Finset.exists_min_image S (fun j => u0 j / d j) hSne
      obtain ⟨jmax, hjmax_mem, hjmax⟩ := Finset.exists_max_image S (fun j => u0 j / d j) hSne
      have hmin_lt_max : u0 jmin / d jmin < u0 jmax / d jmax := by
        have hle := hjmin jmax hjmax_mem
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          apply hu0_not_smul (u0 jmin / d jmin)
          ext j
          by_cases hdj : d j = 0
          · simp [hdj, hu0_supp j hdj]
          · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
            have h1 := hjmin j hjS
            have h2 := hjmax j hjS
            have hrat : u0 j / d j = u0 jmin / d jmin := le_antisymm (h2.trans heq.symm.le) h1
            simp only [Pi.smul_apply, smul_eq_mul]
            have hmul := congrArg (· * d j) hrat
            rwa [div_mul_cancel₀ _ hdj] at hmul
      set c := (u0 jmin / d jmin + u0 jmax / d jmax) / 2
      refine ⟨u0 - c • d, ?_, ?_, ?_, ?_⟩
      · intro j hdj; simp [hu0_supp j hdj, hdj]
      · simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hu0_ker, hAd]
      · refine ⟨jmax, (Finset.mem_filter.mp hjmax_mem).2, ?_⟩
        have hdj : d jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
        have hcalc : (u0 jmax - c * d jmax) / d jmax = u0 jmax / d jmax - c := by
          field_simp [hdj]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcalc]
        dsimp only [c]
        linarith
      · refine ⟨jmin, (Finset.mem_filter.mp hjmin_mem).2, ?_⟩
        have hdj : d jmin ≠ 0 := (Finset.mem_filter.mp hjmin_mem).2
        have hcalc : (u0 jmin - c * d jmin) / d jmin = u0 jmin / d jmin - c := by
          field_simp [hdj]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcalc]
        dsimp only [c]
        linarith
    obtain ⟨u, hu_supp, hu_ker, ⟨j1, hj1d, hj1pos⟩, ⟨j2, hj2d, hj2neg⟩⟩ := hex_u
    let Pset : Finset (Fin n) := Finset.univ.filter fun j => d j ≠ 0 ∧ 0 < u j / d j
    let Nset : Finset (Fin n) := Finset.univ.filter fun j => d j ≠ 0 ∧ u j / d j < 0
    have hPne : Pset.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hj1d, hj1pos⟩⟩
    have hNne : Nset.Nonempty := ⟨j2, Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hj2d, hj2neg⟩⟩
    obtain ⟨jp, hjp_mem, hjp⟩ := Finset.exists_min_image Pset (fun j => d j / u j) hPne
    obtain ⟨jn, hjn_mem, hjn⟩ := Finset.exists_min_image Nset (fun j => -(d j / u j)) hNne
    have hjp_d : d jp ≠ 0 := (Finset.mem_filter.mp hjp_mem).2.1
    have hjp_pos : 0 < u jp / d jp := (Finset.mem_filter.mp hjp_mem).2.2
    have hjn_d : d jn ≠ 0 := (Finset.mem_filter.mp hjn_mem).2.1
    have hjn_neg : u jn / d jn < 0 := (Finset.mem_filter.mp hjn_mem).2.2
    set t1 : ℚ := d jp / u jp
    set t2 : ℚ := -(d jn / u jn)
    have ht1_pos : 0 < t1 := by
      have : t1 = (u jp / d jp)⁻¹ := by simp [t1, inv_div]
      rw [this]; exact inv_pos.mpr hjp_pos
    have ht2_pos : 0 < t2 := by
      have : t2 = -(u jn / d jn)⁻¹ := by simp [t2, inv_div]
      rw [this]; exact neg_pos.mpr (inv_lt_zero.mpr hjn_neg)
    set d1 : Fin n → ℚ := d - t1 • u
    set d2 : Fin n → ℚ := d + t2 • u
    have hAd1 : A.map (Int.cast : ℤ → ℚ) *ᵥ d1 = 0 := by
      simp [d1, Matrix.mulVec_sub, Matrix.mulVec_smul, hAd, hu_ker]
    have hAd2 : A.map (Int.cast : ℤ → ℚ) *ᵥ d2 = 0 := by
      simp [d2, Matrix.mulVec_add, Matrix.mulVec_smul, hAd, hu_ker]
    have hd1_sign : ∀ j, (0 < d j → 0 ≤ d1 j) ∧ (d j < 0 → d1 j ≤ 0) ∧ (d j = 0 → d1 j = 0) := by
      intro j
      refine ⟨fun hpos => ?_, fun hneg => ?_, fun hz => by simp [d1, hz, hu_supp j hz]⟩
      · simp only [d1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
        rcases le_or_gt (u j) 0 with hu | hu
        · exact (mul_nonpos_of_nonneg_of_nonpos ht1_pos.le hu).trans hpos.le
        · have hjP : j ∈ Pset := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hpos.ne', div_pos hu hpos⟩
          exact (le_div_iff₀ hu).mp (hjp j hjP)
      · simp only [d1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonpos]
        rcases le_or_gt 0 (u j) with hu | hu
        · exact hneg.le.trans (mul_nonneg ht1_pos.le hu)
        · have hjP : j ∈ Pset := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hneg.ne, div_pos_of_neg_of_neg hu hneg⟩
          have hmul := mul_le_mul_of_nonpos_right (hjp j hjP) hu.le
          rwa [div_mul_cancel₀ _ hu.ne] at hmul
    have hd2_sign : ∀ j, (0 < d j → 0 ≤ d2 j) ∧ (d j < 0 → d2 j ≤ 0) ∧ (d j = 0 → d2 j = 0) := by
      intro j
      refine ⟨fun hpos => ?_, fun hneg => ?_, fun hz => by simp [d2, hz, hu_supp j hz]⟩
      · simp only [d2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_or_gt 0 (u j) with hu | hu
        · linarith [mul_nonneg ht2_pos.le hu]
        · have hjN : j ∈ Nset := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hpos.ne', div_neg_of_neg_of_pos hu hpos⟩
          have hmul := mul_le_mul_of_nonpos_right (hjn j hjN) hu.le
          have hdiv : -(d j / u j) * u j = -d j := by field_simp [hu.ne]
          rw [hdiv] at hmul
          linarith
      · simp only [d2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases le_or_gt (u j) 0 with hu | hu
        · linarith [mul_nonpos_of_nonneg_of_nonpos ht2_pos.le hu]
        · have hjN : j ∈ Nset := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hneg.ne, div_neg_of_pos_of_neg hu hneg⟩
          have hmul := mul_le_mul_of_nonneg_right (hjn j hjN) hu.le
          have hdiv : -(d j / u j) * u j = -d j := by field_simp [hu.ne']
          rw [hdiv] at hmul
          linarith
    have hd1_jp : d1 jp = 0 := by
      have hujp : u jp ≠ 0 := fun h => by simp [h] at hjp_pos
      simp [d1, t1, div_mul_cancel₀ _ hujp]
    have hd2_jn : d2 jn = 0 := by
      have hujn : u jn ≠ 0 := fun h => by simp [h] at hjn_neg
      simp [d2, t2, div_mul_cancel₀ _ hujn]
    have hlt1 : (Finset.univ.filter fun j => d1 j ≠ 0).card <
        (Finset.univ.filter fun j => d j ≠ 0).card :=
      Finset.card_lt_card ⟨fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact mt (hd1_sign j).2.2 hj, fun h => by
        have := h (Finset.mem_filter.mpr ⟨Finset.mem_univ jp, hjp_d⟩)
        simp [hd1_jp] at this⟩
    have hlt2 : (Finset.univ.filter fun j => d2 j ≠ 0).card <
        (Finset.univ.filter fun j => d j ≠ 0).card :=
      Finset.card_lt_card ⟨fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact mt (hd2_sign j).2.2 hj, fun h => by
        have := h (Finset.mem_filter.mpr ⟨Finset.mem_univ jn, hjn_d⟩)
        simp [hd2_jn] at this⟩
    obtain ⟨L1, hL1, hsum1⟩ := conformal_kernel_decomp ha hA hAd1
    obtain ⟨L2, hL2, hsum2⟩ := conformal_kernel_decomp ha hA hAd2
    set w1 : ℚ := t2 / (t1 + t2)
    set w2 : ℚ := t1 / (t1 + t2)
    have hw1_pos : 0 < w1 := div_pos ht2_pos (add_pos ht1_pos ht2_pos)
    have hw2_pos : 0 < w2 := div_pos ht1_pos (add_pos ht1_pos ht2_pos)
    refine ⟨(L1.map fun p => (w1 * p.1, p.2)) ++ (L2.map fun p => (w2 * p.1, p.2)), ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hL1 q hq
        exact ⟨mul_pos hw1_pos hq1, hq2, hq3, signCompat_trans hd1_sign hq4, hq5⟩
      · obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hL2 q hq
        exact ⟨mul_pos hw2_pos hq1, hq2, hq3, signCompat_trans hd2_sign hq4, hq5⟩
    · intro j
      have hcomb : d j = w1 * d1 j + w2 * d2 j := by
        simp only [d1, d2, w1, w2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsum_ne : t1 + t2 ≠ 0 := (add_pos ht1_pos ht2_pos).ne'
        field_simp [hsum_ne]
        ring
      rw [hcomb, hsum1 j, hsum2 j]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, mul_assoc,
        List.sum_map_mul_left]
termination_by (Finset.univ.filter fun j => d j ≠ 0).card
decreasing_by
  · exact hlt1
  · exact hlt2

/-- **Rational Carathéodory thinning** inside a subspace `V` of `ℚ^n`: any positive rational
combination of vectors in `V` can be thinned to a sublist of length at most `finrank ℚ V`. -/
theorem caratheodory_subspace {n : ℕ} {V : Submodule ℚ (Fin n → ℚ)}
    (L : List (ℚ × (Fin n → ℤ)))
    (hpos : ∀ p ∈ L, 0 < p.1)
    (hmem : ∀ p ∈ L, (fun j => (p.2 j : ℚ)) ∈ V) :
    ∃ L' : List (ℚ × (Fin n → ℤ)),
      L'.length ≤ Module.finrank ℚ V ∧
      (∀ p ∈ L', 0 < p.1 ∧ ∃ q ∈ L, p.2 = q.2) ∧
      ∀ j, (L'.map fun p => p.1 * (p.2 j : ℚ)).sum =
        (L.map fun p => p.1 * (p.2 j : ℚ)).sum := by
  classical
  by_cases hlen : L.length ≤ Module.finrank ℚ V
  · exact ⟨L, hlen, fun p hp => ⟨hpos p hp, p, hp, rfl⟩, fun _ => rfl⟩
  push Not at hlen
  let v : Fin L.length → V := fun i => ⟨fun j => ((L[i.1]).2 j : ℚ), hmem _ (List.getElem_mem i.2)⟩
  have hnot_li : ¬ LinearIndependent ℚ v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨g, hg_sum, i0, hi0⟩ := hnot_li
  obtain ⟨c, hc_sum, jpos, hjpos⟩ :
      ∃ c : Fin L.length → ℚ, (∑ i, c i • v i = 0) ∧ ∃ i, 0 < c i := by
    rcases lt_or_gt_of_ne hi0 with hlt | hgt
    · refine ⟨-g, ?_, i0, neg_pos.mpr hlt⟩
      simp [hg_sum]
    · exact ⟨g, hg_sum, i0, hgt⟩
  let Pset : Finset (Fin L.length) := Finset.univ.filter fun i => 0 < c i
  have hPne : Pset.Nonempty := ⟨jpos, Finset.mem_filter.mpr ⟨Finset.mem_univ jpos, hjpos⟩⟩
  obtain ⟨imin, himin_mem, himin⟩ := Finset.exists_min_image Pset (fun i => (L[i.1]).1 / c i) hPne
  have hcmin : 0 < c imin := (Finset.mem_filter.mp himin_mem).2
  set θ : ℚ := (L[imin.1]).1 / c imin
  have hθ_pos : 0 < θ := div_pos (hpos _ (List.getElem_mem imin.2)) hcmin
  let newCoeff : Fin L.length → ℚ := fun i => (L[i.1]).1 - θ * c i
  have hnew_nonneg : ∀ i, 0 ≤ newCoeff i := by
    intro i
    simp only [newCoeff, sub_nonneg]
    rcases le_or_gt (c i) 0 with hci | hci
    · exact (mul_nonpos_of_nonneg_of_nonpos hθ_pos.le hci).trans
        (hpos _ (List.getElem_mem i.2)).le
    · have hiP : i ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      exact (le_div_iff₀ hci).mp (himin i hiP)
  have hnew_imin : newCoeff imin = 0 := by
    simp [newCoeff, θ, div_mul_cancel₀ _ hcmin.ne']
  let L1 : List (ℚ × (Fin n → ℤ)) :=
    (List.finRange L.length).filterMap fun i =>
      if 0 < newCoeff i then some (newCoeff i, (L[i.1]).2) else none
  have hL1_lt : L1.length < L.length := by
    have hfilt : L1.length =
        ((List.finRange L.length).filter fun i => decide (0 < newCoeff i)).length := by
      simp only [L1]
      induction (List.finRange L.length) with
      | nil => simp
      | cons a tl ih =>
        by_cases ha : 0 < newCoeff a <;> simp [ha, ih]
    rw [hfilt]
    have hle := List.length_filter_le (fun i => decide (0 < newCoeff i)) (List.finRange L.length)
    rw [List.length_finRange] at hle
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hall : ∀ i ∈ List.finRange L.length, decide (0 < newCoeff i) = true :=
      List.length_filter_eq_length_iff.mp (by rwa [List.length_finRange])
    have := hall imin (List.mem_finRange imin)
    simp [hnew_imin] at this
  have hL1_pos : ∀ p ∈ L1, 0 < p.1 := by
    intro p hp
    simp only [L1, List.mem_filterMap, List.mem_finRange, true_and] at hp
    obtain ⟨i, hi⟩ := hp
    by_cases hgt : 0 < newCoeff i
    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hi
      rw [← hi]; exact hgt
    · simp [hgt] at hi
  have hL1_mem : ∀ p ∈ L1, (fun j => (p.2 j : ℚ)) ∈ V := by
    intro p hp
    simp only [L1, List.mem_filterMap, List.mem_finRange, true_and] at hp
    obtain ⟨i, hi⟩ := hp
    by_cases hgt : 0 < newCoeff i
    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hi
      have hp2 : p.2 = (L[i.1]).2 := by rw [← hi]
      rw [hp2]
      exact hmem _ (List.getElem_mem i.2)
    · simp [hgt] at hi
  have hL1_sum : ∀ j, (L1.map fun p => p.1 * (p.2 j : ℚ)).sum =
      (L.map fun p => p.1 * (p.2 j : ℚ)).sum := by
    intro j
    have hc_j : ∑ i : Fin L.length, c i * ((L[i.1]).2 j : ℚ) = 0 := by
      have h0 : (∑ i : Fin L.length, c i • v i : V).1 j = 0 := by rw [hc_sum]; rfl
      simpa [v, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hmap_L1 : (L1.map fun p => p.1 * (p.2 j : ℚ)).sum =
        ∑ i : Fin L.length, newCoeff i * ((L[i.1]).2 j : ℚ) := by
      rw [Fin.sum_univ_def]
      have hgen : ∀ l : List (Fin L.length),
          ((l.filterMap fun i =>
            if 0 < newCoeff i then some (newCoeff i, (L[i.1]).2) else none).map
              fun p => p.1 * (p.2 j : ℚ)).sum =
          (l.map fun i => newCoeff i * ((L[i.1]).2 j : ℚ)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          by_cases ha : 0 < newCoeff a
          · simp [ha, ih]
          · have ha0 : newCoeff a = 0 := le_antisymm (not_lt.mp ha) (hnew_nonneg a)
            simp [ha0, ih]
      simpa [L1] using hgen (List.finRange L.length)
    have hmap_L : (L.map fun p => p.1 * (p.2 j : ℚ)).sum =
        ∑ i : Fin L.length, (L[i.1]).1 * ((L[i.1]).2 j : ℚ) := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro k hk _
      simp
    rw [hmap_L1, hmap_L]
    have hdiff : ∑ i : Fin L.length, newCoeff i * ((L[i.1]).2 j : ℚ) =
        (∑ i : Fin L.length, (L[i.1]).1 * ((L[i.1]).2 j : ℚ)) -
        θ * (∑ i : Fin L.length, c i * ((L[i.1]).2 j : ℚ)) := by
      simp only [newCoeff, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hdiff, hc_j, mul_zero, sub_zero]
  obtain ⟨L', hL'_len, hL'_prop, hL'_sum⟩ := caratheodory_subspace (V := V) L1 hL1_pos hL1_mem
  refine ⟨L', hL'_len, ?_, fun j => (hL'_sum j).trans (hL1_sum j)⟩
  intro p hp
  obtain ⟨hp1, q, hq, hpq⟩ := hL'_prop p hp
  simp only [L1, List.mem_filterMap, List.mem_finRange, true_and] at hq
  obtain ⟨i, hi⟩ := hq
  by_cases hgt : 0 < newCoeff i
  · simp only [hgt, ↓reduceIte, Option.some.injEq] at hi
    refine ⟨hp1, L[i.1], List.getElem_mem i.2, ?_⟩
    rw [hpq, ← hi]
  · simp [hgt] at hi
termination_by L.length
decreasing_by exact hL1_lt

private lemma list_sum_abs_of_nonpos {α : Type*} (f : α → ℚ) :
    ∀ l : List α, (∀ r ∈ l, f r ≤ 0) → -(l.map f).sum = (l.map fun r => |f r|).sum
  | [], _ => by simp
  | a :: tl, h => by
    simp only [List.map_cons, List.sum_cons, neg_add]
    rw [abs_of_nonpos (h a (List.mem_cons_self ..)),
      list_sum_abs_of_nonpos f tl (fun r hr => h r (List.mem_cons_of_mem _ hr))]

private lemma list_sum_abs_of_nonneg {α : Type*} (f : α → ℚ) :
    ∀ l : List α, (∀ r ∈ l, 0 ≤ f r) → (l.map f).sum = (l.map fun r => |f r|).sum
  | [], _ => by simp
  | a :: tl, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [abs_of_nonneg (h a (List.mem_cons_self ..)),
      list_sum_abs_of_nonneg f tl (fun r hr => h r (List.mem_cons_of_mem _ hr))]

/-! ### Papadimitriou's Small Integer Solution Lemma (`main.tex:670-672`) -/

/-- **Papadimitriou's Lemma** (`main.tex:670-672`, Papadimitriou 1981, p. 767):
Let `A` be an `m × n` integer matrix and `b` an `m`-vector, both with entries in `[-a, a]`.
Then `A x = b` has a solution in `ℕ^n` if and only if it has a solution in `[0, M]^n` where
`M = n * (m * a) ^ (2 * m + 1)`. -/
theorem papadimitriou_small_solution {m n a : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hA : ∀ i j, -(a : ℤ) ≤ A i j ∧ A i j ≤ a)
    (hb : ∀ i, -(a : ℤ) ≤ b i ∧ b i ≤ a) :
    (∃ x : Fin n → ℕ, A *ᵥ (fun j => (x j : ℤ)) = b) ↔
      ∃ x : Fin n → ℕ, A *ᵥ (fun j => (x j : ℤ)) = b ∧
        ∀ j, x j ≤ n * (m * a) ^ (2 * m + 1) := by
  classical
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hAabs : ∀ i j, |A i j| ≤ (a : ℤ) := fun i j => abs_le.mpr (hA i j)
    have hbabs : ∀ i, |b i| ≤ (a : ℤ) := fun i => abs_le.mpr (hb i)
    by_cases hzero : m = 0 ∨ a = 0 ∨ A = 0
    · refine ⟨0, ?_, fun _ => Nat.zero_le _⟩
      rcases hzero with rfl | rfl | rfl
      · ext i; exact Fin.elim0 i
      · have hA0 : A = 0 := by
          ext i j; have := hAabs i j; simpa using this
        have hb0 : b = 0 := by
          ext i; have := hbabs i; simpa using this
        simp [hA0, hb0]
      · simpa using hx₀
    push Not at hzero
    obtain ⟨hm0, ha0, hA_ne⟩ := hzero
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hAx₀Q : A.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (x₀ j : ℚ)) = fun i => (b i : ℚ) := by
      ext i
      rw [show (fun j => (x₀ j : ℚ)) = fun j => ((x₀ j : ℤ) : ℚ) by rfl,
        int_map_mulVec A (fun j => (x₀ j : ℤ)) i, congrFun hx₀ i]
    obtain ⟨y, hy0, hAy, -, hymin⟩ :=
      Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero (fun j => Nat.cast_nonneg (x₀ j)) hAx₀Q
    obtain ⟨Δ, p, hΔ_pos, hΔ_le, hp_le, hy_eq⟩ :=
      basic_solution_cramer_bound ha1 hAabs hbabs hy0 hAy hymin
    let S : Set (Fin n → ℕ) := {x | A *ᵥ (fun j => (x j : ℤ)) = b}
    have hSne : S.Nonempty := ⟨x₀, hx₀⟩
    let cost (x : Fin n → ℕ) : ℕ := ∑ j : Fin n, ((Δ : ℤ) * x j - p j).natAbs
    let x : Fin n → ℕ := Function.argminOn cost S hSne
    have hxS : x ∈ S := Function.argminOn_mem cost S hSne
    have hxmin : ∀ x' : Fin n → ℕ, A *ᵥ (fun j => (x' j : ℤ)) = b → cost x ≤ cost x' :=
      fun x' hx' => Function.argminOn_le cost S hx'
    let d : Fin n → ℚ := fun j => (x j : ℚ) - y j
    have hAd : A.map (Int.cast : ℤ → ℚ) *ᵥ d = 0 := by
      have hAxQ : A.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (x j : ℚ)) = fun i => (b i : ℚ) := by
        ext i
        rw [show (fun j => (x j : ℚ)) = fun j => ((x j : ℤ) : ℚ) by rfl,
          int_map_mulVec A (fun j => (x j : ℤ)) i, congrFun hxS i]
      change A.map (Int.cast : ℤ → ℚ) *ᵥ ((fun j => (x j : ℚ)) - y) = 0
      rw [Matrix.mulVec_sub, hAxQ, hAy, sub_self]
    obtain ⟨L0, hL0, hL0_sum⟩ := conformal_kernel_decomp ha1 hAabs hAd
    let V := LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin
    have hL0_mem : ∀ q ∈ L0, (fun j => (q.2 j : ℚ)) ∈ V := by
      intro q hq
      change A.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (q.2 j : ℚ)) = 0
      ext i
      simp [int_map_mulVec, (hL0 q hq).2.2.1]
    obtain ⟨L, hL_len, hL_prop, hL_sum⟩ :=
      caratheodory_subspace (V := V) L0 (fun q hq => (hL0 q hq).1) hL0_mem
    have hV_dim : Module.finrank ℚ V ≤ n - 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
      have hpos_rg :
          0 < Module.finrank ℚ (LinearMap.range (A.map (Int.cast : ℤ → ℚ)).mulVecLin) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        have hne : ∃ i j, A i j ≠ 0 := by
          by_contra h
          push Not at h
          exact hA_ne (Matrix.ext h)
        obtain ⟨i, j, hij⟩ := hne
        refine ⟨⟨A.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, ?_⟩
        intro h0
        have hi := congrFun (congrArg Subtype.val h0) i
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, ZeroMemClass.coe_zero,
          Pi.zero_apply, Matrix.col_apply, Matrix.map_apply, Int.cast_eq_zero] at hi
        exact hij hi
      change Module.finrank ℚ (LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin) ≤ n - 1
      omega
    have hL_lt_one : ∀ q ∈ L, q.1 < 1 := by
      intro q hq
      by_contra hge
      push Not at hge
      obtain ⟨hq_pos, q0, hq0_mem, hq_eq⟩ := hL_prop q hq
      obtain ⟨_, hq0_ne, hq0_ker, hq0_sign, _⟩ := hL0 q0 hq0_mem
      rw [← hq_eq] at hq0_ne hq0_ker hq0_sign
      have hcomp_le : ∀ j, |((q.2 j : ℤ) : ℚ)| ≤ |d j| := by
        intro j
        have hdj : d j = (L.map fun r => r.1 * (r.2 j : ℚ)).sum :=
          (hL0_sum j).trans (hL_sum j).symm
        have hsame_sign : ∀ r ∈ L, 0 ≤ (r.1 * (r.2 j : ℚ)) * d j := by
          intro r hr
          obtain ⟨hr_pos, r0, hr0_mem, hr_eq⟩ := hL_prop r hr
          have hr_sign := (hL0 r0 hr0_mem).2.2.2.1 j
          rw [← hr_eq] at hr_sign
          rcases lt_trichotomy (d j) 0 with hdneg | hdzero | hdpos
          · have hle : (r.2 j : ℚ) ≤ 0 := by exact_mod_cast hr_sign.2.1 hdneg
            exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr_pos.le hle)
              hdneg.le
          · simp [hdzero]
          · have hge' : 0 ≤ (r.2 j : ℚ) := by exact_mod_cast hr_sign.1 hdpos
            exact mul_nonneg (mul_nonneg hr_pos.le hge') hdpos.le
        have habs_sum : |d j| = (L.map fun r => |r.1 * (r.2 j : ℚ)|).sum := by
          rcases lt_trichotomy (d j) 0 with hdneg | hdzero | hdpos
          · rw [abs_of_neg hdneg, hdj]
            have hle0 : ∀ r ∈ L, r.1 * (r.2 j : ℚ) ≤ 0 := fun r hr => by
              have := hsame_sign r hr; nlinarith
            exact list_sum_abs_of_nonpos (fun r : ℚ × (Fin n → ℤ) => r.1 * (r.2 j : ℚ)) L hle0
          · have h0 : ∀ r ∈ L, r.1 * (r.2 j : ℚ) = 0 := fun r hr => by
              obtain ⟨_, r0, hr0_mem, hr_eq⟩ := hL_prop r hr
              have hr_sign := (hL0 r0 hr0_mem).2.2.2.1 j
              rw [← hr_eq] at hr_sign
              simp [hr_sign.2.2 hdzero]
            rw [hdzero, abs_zero]
            symm
            exact List.sum_eq_zero fun v hv => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
              simp [h0 r hr]
          · rw [abs_of_pos hdpos, hdj]
            have hge0 : ∀ r ∈ L, 0 ≤ r.1 * (r.2 j : ℚ) := fun r hr => by
              have := hsame_sign r hr; nlinarith
            exact list_sum_abs_of_nonneg (fun r : ℚ × (Fin n → ℤ) => r.1 * (r.2 j : ℚ)) L hge0
        rw [habs_sum]
        have hmem_map : |q.1 * (q.2 j : ℚ)| ∈ L.map fun r => |r.1 * (r.2 j : ℚ)| :=
          List.mem_map_of_mem hq
        have hle_sum : |q.1 * (q.2 j : ℚ)| ≤ (L.map fun r => |r.1 * (r.2 j : ℚ)|).sum :=
          List.single_le_sum (fun v hv => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv; exact abs_nonneg _) _ hmem_map
        calc |(q.2 j : ℚ)| = 1 * |(q.2 j : ℚ)| := (one_mul _).symm
          _ ≤ q.1 * |(q.2 j : ℚ)| := mul_le_mul_of_nonneg_right hge (abs_nonneg _)
          _ = |q.1 * (q.2 j : ℚ)| := by rw [abs_mul, abs_of_pos hq_pos]
          _ ≤ _ := hle_sum
      have hx'_nonneg : ∀ j, 0 ≤ (x j : ℤ) - q.2 j := by
        intro j
        have hs := hq0_sign j
        rcases lt_trichotomy (d j) 0 with hdneg | hdzero | hdpos
        · have : q.2 j ≤ 0 := hs.2.1 hdneg; omega
        · have : q.2 j = 0 := hs.2.2 hdzero; omega
        · have hle := hcomp_le j
          have hqnn : 0 ≤ q.2 j := hs.1 hdpos
          have h1 : (q.2 j : ℚ) ≤ (x j : ℚ) - y j := by
            have := abs_of_nonneg (show (0 : ℚ) ≤ (q.2 j : ℚ) by exact_mod_cast hqnn)
            have h2 := abs_of_pos hdpos
            rw [this, h2] at hle
            exact hle
          have hyj : 0 ≤ y j := hy0 j
          have h2 : (q.2 j : ℚ) ≤ (x j : ℚ) := by linarith
          have h3 : q.2 j ≤ (x j : ℤ) := by exact_mod_cast h2
          omega
      let x' : Fin n → ℕ := fun j => ((x j : ℤ) - q.2 j).toNat
      have hx'_cast : ∀ j, (x' j : ℤ) = (x j : ℤ) - q.2 j :=
        fun j => Int.toNat_of_nonneg (hx'_nonneg j)
      have hAx' : A *ᵥ (fun j => (x' j : ℤ)) = b := by
        have hfun : (fun j => (x' j : ℤ)) = (fun j => (x j : ℤ)) - q.2 := by
          ext j; exact hx'_cast j
        rw [hfun, Matrix.mulVec_sub, hxS, hq0_ker, sub_zero]
      have hcost_coord : ∀ j,
          ((Δ : ℤ) * x' j - p j).natAbs + Δ * (q.2 j).natAbs =
            ((Δ : ℤ) * x j - p j).natAbs := by
        intro j
        have hΔQ : (0 : ℚ) < (Δ : ℚ) := Nat.cast_pos.mpr hΔ_pos
        have hdp : (((Δ : ℤ) * x j - p j : ℤ) : ℚ) = (Δ : ℚ) * d j := by
          simp only [d, hy_eq j, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          field_simp [hΔQ.ne']
        have hstep : (Δ : ℤ) * x' j - p j = ((Δ : ℤ) * x j - p j) - (Δ : ℤ) * q.2 j := by
          rw [hx'_cast j]; ring
        have hle := hcomp_le j
        have hs := hq0_sign j
        rcases lt_trichotomy (d j) 0 with hdneg | hdzero | hdpos
        · have hqle : q.2 j ≤ 0 := hs.2.1 hdneg
          have h1 : ((Δ : ℤ) * x j - p j : ℤ) < 0 := by
            have : (((Δ : ℤ) * x j - p j : ℤ) : ℚ) < 0 := by rw [hdp]; nlinarith
            exact_mod_cast this
          have h2 : (Δ : ℤ) * x' j - p j ≤ 0 := by
            have hqabs : (-q.2 j : ℚ) ≤ -d j := by
              rw [abs_of_nonpos (show (q.2 j : ℚ) ≤ 0 by exact_mod_cast hqle),
                abs_of_neg hdneg] at hle
              simpa using hle
            have hQ : (((Δ : ℤ) * x' j - p j : ℤ) : ℚ) ≤ 0 := by
              rw [hstep, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hdp]
              nlinarith
            exact_mod_cast hQ
          zify
          rw [abs_of_nonpos h1.le, abs_of_nonpos h2, abs_of_nonpos hqle]
          linarith
        · have hq0 : q.2 j = 0 := hs.2.2 hdzero
          simp [hstep, hq0]
        · have hqge : 0 ≤ q.2 j := hs.1 hdpos
          have h1 : 0 < ((Δ : ℤ) * x j - p j : ℤ) := by
            have : (0 : ℚ) < (((Δ : ℤ) * x j - p j : ℤ) : ℚ) := by rw [hdp]; nlinarith
            exact_mod_cast this
          have h2 : 0 ≤ (Δ : ℤ) * x' j - p j := by
            have hqabs : (q.2 j : ℚ) ≤ d j := by
              rw [abs_of_nonneg (show (0 : ℚ) ≤ (q.2 j : ℚ) by exact_mod_cast hqge),
                abs_of_pos hdpos] at hle
              exact hle
            have hQ : (0 : ℚ) ≤ (((Δ : ℤ) * x' j - p j : ℤ) : ℚ) := by
              rw [hstep, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hdp]
              nlinarith
            exact_mod_cast hQ
          zify
          rw [abs_of_pos h1, abs_of_nonneg h2, abs_of_nonneg hqge]
          linarith
      have hcost_lt : cost x' < cost x := by
        have hsum : cost x' + Δ * ∑ j : Fin n, (q.2 j).natAbs = cost x := by
          simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hcost_coord j
        obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hq0_ne
        have hpos_sum : 0 < ∑ j : Fin n, (q.2 j).natAbs :=
          Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨j0, Finset.mem_univ j0, Int.natAbs_pos.mpr hj0⟩
        have hpos_prod : 0 < Δ * ∑ j : Fin n, (q.2 j).natAbs := Nat.mul_pos hΔ_pos hpos_sum
        omega
      exact (not_lt.mpr (hxmin x' hAx')) hcost_lt
    refine ⟨x, hxS, fun j => ?_⟩
    set D : ℕ := (m * a) ^ m
    have hy_le : y j ≤ (D : ℚ) := by
      rw [hy_eq j]
      have hΔ1 : (1 : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hΔ_pos
      calc (p j : ℚ) / (Δ : ℚ) ≤ (p j : ℚ) / 1 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hΔ1
        _ = (p j : ℚ) := div_one _
        _ ≤ (D : ℚ) := by exact_mod_cast hp_le j
    have hd_le : d j ≤ (L.length : ℚ) * (D : ℚ) := by
      rw [hL0_sum j, ← hL_sum j]
      have hterm : ∀ q ∈ L, q.1 * (q.2 j : ℚ) ≤ (D : ℚ) := fun q hq => by
        obtain ⟨hq_pos, q0, hq0_mem, hq_eq⟩ := hL_prop q hq
        have hbd := (hL0 q0 hq0_mem).2.2.2.2 j
        rw [← hq_eq] at hbd
        have hq1 : q.1 ≤ 1 := (hL_lt_one q hq).le
        have hq2 : (q.2 j : ℚ) ≤ (D : ℚ) := by
          have := (abs_le.mp hbd).2
          exact_mod_cast this
        calc q.1 * (q.2 j : ℚ) ≤ q.1 * (D : ℚ) := mul_le_mul_of_nonneg_left hq2 hq_pos.le
          _ ≤ 1 * (D : ℚ) := mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg D)
          _ = (D : ℚ) := one_mul _
      have hgen : ∀ l : List (ℚ × (Fin n → ℤ)),
          (∀ q ∈ l, q.1 * (q.2 j : ℚ) ≤ (D : ℚ)) →
          (l.map fun q => q.1 * (q.2 j : ℚ)).sum ≤ (l.length : ℚ) * (D : ℚ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hl a (by simp)
          have h2 := ih fun q hq => hl q (by simp [hq])
          linarith
      exact hgen L hterm
    have hx_le_Q : (x j : ℚ) ≤ (n : ℚ) * (D : ℚ) := by
      have hn_pos : 1 ≤ n := by
        by_contra h
        have hn0 : n = 0 := by omega
        subst hn0
        exact Fin.elim0 j
      have hL_le : (L.length : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
        exact_mod_cast (hL_len.trans hV_dim)
      have h1 : (x j : ℚ) = y j + d j := by simp [d]
      rw [h1]
      have hcast : (1 : ℚ) + ((n - 1 : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast (show 1 + (n - 1) = n by omega)
      nlinarith [Nat.cast_nonneg (α := ℚ) D]
    have hx_le_D : x j ≤ n * D := by exact_mod_cast hx_le_Q
    have hD_le : D ≤ (m * a) ^ (2 * m + 1) :=
      Nat.pow_le_pow_right (Nat.mul_pos (Nat.pos_of_ne_zero hm0) ha1) (by omega)
    exact hx_le_D.trans (Nat.mul_le_mul_left n hD_le)
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩

end

end Papers.arxiv_2311_06582
