module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juemin Lin, Jianchun Wu, "Deciding whether
   a mapping torus is of full rank", arXiv:2306.07602v1, https://arxiv.org/abs/2306.07602v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07602.Defs
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Linarith

/-!
# Basis-Extension Criterion via 2 × n Maximal-Minor GCD

This module proves `minOrbitGen_lt_of_twoVec_minorGcd_eq_one` for Juemin Lin and Jianchun Wu,
*Deciding whether a mapping torus is of full rank* (`arXiv:2306.07602v1`), by reducing any
$2 \times n$ integer matrix ($n \ge 3$) with maximal-minor GCD $1$ to $[I_2 \mid 0]$ via unimodular
row and column operations.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_07602

open Matrix PaperLib

/-! ### Minor-GCD invariance and entry-GCD reduction for 2 × n integer matrices -/

private lemma minorGcd_dvd_mul_right_finTwo {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) : A.minorGcd ∣ (A * B).minorGcd := by
  rw [Matrix.dvd_minorGcd_iff]; intro e; rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  have hexp :
      (∑ j : Fin n, A 0 j * B j (e 0)) * (∑ k : Fin n, A 1 k * B k (e 1)) -
        (∑ k : Fin n, A 0 k * B k (e 1)) * (∑ j : Fin n, A 1 j * B j (e 0)) =
      ∑ j : Fin n, ∑ k : Fin n, (A 0 j * A 1 k - A 0 k * A 1 j) * (B j (e 0) * B k (e 1)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k j ↦ (A 0 k * B k (e 1)) * (A 1 j * B j (e 0))), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]; refine Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun k _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp
  · let f : Fin 2 ↪ Fin n :=
      ⟨fun i ↦ if i = 0 then j else k, by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    have hf : (A.submatrix id f).det = A 0 j * A 1 k - A 0 k * A 1 j := by
      simp [Matrix.det_fin_two, show f 0 = j from rfl, show f 1 = k from rfl]
    exact dvd_mul_of_dvd_left (hf ▸ Matrix.minorGcd_dvd A f) _

private lemma minorGcd_unit_mul_unit_finTwo {n : ℕ} (U : GL (Fin 2) ℤ)
    (A : Matrix (Fin 2) (Fin n) ℤ) (V : GL (Fin n) ℤ) :
    ((U : Matrix (Fin 2) (Fin 2) ℤ) * A * (V : Matrix (Fin n) (Fin n) ℤ)).minorGcd =
      A.minorGcd := by
  rw [Matrix.mul_assoc, Matrix.minorGcd_unit_mul]
  have h1 := minorGcd_dvd_mul_right_finTwo A V
  have h2 : (A * (V : Matrix (Fin n) (Fin n) ℤ)).minorGcd ∣ A.minorGcd := by
    simpa [Matrix.mul_assoc, ← Units.val_mul] using
      minorGcd_dvd_mul_right_finTwo (A * (V : Matrix (Fin n) (Fin n) ℤ))
        (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)
  exact dvd_antisymm_of_normalize_eq (Matrix.normalize_minorGcd _) (Matrix.normalize_minorGcd _)
    h2 h1

private lemma entryGcd_eq_one_of_minorGcd_eq_one_finTwo {n : ℕ}
    (M : Matrix (Fin 2) (Fin n) ℤ) (hM : M.minorGcd = 1) : Matrix.entryGcd M = 1 := by
  have hdvd : (Matrix.entryGcd M : ℤ) ∣ M.minorGcd := by
    rw [Matrix.dvd_minorGcd_iff]; intro e; rw [Matrix.det_fin_two]
    exact dvd_sub (dvd_mul_of_dvd_left (Matrix.intCast_entryGcd_dvd M 0 (e 0)) _)
      (dvd_mul_of_dvd_left (Matrix.intCast_entryGcd_dvd M 0 (e 1)) _)
  rw [hM] at hdvd; exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)

/-! ### Elementary unimodular matrices -/

private def transvecGL {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : ℤ) : GL (Fin m) ℤ :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
      Matrix.transvection_zero],
    by rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
      Matrix.transvection_zero]⟩

private lemma transvecGL_mul_apply_same {r c : ℕ} (i k : Fin r) (hik : i ≠ k) (a : ℤ)
    (M : Matrix (Fin r) (Fin c) ℤ) (j : Fin c) :
    ((transvecGL i k hik a : Matrix (Fin r) (Fin r) ℤ) * M) i j = M i j + a * M k j :=
  Matrix.transvection_mul_apply_same i k j a M

private lemma mul_transvecGL_apply_same {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℤ)
    (k j : Fin c) (hkj : k ≠ j) (a : ℤ) (i : Fin r) :
    (M * (transvecGL k j hkj a : Matrix (Fin c) (Fin c) ℤ)) i j = M i j + a * M i k :=
  Matrix.mul_transvection_apply_same k j i a M

private def permGL {m : ℕ} (σ : Equiv.Perm (Fin m)) : GL (Fin m) ℤ :=
  ⟨σ.permMatrix ℤ, σ⁻¹.permMatrix ℤ,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩

private lemma permGL_mul_apply {r c : ℕ} (σ : Equiv.Perm (Fin r))
    (M : Matrix (Fin r) (Fin c) ℤ) (i : Fin r) (j : Fin c) :
    ((permGL σ : Matrix (Fin r) (Fin r) ℤ) * M) i j = M (σ i) j := by
  change (σ.permMatrix ℤ *ᵥ fun t ↦ M t j) i = M (σ i) j; rw [Matrix.permMatrix_mulVec]; rfl

private lemma mul_permGL_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℤ)
    (σ : Equiv.Perm (Fin c)) (i : Fin r) (j : Fin c) :
    (M * (permGL σ : Matrix (Fin c) (Fin c) ℤ)) i j = M i (σ.symm j) := by
  change (M i ᵥ* σ.permMatrix ℤ) j = M i (σ.symm j); rw [Matrix.vecMul_permMatrix]; rfl

private lemma sq_eq_one_of_natAbs_eq_one {x : ℤ} (hx : x.natAbs = 1) : x * x = 1 := by
  rcases Int.natAbs_eq_iff.mp hx with rfl | rfl <;> norm_num

private def diagSignGL {m : ℕ} (k : Fin m) (x : ℤ) (hx : x.natAbs = 1) : GL (Fin m) ℤ :=
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal fun i ↦ if i = k then x else 1
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal']; ext i j; by_cases hij : i = j
    · subst hij; by_cases hik : i = k <;> simp [hik, sq_eq_one_of_natAbs_eq_one hx]
    · simp [hij]
  ⟨D, D, hDD, hDD⟩

private lemma diagSignGL_mul_apply {r c : ℕ} (k : Fin r) {x : ℤ} (hx : x.natAbs = 1)
    (M : Matrix (Fin r) (Fin c) ℤ) (i : Fin r) (j : Fin c) :
    ((diagSignGL k x hx : Matrix (Fin r) (Fin r) ℤ) * M) i j =
      (if i = k then x else 1) * M i j := by
  change (Matrix.diagonal (fun t ↦ if t = k then x else 1) * M) i j = _; rw [Matrix.diagonal_mul]

private def clearRowMat {m : ℕ} (p : Fin m) (c : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = p then c j else 0

private lemma clearRowMat_mul_neg {m : ℕ} (p : Fin m) (c : Fin m → ℤ) :
    clearRowMat p c * clearRowMat p (-c) = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hip : i = p
  · rw [hip]; by_cases hjp : j = p
    · rw [hjp]; exact (Finset.sum_eq_single p
        (fun t _ ht ↦ by simp [clearRowMat, ht, ht.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [clearRowMat])
    · rw [Finset.sum_eq_add p j (Ne.symm hjp)
        (fun t _ ⟨htp, htj⟩ ↦ by simp [clearRowMat, htp, htj])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [clearRowMat, Ne.symm hjp]
  · exact (Finset.sum_eq_single i (fun t _ ht ↦ by simp [clearRowMat, hip, ht.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [clearRowMat, hip])

private def clearRowGL {m : ℕ} (p : Fin m) (c : Fin m → ℤ) : GL (Fin m) ℤ :=
  ⟨clearRowMat p c, clearRowMat p (-c), clearRowMat_mul_neg p c,
    by simpa using clearRowMat_mul_neg p (-c)⟩

private lemma mul_clearRowGL_apply {r m : ℕ} (M : Matrix (Fin r) (Fin m) ℤ) (p : Fin m)
    (c : Fin m → ℤ) (i : Fin r) (j : Fin m) :
    (M * (clearRowGL p c : Matrix (Fin m) (Fin m) ℤ)) i j =
      if j = p then M i p else M i j + M i p * c j := by
  change (M * clearRowMat p c) i j = _; rw [Matrix.mul_apply]
  by_cases hjp : j = p
  · rw [hjp, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact (Finset.sum_eq_single p (fun t _ ht ↦ by simp [clearRowMat, ht])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [clearRowMat])
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjp), Finset.sum_eq_add p j (Ne.symm hjp)
      (fun t _ ⟨htp, htj⟩ ↦ by simp [clearRowMat, htp, htj])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [clearRowMat, Ne.symm hjp, add_comm]

/-! ### Unimodular reduction of 2 × n matrices with minorGcd = 1 -/

private lemma dvd_of_emod_min {a b : ℤ} {d : ℕ} (hd : b.natAbs = d) (hd_pos : 0 < d)
    (hmin : a % b ≠ 0 → d ≤ (a % b).natAbs) : b ∣ a := by
  by_contra hndvd
  have hne0 : b ≠ 0 := fun h0 ↦ by rw [h0] at hd; simp at hd; omega
  have hlt := Int.emod_lt_abs a hne0; have hnn := Int.emod_nonneg a hne0
  have habs : |b| = (d : ℤ) := by rw [← Int.natCast_natAbs, hd]
  have hrem_abs : ((a % b).natAbs : ℤ) = a % b := Int.natAbs_of_nonneg hnn
  have hle := hmin (mt Int.dvd_of_emod_eq_zero hndvd); omega

private lemma exists_unit_entry_abs_one_of_entryGcd_eq_one {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) ℤ) (hgcd : Matrix.entryGcd M = 1) :
    ∃ (U : GL (Fin r) ℤ) (V : GL (Fin c) ℤ) (i₀ : Fin r) (j₀ : Fin c),
      (((U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)) i₀ j₀).natAbs =
        1 := by
  classical
  let P : ℕ → Prop := fun d ↦ 0 < d ∧ ∃ (U : GL (Fin r) ℤ) (V : GL (Fin c) ℤ)
    (i : Fin r) (j : Fin c),
    (((U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)) i j).natAbs = d
  have hEx : ∃ d, P d := by
    have hM0 : M ≠ 0 := mt Matrix.entryGcd_eq_zero_iff.mpr (by omega)
    obtain ⟨⟨i, j⟩, hij⟩ : ∃ p : Fin r × Fin c, M p.1 p.2 ≠ 0 := by
      by_contra h; push Not at h; exact hM0 (Matrix.ext fun i j ↦ h (i, j))
    exact ⟨(M i j).natAbs, Int.natAbs_pos.mpr hij, 1, 1, i, j, by simp⟩
  let d := Nat.find hEx; obtain ⟨hd_pos, U, V, i₀, j₀, hd_eq⟩ := Nat.find_spec hEx
  have hmin : ∀ (U' : GL (Fin r) ℤ) (V' : GL (Fin c) ℤ) (i : Fin r) (j : Fin c),
      (((U' : Matrix (Fin r) (Fin r) ℤ) * M * (V' : Matrix (Fin c) (Fin c) ℤ)) i j) ≠ 0 →
      d ≤ (((U' : Matrix (Fin r) (Fin r) ℤ) * M *
        (V' : Matrix (Fin c) (Fin c) ℤ)) i j).natAbs :=
    fun U' V' i j hne ↦ Nat.find_min' hEx ⟨Int.natAbs_pos.mpr hne, U', V', i, j, rfl⟩
  have hrow_div : ∀ (U₁ : GL (Fin r) ℤ) (V₁ : GL (Fin c) ℤ) (i : Fin r) (j₀' j : Fin c),
      let M₁ := (U₁ : Matrix (Fin r) (Fin r) ℤ) * M * (V₁ : Matrix (Fin c) (Fin c) ℤ)
      (M₁ i j₀').natAbs = d → M₁ i j₀' ∣ M₁ i j := by
    intro U₁ V₁ i j₀' j M₁ hM1
    by_cases hj : j = j₀'
    · subst hj; exact dvd_refl _
    · refine dvd_of_emod_min hM1 hd_pos fun hne ↦ ?_
      let q : ℤ := M₁ i j / M₁ i j₀'; let E := transvecGL j₀' j (Ne.symm hj) (-q)
      have hmul : ((U₁ : Matrix (Fin r) (Fin r) ℤ) * M *
          ((V₁ * E : GL (Fin c) ℤ) : Matrix (Fin c) (Fin c) ℤ)) i j = M₁ i j % M₁ i j₀' := by
        rw [Units.val_mul, ← Matrix.mul_assoc, mul_transvecGL_apply_same]
        have heq := Int.mul_ediv_add_emod (M₁ i j) (M₁ i j₀'); dsimp only [q]; linarith
      exact hmul ▸ hmin U₁ (V₁ * E) i j (hmul ▸ hne)
  have hcol_div : ∀ i : Fin r,
      let M' := (U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)
      M' i₀ j₀ ∣ M' i j₀ := by
    intro i M'
    by_cases hi : i = i₀
    · subst hi; exact dvd_refl _
    · refine dvd_of_emod_min hd_eq hd_pos fun hne ↦ ?_
      let q : ℤ := M' i j₀ / M' i₀ j₀; let E := transvecGL i i₀ hi (-q)
      have hmul : (((E * U : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) * M *
          (V : Matrix (Fin c) (Fin c) ℤ)) i j₀ = M' i j₀ % M' i₀ j₀ := by
        rw [Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (U : Matrix (Fin r) (Fin r) ℤ) M (V : Matrix (Fin c) (Fin c) ℤ),
          transvecGL_mul_apply_same]
        have heq := Int.mul_ediv_add_emod (M' i j₀) (M' i₀ j₀); dsimp only [q]; linarith
      exact hmul ▸ hmin (E * U) V i j₀ (hmul ▸ hne)
  let M' := (U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)
  have hall_dvd : ∀ (i : Fin r) (j : Fin c), M' i₀ j₀ ∣ M' i j := fun i j ↦ by
    by_cases hi : i = i₀
    · rw [hi]; exact hrow_div U V i₀ j₀ j hd_eq
    · obtain ⟨k, hk⟩ := hcol_div i; let E₁ := transvecGL i i₀ hi (-(k - 1))
      let M₁ := ((E₁ * U : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) * M *
        (V : Matrix (Fin c) (Fin c) ℤ)
      have hM₁_eq : ∀ s : Fin c, M₁ i s = -(k - 1) * M' i₀ s + M' i s := fun s ↦ by
        dsimp only [M₁, M']; rw [Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (U : Matrix (Fin r) (Fin r) ℤ) M (V : Matrix (Fin c) (Fin c) ℤ),
          transvecGL_mul_apply_same]; ring
      have hM₁_j0 : M₁ i j₀ = M' i₀ j₀ := by rw [hM₁_eq j₀]; dsimp only [M']; rw [hk]; ring
      have hdvd₁ := hrow_div (E₁ * U) V i j₀ j (by
        change (M₁ i j₀).natAbs = d; rw [hM₁_j0]; exact hd_eq)
      change M₁ i j₀ ∣ M₁ i j at hdvd₁; rw [hM₁_j0, hM₁_eq j] at hdvd₁
      exact (dvd_add_right (dvd_mul_of_dvd_right (hrow_div U V i₀ j₀ j hd_eq) _)).mp hdvd₁
  have hd_dvd : d ∣ 1 := by
    have hM'gcd : Matrix.entryGcd M' = 1 := by
      dsimp only [M']; rw [Matrix.entryGcd_unit_mul_unit, hgcd]
    rw [← hM'gcd]; refine Int.ofNat_dvd.mp (Matrix.intCast_dvd_entryGcd_iff.mpr fun i j ↦ ?_)
    have h1 : (d : ℤ) ∣ M' i₀ j₀ := by
      rw [show d = (M' i₀ j₀).natAbs from hd_eq.symm]; exact Int.natAbs_dvd.mpr dvd_rfl
    exact h1.trans (hall_dvd i j)
  exact ⟨U, V, i₀, j₀, hd_eq.trans (Nat.dvd_one.mp hd_dvd)⟩

private lemma minorGcd_eq_one_dvd_row1_tail {n : ℕ} (hn : 3 ≤ n) (N : Matrix (Fin 2) (Fin n) ℤ)
    (h00 : N 0 ⟨0, by omega⟩ = 1) (_h10 : N 1 ⟨0, by omega⟩ = 0)
    (h0j : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → N 0 j = 0) (hminor : N.minorGcd = 1)
    {d : ℕ} (hd : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → d ∣ (N 1 j).natAbs) : d ∣ 1 := by
  let jZero : Fin n := ⟨0, by omega⟩
  have hdvd : (d : ℤ) ∣ N.minorGcd := by
    rw [Matrix.dvd_minorGcd_iff]; intro e; rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq]
    by_cases he0 : e 0 = jZero
    · have he1 : e 1 ≠ jZero := fun h ↦ absurd (e.injective (h.trans he0.symm)) (by decide)
      rw [he0, h00, h0j (e 1) he1, one_mul, zero_mul, sub_zero]
      exact Int.natCast_dvd.mpr (hd (e 1) he1)
    · by_cases he1 : e 1 = jZero
      · rw [he1, h0j (e 0) he0, h00, zero_mul, one_mul, zero_sub]
        exact dvd_neg.mpr (Int.natCast_dvd.mpr (hd (e 0) he0))
      · rw [h0j (e 0) he0, h0j (e 1) he1, zero_mul, zero_mul, sub_zero]; exact dvd_zero _
  rw [hminor] at hdvd; exact Int.ofNat_dvd.mp hdvd

private lemma exists_gl_first_pivot {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin 2) (Fin n) ℤ)
    (hminor : M.minorGcd = 1) :
    ∃ (U : GL (Fin 2) ℤ) (V : GL (Fin n) ℤ),
      let M₂ := (U : Matrix (Fin 2) (Fin 2) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)
      M₂ 0 ⟨0, by omega⟩ = 1 ∧ M₂ 1 ⟨0, by omega⟩ = 0 ∧
      (∀ j : Fin n, j ≠ ⟨0, by omega⟩ → M₂ 0 j = 0) ∧ M₂.minorGcd = 1 := by
  let jZero : Fin n := ⟨0, by omega⟩
  obtain ⟨U₀, V₀, i₀, j₀, hUV_one⟩ := exists_unit_entry_abs_one_of_entryGcd_eq_one M
    (entryGcd_eq_one_of_minorGcd_eq_one_finTwo M hminor)
  let P₁ := permGL (Equiv.swap i₀ 0); let Q₁ := permGL (Equiv.swap j₀ jZero)
  let M₁ := (P₁ : Matrix (Fin 2) (Fin 2) ℤ) *
    ((U₀ : Matrix (Fin 2) (Fin 2) ℤ) * M * (V₀ : Matrix (Fin n) (Fin n) ℤ)) *
    (Q₁ : Matrix (Fin n) (Fin n) ℤ)
  have hM1_abs : (M₁ 0 jZero).natAbs = 1 := by
    dsimp only [M₁]; rw [mul_permGL_apply, permGL_mul_apply, Equiv.symm_swap,
      Equiv.swap_apply_right, Equiv.swap_apply_right]; exact hUV_one
  let S := diagSignGL (0 : Fin 2) (M₁ 0 jZero) hM1_abs
  let M₁' := (S : Matrix (Fin 2) (Fin 2) ℤ) * M₁
  have hM1'_00 : M₁' 0 jZero = 1 := by
    dsimp only [M₁', S]; rw [diagSignGL_mul_apply]; simp [sq_eq_one_of_natAbs_eq_one hM1_abs]
  let E_row := transvecGL (1 : Fin 2) 0 (by decide) (-(M₁' 1 jZero))
  let M₁'' := (E_row : Matrix (Fin 2) (Fin 2) ℤ) * M₁'
  have hM1''_00 : M₁'' 0 jZero = 1 := by
    change (Matrix.transvection (1 : Fin 2) 0 (-(M₁' 1 jZero)) * M₁') 0 jZero = 1
    rw [Matrix.transvection_mul_apply_of_ne (1 : Fin 2) 0 0 jZero (by decide)]; exact hM1'_00
  have hM1''_10 : M₁'' 1 jZero = 0 := by
    change (Matrix.transvection (1 : Fin 2) 0 (-(M₁' 1 jZero)) * M₁') 1 jZero = 0
    rw [Matrix.transvection_mul_apply_same, hM1'_00]; ring
  let V_clear := clearRowGL jZero (fun j ↦ -(M₁'' 0 j))
  refine ⟨E_row * S * P₁ * U₀, V₀ * Q₁ * V_clear, ?_⟩
  have hM2_eq : ((E_row * S * P₁ * U₀ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * M *
      ((V₀ * Q₁ * V_clear : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      M₁'' * (V_clear : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [M₁'', M₁', M₁]; simp only [Units.val_mul, Matrix.mul_assoc]
  rw [hM2_eq]; refine ⟨?_, ?_, ?_, ?_⟩
  · change (M₁'' * (V_clear : Matrix (Fin n) (Fin n) ℤ)) 0 jZero = 1
    dsimp only [V_clear]; rw [mul_clearRowGL_apply]; simp only [↓reduceIte]; exact hM1''_00
  · change (M₁'' * (V_clear : Matrix (Fin n) (Fin n) ℤ)) 1 jZero = 0
    dsimp only [V_clear]; rw [mul_clearRowGL_apply]; simp only [↓reduceIte]; exact hM1''_10
  · intro j hj; rw [mul_clearRowGL_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), hM1''_00]
    ring
  · rw [← hM2_eq, minorGcd_unit_mul_unit_finTwo, hminor]

private lemma exists_gl_second_pivot_abs_one {n : ℕ} (hn : 3 ≤ n) (M₂ : Matrix (Fin 2) (Fin n) ℤ)
    (h00 : M₂ 0 ⟨0, by omega⟩ = 1) (h10 : M₂ 1 ⟨0, by omega⟩ = 0)
    (h0j : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → M₂ 0 j = 0) (hminor : M₂.minorGcd = 1) :
    ∃ (V : GL (Fin n) ℤ) (j₀ : Fin n),
      let N := M₂ * (V : Matrix (Fin n) (Fin n) ℤ)
      j₀ ≠ ⟨0, by omega⟩ ∧ N 0 ⟨0, by omega⟩ = 1 ∧ N 1 ⟨0, by omega⟩ = 0 ∧
      (∀ j : Fin n, j ≠ ⟨0, by omega⟩ → N 0 j = 0) ∧ (N 1 j₀).natAbs = 1 := by
  classical
  let jZero : Fin n := ⟨0, by omega⟩
  let GoodV : GL (Fin n) ℤ → Prop := fun V ↦
    let N := M₂ * (V : Matrix (Fin n) (Fin n) ℤ)
    N 0 jZero = 1 ∧ N 1 jZero = 0 ∧ ∀ j : Fin n, j ≠ jZero → N 0 j = 0
  let P : ℕ → Prop := fun d ↦ 0 < d ∧ ∃ (V : GL (Fin n) ℤ) (j : Fin n),
    GoodV V ∧ j ≠ jZero ∧ ((M₂ * (V : Matrix (Fin n) (Fin n) ℤ)) 1 j).natAbs = d
  have hEx : ∃ d, P d := by
    obtain ⟨j, hj, hij⟩ : ∃ j : Fin n, j ≠ jZero ∧ M₂ 1 j ≠ 0 := by
      by_contra h; push Not at h
      have h01 : 0 ∣ 1 := minorGcd_eq_one_dvd_row1_tail hn M₂ h00 h10 h0j hminor fun j hj ↦ by
        simp [h j hj]
      omega
    exact ⟨(M₂ 1 j).natAbs, Int.natAbs_pos.mpr hij, 1, j,
      ⟨by simpa using h00, by simpa using h10, fun k hk ↦ by simpa using h0j k hk⟩, hj, by simp⟩
  let d := Nat.find hEx; obtain ⟨hd_pos, V, j₀, hGood, hj₀_ne, hd_eq⟩ := Nat.find_spec hEx
  let N := M₂ * (V : Matrix (Fin n) (Fin n) ℤ)
  have hdiv : ∀ j : Fin n, j ≠ jZero → N 1 j₀ ∣ N 1 j := fun j hj_ne ↦ by
    by_cases hj : j = j₀
    · subst hj; exact dvd_refl _
    · refine dvd_of_emod_min hd_eq hd_pos fun hne ↦ ?_
      let q : ℤ := N 1 j / N 1 j₀; let E := transvecGL j₀ j (Ne.symm hj) (-q)
      have hGood' : GoodV (V * E) := by
        dsimp only [GoodV]; rw [Units.val_mul, ← Matrix.mul_assoc]
        change (N * Matrix.transvection j₀ j (-q)) 0 jZero = 1 ∧
          (N * Matrix.transvection j₀ j (-q)) 1 jZero = 0 ∧
          ∀ k : Fin n, k ≠ jZero → (N * Matrix.transvection j₀ j (-q)) 0 k = 0
        refine ⟨?_, ?_, fun k hk ↦ ?_⟩
        · rw [Matrix.mul_transvection_apply_of_ne j₀ j (0 : Fin 2) jZero hj_ne.symm]; exact hGood.1
        · rw [Matrix.mul_transvection_apply_of_ne j₀ j (1 : Fin 2) jZero hj_ne.symm]
          exact hGood.2.1
        · by_cases hkj : k = j
          · subst hkj; have h0k : N 0 k = 0 := hGood.2.2 k hk
            have h0j0 : N 0 j₀ = 0 := hGood.2.2 j₀ hj₀_ne
            rw [Matrix.mul_transvection_apply_same, h0k, h0j0]; ring
          · rw [Matrix.mul_transvection_apply_of_ne j₀ j (0 : Fin 2) k hkj]; exact hGood.2.2 k hk
      have hmul : (M₂ * ((V * E : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) 1 j =
          N 1 j % N 1 j₀ := by
        rw [Units.val_mul, ← Matrix.mul_assoc, mul_transvecGL_apply_same]
        have heq := Int.mul_ediv_add_emod (N 1 j) (N 1 j₀); dsimp only [q]; linarith
      exact hmul ▸ Nat.find_min' hEx ⟨Int.natAbs_pos.mpr (hmul ▸ hne), V * E, j, hGood', hj_ne, rfl⟩
  have hNminor : N.minorGcd = 1 := by
    have heq := minorGcd_unit_mul_unit_finTwo 1 M₂ V; simpa [N, hminor] using heq
  have hd_dvd : d ∣ 1 :=
    minorGcd_eq_one_dvd_row1_tail hn N hGood.1 hGood.2.1 hGood.2.2 hNminor fun j hj ↦ by
      change Nat.find hEx ∣ (N 1 j).natAbs; rw [← hd_eq]
      exact Int.natAbs_dvd_natAbs.mpr (hdiv j hj)
  exact ⟨V, j₀, hj₀_ne, hGood.1, hGood.2.1, hGood.2.2, hd_eq.trans (Nat.dvd_one.mp hd_dvd)⟩

private lemma exists_gl_normal_form {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin 2) (Fin n) ℤ)
    (hminor : M.minorGcd = 1) :
    ∃ (U : GL (Fin 2) ℤ) (V : GL (Fin n) ℤ),
      (U : Matrix (Fin 2) (Fin 2) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ) =
        Matrix.of fun (i : Fin 2) (j : Fin n) ↦ if i.val = j.val then (1 : ℤ) else 0 := by
  let jZero : Fin n := ⟨0, by omega⟩; let jOne : Fin n := ⟨1, by omega⟩
  have hj10 : jOne ≠ jZero := fun h ↦ by have := congrArg Fin.val h; simp [jOne, jZero] at this
  obtain ⟨U₂, V₂, h2_00, h2_10, h2_0j, h2_minor⟩ := exists_gl_first_pivot hn M hminor
  let M₂ := (U₂ : Matrix (Fin 2) (Fin 2) ℤ) * M * (V₂ : Matrix (Fin n) (Fin n) ℤ)
  obtain ⟨V₃, j₀, hj₀_ne, h3_00, h3_10, h3_0j, h3_abs⟩ :=
    exists_gl_second_pivot_abs_one hn M₂ h2_00 h2_10 h2_0j h2_minor
  let N := M₂ * (V₃ : Matrix (Fin n) (Fin n) ℤ)
  let S := diagSignGL (1 : Fin 2) (N 1 j₀) h3_abs
  let σ : Equiv.Perm (Fin n) := Equiv.swap j₀ jOne; let P := permGL σ
  let M₃ := (S : Matrix (Fin 2) (Fin 2) ℤ) * N * (P : Matrix (Fin n) (Fin n) ℤ)
  have hσ_fix0 : σ.symm jZero = jZero := by
    rw [Equiv.symm_swap]; exact Equiv.swap_apply_of_ne_of_ne hj₀_ne.symm hj10.symm
  have hM3_00 : M₃ 0 jZero = 1 := by
    dsimp only [M₃, S]; rw [mul_permGL_apply, diagSignGL_mul_apply, hσ_fix0]
    simp only [Fin.reduceEq, ↓reduceIte, one_mul]; exact h3_00
  have hM3_0j : ∀ j : Fin n, j ≠ jZero → M₃ 0 j = 0 := fun j hj ↦ by
    dsimp only [M₃, S]; rw [mul_permGL_apply, diagSignGL_mul_apply]
    simp only [Fin.reduceEq, ↓reduceIte, one_mul]
    exact h3_0j (σ.symm j) fun h ↦ hj (by
      have := congrArg σ h; rwa [Equiv.apply_symm_apply, show σ jZero = jZero from
        Equiv.swap_apply_of_ne_of_ne hj₀_ne.symm hj10.symm] at this)
  have hM3_10 : M₃ 1 jZero = 0 := by
    dsimp only [M₃, S]; rw [mul_permGL_apply, diagSignGL_mul_apply, hσ_fix0]
    change (if (1 : Fin 2) = 1 then N 1 j₀ else 1) * (M₂ * (V₃ : Matrix (Fin n) (Fin n) ℤ)) 1
      ⟨0, by omega⟩ = 0
    rw [h3_10, mul_zero]
  have hM3_11 : M₃ 1 jOne = 1 := by
    dsimp only [M₃, S]
    rw [mul_permGL_apply, diagSignGL_mul_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    simp only [↓reduceIte]; exact sq_eq_one_of_natAbs_eq_one h3_abs
  let V₄ := clearRowGL jOne (fun j ↦ if j = jZero then 0 else -(M₃ 1 j))
  refine ⟨S * U₂, V₂ * V₃ * P * V₄, ?_⟩
  have hfin : ((S * U₂ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * M *
      ((V₂ * V₃ * P * V₄ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      M₃ * (V₄ : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [M₃, N, M₂]; simp only [Units.val_mul, Matrix.mul_assoc]
  rw [hfin]; ext i j
  by_cases hi : i = 0
  · subst hi; rw [mul_clearRowGL_apply, Matrix.of_apply]
    by_cases hj : j = jZero
    · subst hj; simp [hj10.symm, jZero, hM3_00]
    · have h0j : (0 : Fin 2).val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0j)]
      split_ifs with h1
      · subst h1; exact hM3_0j jOne hj10
      · rw [hM3_0j j hj, hM3_0j jOne hj10, zero_mul, add_zero]
  · have hi1 : i = 1 := Fin.ext (by omega); subst hi1; rw [mul_clearRowGL_apply, Matrix.of_apply]
    rcases Nat.lt_trichotomy j.val 1 with hj0 | hj1 | hj2
    · have hj : j = jZero := Fin.ext (Nat.lt_one_iff.mp hj0); subst hj
      simp [hj10.symm, jZero, hM3_10]
    · have hj : j = jOne := Fin.ext hj1; subst hj; simp [jOne, hM3_11]
    · have hne0 : j ≠ jZero := fun h ↦ by have := congrArg Fin.val h; simp [jZero] at this; omega
      have hne1 : j ≠ jOne := fun h ↦ by have := congrArg Fin.val h; simp [jOne] at this; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
        ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega), hM3_11]; ring

/-! ### Basis-extension criterion for generating orbit sets -/

/-- If the $2 \times n$ integer matrix with rows $v$ and $Av$ has maximal-minor GCD $1$ (with
$n \ge 3$), then $\{v, Av\}$ extends to a $\mathbb{Z}$-basis of $\mathbb{Z}^n$, hence
$m_A < n$. -/
theorem minOrbitGen_lt_of_twoVec_minorGcd_eq_one {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ)
    (hminor : (Matrix.of fun (i : Fin 2) (j : Fin n) ↦
      if i = 0 then v j else (A *ᵥ v) j).minorGcd = 1) :
    minOrbitGen A < n := by
  classical
  let M : Matrix (Fin 2) (Fin n) ℤ :=
    Matrix.of fun (i : Fin 2) (j : Fin n) ↦ if i = 0 then v j else (A *ᵥ v) j
  obtain ⟨U, V, hSNF⟩ := exists_gl_normal_form hn M hminor
  let D : Matrix (Fin 2) (Fin n) ℤ :=
    Matrix.of fun (i : Fin 2) (j : Fin n) ↦ if i.val = j.val then (1 : ℤ) else 0
  let W : Matrix (Fin n) (Fin n) ℤ := (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)ᵀ
  have hUM : (U : Matrix (Fin 2) (Fin 2) ℤ) * M = D * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
    calc (U : Matrix (Fin 2) (Fin 2) ℤ) * M
        = ((U : Matrix (Fin 2) (Fin 2) ℤ) * M * (V : Matrix (Fin n) (Fin n) ℤ)) *
            (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by simp [Matrix.mul_assoc]
      _ = D * (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by rw [hSNF]
  have hMT : Mᵀ * (U : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = W * Dᵀ := by
    rw [← Matrix.transpose_mul, hUM, Matrix.transpose_mul]
  have hWV : W * (V : Matrix (Fin n) (Fin n) ℤ)ᵀ = 1 := by rw [← Matrix.transpose_mul]; simp
  have hcol_small : ∀ (k : Fin 2), (fun i : Fin n ↦ W i ⟨k.val, by omega⟩) =
      (U : Matrix (Fin 2) (Fin 2) ℤ) k 0 • v + (U : Matrix (Fin 2) (Fin 2) ℤ) k 1 • (A *ᵥ v) :=
      fun k ↦ by
    funext i; have hentry := congrFun (congrFun hMT i) k
    have hLHS : (Mᵀ * (U : Matrix (Fin 2) (Fin 2) ℤ)ᵀ) i k =
        (U : Matrix (Fin 2) (Fin 2) ℤ) k 0 * v i +
          (U : Matrix (Fin 2) (Fin 2) ℤ) k 1 * (A *ᵥ v) i := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, M]; ring
    have hRHS : (W * Dᵀ) i k = W i ⟨k.val, by omega⟩ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
      · simp [D]
      · intro l _ hl; simp [D, show (k : ℕ) ≠ (l : ℕ) from fun hEq ↦ hl (Fin.ext hEq.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (hRHS.symm.trans (hentry.symm.trans hLHS))
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.val
  let S : Finset (Fin n → ℤ) := insert v (T.image fun j i ↦ W i j)
  have hSgen : Matrix.IsGeneratingOrbitSet A (S : Set (Fin n → ℤ)) := by
    rw [Matrix.isGeneratingOrbitSet_def, eq_top_iff]; intro x _
    have hv : v ∈ orbitSubgroup A (S : Set (Fin n → ℤ)) :=
      Matrix.subset_orbitSubgroup A (S : Set (Fin n → ℤ)) (by simp [S])
    have hAv : A *ᵥ v ∈ orbitSubgroup A (S : Set (Fin n → ℤ)) :=
      Matrix.mulVec_mem_orbitSubgroup hv
    have hcol_mem : ∀ j : Fin n,
        (fun i : Fin n ↦ W i j) ∈ orbitSubgroup A (S : Set (Fin n → ℤ)) := fun j ↦ by
      by_cases hj : 2 ≤ j.val
      · apply Matrix.subset_orbitSubgroup A (S : Set (Fin n → ℤ))
        simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_image, T, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨j, hj, rfl⟩
      · have hcol := hcol_small ⟨j.val, by omega⟩
        rw [show (⟨j.val, by omega⟩ : Fin n) = j from Fin.ext rfl] at hcol
        rw [hcol]; exact add_mem (zsmul_mem hv _) (zsmul_mem hAv _)
    have hx_eq : x = ∑ j : Fin n,
        ((V : Matrix (Fin n) (Fin n) ℤ)ᵀ *ᵥ x) j • (fun i ↦ W i j) := by
      have h1 : W *ᵥ ((V : Matrix (Fin n) (Fin n) ℤ)ᵀ *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec]
      funext i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        using (congrFun h1 i).symm
    rw [hx_eq]; exact sum_mem fun j _ ↦ zsmul_mem (hcol_mem j) _
  have hTcard : T.card ≤ n - 2 := by
    let j0 : Fin n := ⟨0, by omega⟩; let j1 : Fin n := ⟨1, by omega⟩
    have hj0 : j0 ∉ T := by simp [T, j0]
    have hj1 : j1 ∉ T := by simp [T, j1]
    have hcard : (insert j0 (insert j1 T)).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (insert j0 (insert j1 T))
    rw [Finset.card_insert_of_notMem (by simp [hj0, show j0 ≠ j1 by simp [j0, j1, Fin.ext_iff]]),
      Finset.card_insert_of_notMem hj1] at hcard; omega
  have hScard : S.card ≤ n - 1 := by
    calc S.card ≤ (T.image fun j i ↦ W i j).card + 1 := Finset.card_insert_le _ _
      _ ≤ T.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ n - 1 := by omega
  have hle : minOrbitGen A ≤ S.card := Matrix.minOrbitGen_le_card hSgen; omega

end Papers.arxiv_2306_07602
