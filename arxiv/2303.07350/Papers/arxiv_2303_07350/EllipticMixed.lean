module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.EllipticDiag

/-!
# Elliptic Mixed-Pole Prefactor and Residue Recursion (Elliptic Lemma 2)

This module establishes the elliptic mixed-pole residue recursion (`\label{lemmap2}` elliptic
analog, `main.tex:522-534`, Section 3 Comment 2) and removable singularity extension across
`v_{i₀} = p ^ m * q ^ (r - 1) * u_{i₀}` for the elliptic hypergeometric difference `ellDiffW` in
N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.ellPhiFactor`, `Papers.arxiv_2303_07350.ellPhiFactor_def`,
  `Papers.arxiv_2303_07350.ellPhiFactor_inv_swap`: elliptic mixed-pole prefactor.
- `Papers.arxiv_2303_07350.ell_lemmap2_residue_v`,
  `Papers.arxiv_2303_07350.ell_lemmap2_residue_u`: elliptic mixed-pole residue recursion.
- `Papers.arxiv_2303_07350.ellDiffW_analyticAt_extension_mixed`: analytic extension of `ellDiffW`
  across `p ^ m * (q ^ (r - 1) * u_{i₀})` under the shifted `(K - r)` identity.

## Source correspondence

Source file: `main.tex`, Section 3 Comment 2 (`\label{A6}`, lines 505–534).
-/

@[expose] public section

open scoped Finset Topology
open Complex Filter

namespace Papers.arxiv_2303_07350

/-- Elliptic mixed-pole prefactor at `v i₀ = q ^ (r - 1) * u i₀` (`1 ≤ r`). -/
noncomputable def ellPhiFactor (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n) (r : ℕ) : ℂ :=
  -(-1 : ℂ) ^ r * q ^ ((2 * (n : ℤ) - 1) * ((r * (r - 1) / 2 : ℕ) : ℤ)) *
    t ^ (-(((n - 1) * r : ℕ) : ℤ)) *
    (ellipticQPochhammer (t * q ^ (1 - (r : ℤ))) p q (2 * r) /
      (ellipticQPochhammer q p q r * ellipticQPochhammer q p q (r - 1))) *
    (∏ j ∈ Finset.univ.erase i₀,
      (u i₀ / u j) ^ r *
        (ellipticQPochhammer (t * (u j / v i₀)) p q r /
          ellipticQPochhammer (u i₀ / u j) p q r)) *
    (∏ b ∈ Finset.univ.erase i₀,
      (v b / v i₀) ^ r *
        (ellipticQPochhammer (t * (u i₀ / v b)) p q r /
          ellipticQPochhammer (v b / v i₀) p q r))

/-- Definitional unfolding of `ellPhiFactor`. -/
theorem ellPhiFactor_def (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n) (r : ℕ) :
    ellPhiFactor p q t u v i₀ r =
      -(-1 : ℂ) ^ r * q ^ ((2 * (n : ℤ) - 1) * ((r * (r - 1) / 2 : ℕ) : ℤ)) *
        t ^ (-(((n - 1) * r : ℕ) : ℤ)) *
        (ellipticQPochhammer (t * q ^ (1 - (r : ℤ))) p q (2 * r) /
          (ellipticQPochhammer q p q r * ellipticQPochhammer q p q (r - 1))) *
        (∏ j ∈ Finset.univ.erase i₀,
          (u i₀ / u j) ^ r *
            (ellipticQPochhammer (t * (u j / v i₀)) p q r /
              ellipticQPochhammer (u i₀ / u j) p q r)) *
        (∏ b ∈ Finset.univ.erase i₀,
          (v b / v i₀) ^ r *
            (ellipticQPochhammer (t * (u i₀ / v b)) p q r /
              ellipticQPochhammer (v b / v i₀) p q r)) :=
  rfl

/-- Inversion-swap invariance `(u, v) ↦ (v⁻¹, u⁻¹)` of `ellPhiFactor`. -/
theorem ellPhiFactor_inv_swap (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n) (r : ℕ) :
    ellPhiFactor p q t (fun i ↦ (v i)⁻¹) (fun b ↦ (u b)⁻¹) i₀ r =
      ellPhiFactor p q t u v i₀ r := by
  rw [ellPhiFactor_def, ellPhiFactor_def]
  have h1 : (∏ j ∈ Finset.univ.erase i₀,
        ((v i₀)⁻¹ / (v j)⁻¹) ^ r *
          (ellipticQPochhammer (t * ((v j)⁻¹ / (u i₀)⁻¹)) p q r /
            ellipticQPochhammer ((v i₀)⁻¹ / (v j)⁻¹) p q r)) =
      ∏ b ∈ Finset.univ.erase i₀,
        (v b / v i₀) ^ r *
          (ellipticQPochhammer (t * (u i₀ / v b)) p q r /
            ellipticQPochhammer (v b / v i₀) p q r) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp only [inv_div_inv]
  have h2 : (∏ b ∈ Finset.univ.erase i₀,
        ((u b)⁻¹ / (u i₀)⁻¹) ^ r *
          (ellipticQPochhammer (t * ((v i₀)⁻¹ / (u b)⁻¹)) p q r /
            ellipticQPochhammer ((u b)⁻¹ / (u i₀)⁻¹) p q r)) =
      ∏ j ∈ Finset.univ.erase i₀,
        (u i₀ / u j) ^ r *
          (ellipticQPochhammer (t * (u j / v i₀)) p q r /
            ellipticQPochhammer (u i₀ / u j) p q r) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp only [inv_div_inv]
  rw [h1, h2]; ring

section EllipticLemma2

private noncomputable def ellPochRed (z p q : ℂ) (m r₀ : ℕ) : ℂ :=
  ∏ s ∈ (Finset.range m).erase r₀, TauCeti.qTheta p (q ^ s * z)

private theorem ellPoch_eq_mul_ellPochRed (z p q : ℂ) {m r₀ : ℕ} (hr₀ : r₀ < m) :
    ellipticQPochhammer z p q m =
      TauCeti.qTheta p (q ^ r₀ * z) * ellPochRed z p q m r₀ := by
  rw [ellipticQPochhammer_def, ellPochRed]
  exact (Finset.mul_prod_erase (Finset.range m) _ (Finset.mem_range.mpr hr₀)).symm

private theorem ellPochRed_neg_nat {p q : ℂ} (hq : q ≠ 0) {m r₀ : ℕ} (hr₀ : r₀ < m) :
    ellPochRed (q ^ (-(r₀ : ℤ))) p q m r₀ =
      (-1 : ℂ) ^ r₀ * (q ^ ((r₀ + 1) * r₀ / 2))⁻¹ *
        ellipticQPochhammer q p q r₀ * ellipticQPochhammer q p q (m - 1 - r₀) := by
  rw [ellPochRed, show (Finset.range m).erase r₀ = Finset.range r₀ ∪ Finset.Ico (r₀ + 1) m by
    ext s; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have hpre : (∏ s ∈ Finset.range r₀, TauCeti.qTheta p (q ^ s * q ^ (-(r₀ : ℤ)))) =
      (-1 : ℂ) ^ r₀ * (q ^ ((r₀ + 1) * r₀ / 2))⁻¹ * ellipticQPochhammer q p q r₀ := by
    rw [← ellipticQPochhammer_def]
    have hinv := ellipticQPochhammer_inv (z := q) (p := p) hq hq r₀
    have harg : q ^ (-(r₀ - 1 : ℤ)) * q⁻¹ = q ^ (-(r₀ : ℤ)) := by
      rw [← zpow_neg_one q, ← zpow_add₀ hq]; congr 1; ring
    have hpow : q⁻¹ ^ r₀ * q⁻¹ ^ (r₀ * (r₀ - 1) / 2) = (q ^ ((r₀ + 1) * r₀ / 2))⁻¹ := by
      rw [← pow_add, inv_pow]
      congr 2
      rcases r₀ with _ | r'
      · simp
      · simp only [Nat.add_sub_cancel]
        have hev : 2 ∣ (r' + 1) * r' := (Nat.even_mul_pred_self (r' + 1)).two_dvd
        have hev2 : 2 ∣ (r' + 1 + 1) * (r' + 1) := (Nat.even_mul_pred_self (r' + 1 + 1)).two_dvd
        have hmul2 : 2 * (r' + 1 + (r' + 1) * r' / 2) = 2 * ((r' + 1 + 1) * (r' + 1) / 2) := by
          rw [mul_add, Nat.mul_div_cancel' hev, Nat.mul_div_cancel' hev2]; ring
        omega
    rw [harg] at hinv; rw [hinv, ← hpow]; ring
  have hsuf : (∏ s ∈ Finset.Ico (r₀ + 1) m, TauCeti.qTheta p (q ^ s * q ^ (-(r₀ : ℤ)))) =
      ellipticQPochhammer q p q (m - 1 - r₀) := by
    rw [ellipticQPochhammer_def]
    refine Finset.prod_bij (fun s _ ↦ s - (r₀ + 1))
      (fun _ hs ↦ by rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega)
      (fun _ ha _ hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs ↦ by
        rw [Finset.mem_range] at hs
        exact ⟨r₀ + 1 + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun s hs ↦ by
        rw [Finset.mem_Ico] at hs; congr 1
        rw [← zpow_natCast q s, ← zpow_add₀ hq,
          show (s : ℤ) + -(r₀ : ℤ) = ((s - (r₀ + 1) : ℕ) : ℤ) + 1 by omega,
          zpow_add₀ hq, zpow_natCast, zpow_one]
  rw [hpre, hsuf, mul_assoc]

private noncomputable def ellTermURed (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) : ℂ :=
  (∏ i : Fin n, ellipticQPochhammer (q * t) p q (k i) / ellipticQPochhammer q p q (k i)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      ellipticQPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i) /
        ellipticQPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i)) *
    ∏ a : Fin n, ∏ j : Fin n,
      ellipticQPochhammer (t * (u j / v a)) p q (k j) /
        if a = i₀ ∧ j = i₀ then ellPochRed (u j / v a) p q (k j) r₀
        else ellipticQPochhammer (u j / v a) p q (k j)

private noncomputable def ellTermVRed (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) : ℂ :=
  (∏ a : Fin n, ellipticQPochhammer (q * t) p q (k a) / ellipticQPochhammer q p q (k a)) *
    (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      ellipticQPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b) /
        ellipticQPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b)) *
    ∏ a : Fin n, ∏ j : Fin n,
      ellipticQPochhammer (t * (u j / v a)) p q (k a) /
        if a = i₀ ∧ j = i₀ then ellPochRed (u j / v a) p q (k a) r₀
        else ellipticQPochhammer (u j / v a) p q (k a)

private theorem ellTermURed_inv_swap (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) :
    ellTermURed p q t (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) i₀ k r₀ =
      ellTermVRed p q t u v i₀ k r₀ := by
  rw [ellTermURed, ellTermVRed]; congr 1
  · congr 1
    have hcomm : ∀ (f : Fin n → Fin n → ℂ),
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
          ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j, f i j := fun f ↦ by
      have h1 : ∀ (i : Fin n) (g : Fin n → ℂ),
          (∏ j ∈ Finset.univ.erase i, g j) = ∏ j : Fin n, if j = i then 1 else g j := fun i g ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = i then 1 else g j)
          (Finset.mem_univ i)]
        simp only [↓reduceIte, one_mul]
        exact (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]).symm
      simp_rw [h1]; rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
    rw [hcomm]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [inv_div_inv]
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      simp only [inv_div_inv, and_comm]

private theorem ellTermU_eq_div_qTheta (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n)
    (k : Fin n → ℕ) {r₀ : ℕ} (hr₀ : r₀ < k i₀) :
    ellTermU p q t u v k =
      ellTermURed p q t u v i₀ k r₀ / TauCeti.qTheta p (q ^ r₀ * (u i₀ / v i₀)) := by
  rw [ellTermU_def, ellTermURed, mul_div_assoc]; congr 1
  set h1 : Fin n → Fin n → ℂ := fun a j ↦
    ellipticQPochhammer (t * (u j / v a)) p q (k j) / ellipticQPochhammer (u j / v a) p q (k j)
  set h2 : Fin n → Fin n → ℂ := fun a j ↦
    ellipticQPochhammer (t * (u j / v a)) p q (k j) /
      if a = i₀ ∧ j = i₀ then ellPochRed (u j / v a) p q (k j) r₀
      else ellipticQPochhammer (u j / v a) p q (k j)
  have hmain : h1 i₀ i₀ = h2 i₀ i₀ / TauCeti.qTheta p (q ^ r₀ * (u i₀ / v i₀)) := by
    dsimp only [h1, h2]; simp only [and_self, ↓reduceIte]
    rw [ellPoch_eq_mul_ellPochRed (u i₀ / v i₀) p q hr₀, div_div,
      mul_comm (ellPochRed (u i₀ / v i₀) p q (k i₀) r₀)]
  have hrest_j : ∏ j ∈ Finset.univ.erase i₀, h1 i₀ j = ∏ j ∈ Finset.univ.erase i₀, h2 i₀ j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [h1, h2, Finset.ne_of_mem_erase hj]
  have hrest_a : ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n, h1 a j =
      ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n, h2 a j :=
    Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun _ _ ↦ by
      simp [h1, h2, Finset.ne_of_mem_erase ha]
  rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n, h1 a j) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n, h2 a j) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (h1 i₀) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (h2 i₀) (Finset.mem_univ i₀), hmain, hrest_j, hrest_a]
  ring

private theorem ellTermV_eq_div_qTheta (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (i₀ : Fin n)
    (k : Fin n → ℕ) {r₀ : ℕ} (hr₀ : r₀ < k i₀) :
    ellTermV p q t u v k =
      ellTermVRed p q t u v i₀ k r₀ / TauCeti.qTheta p (q ^ r₀ * (u i₀ / v i₀)) := by
  rw [← ellTermU_inv_swap, ellTermU_eq_div_qTheta p q t _ _ i₀ k hr₀, ellTermURed_inv_swap,
    inv_div_inv]

private theorem split_prod_ell_i0 {n : ℕ} (i₀ : Fin n) (f : Fin n → ℂ)
    (g : Fin n → Fin n → ℂ) (h : Fin n → Fin n → ℂ) :
    (∏ a : Fin n, f a) * (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a, g a b) *
        (∏ a : Fin n, ∏ j : Fin n, h a j) =
      (f i₀ * h i₀ i₀) *
        (∏ b ∈ Finset.univ.erase i₀, g b i₀ * g i₀ b * h b i₀) *
        (∏ j ∈ Finset.univ.erase i₀, h i₀ j) *
        ((∏ a ∈ Finset.univ.erase i₀, f a) *
          (∏ a ∈ Finset.univ.erase i₀, ∏ b ∈ (Finset.univ.erase i₀).erase a, g a b) *
          (∏ a ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i₀, h a j)) := by
  set S := Finset.univ.erase i₀
  have hf : ∏ a : Fin n, f a = f i₀ * ∏ a ∈ S, f a :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have hg_a : ∀ a ∈ S, (∏ b ∈ Finset.univ.erase a, g a b) = g a i₀ * ∏ b ∈ S.erase a, g a b :=
    fun a ha ↦ by
      have hm : i₀ ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ i₀⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) (g a) hm,
        show (Finset.univ.erase a).erase i₀ = S.erase a by
          ext x; simp only [S, Finset.mem_erase]; tauto]
  have hg : (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a, g a b) =
      (∏ b ∈ S, g b i₀ * g i₀ b) * ∏ a ∈ S, ∏ b ∈ S.erase a, g a b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ b ∈ Finset.univ.erase a, g a b)
        (Finset.mem_univ i₀), Finset.prod_congr rfl hg_a, Finset.prod_mul_distrib]
    simp_rw [Finset.prod_mul_distrib]; ring
  have hh : (∏ a : Fin n, ∏ j : Fin n, h a j) =
      h i₀ i₀ * (∏ j ∈ S, h i₀ j) * (∏ b ∈ S, h b i₀) * ∏ a ∈ S, ∏ j ∈ S, h a j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n, h a j) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (h i₀) (Finset.mem_univ i₀),
      Finset.prod_congr rfl fun a _ ↦
        (Finset.mul_prod_erase Finset.univ (h a) (Finset.mem_univ i₀)).symm,
      Finset.prod_mul_distrib]; ring
  rw [hf, hg, hh]; simp_rw [Finset.prod_mul_distrib]; ring

private theorem ellTermVRed_eq_ellPhiFactor_mul {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b, v b ≠ 0)
    (huu : ∀ j ≠ i₀, ∀ s m : ℤ, q ^ s * (u i₀ / u j) ≠ p ^ m)
    (huv : ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u i₀ / v b) ≠ p ^ m)
    {k : Fin n → ℕ} {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k i₀)
    (hrel : v i₀ = q ^ (r - 1) * u i₀) :
    ellTermVRed p q t u v i₀ k (r - 1) =
      ellPhiFactor p q t u v i₀ r *
        ellTermV p q t (Function.update u i₀ (q ^ r * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - r)) := by
  set u' := Function.update u i₀ (q ^ r * u i₀)
  set v' := Function.update v i₀ (q⁻¹ * u i₀)
  set k' := Function.update k i₀ (k i₀ - r)
  set S := Finset.univ.erase i₀
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i₀
  have hk1 : k i₀ = r + (k i₀ - r) := (Nat.add_sub_cancel' hrk).symm
  have hu_div_v : u i₀ / v i₀ = q ^ (1 - (r : ℤ)) := by
    rw [hrel, div_mul_eq_div_div_swap, div_self (hu i₀), one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega
  have hu'_div_v' : u' i₀ / v' i₀ = q ^ (r + 1) := by
    simp only [u', v', Function.update_self]
    rw [mul_div_mul_right _ _ (hu i₀), div_inv_eq_mul, pow_succ]
  have hqq_ne : ∀ m : ℕ, ellipticQPochhammer q p q m ≠ 0 := fun m ↦
    ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
      rw [← pow_succ, ← zpow_natCast]
      exact hq_pow ((s + 1 : ℕ) : ℤ) (by omega) m'
  have hqr_ne : ∀ m : ℕ, ellipticQPochhammer (q ^ (r + 1)) p q m ≠ 0 := fun m ↦
    ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
      rw [← pow_add, ← zpow_natCast]
      exact hq_pow ((s + (r + 1) : ℕ) : ℤ) (by omega) m'
  have hsgn2 : (-1 : ℂ) ^ (r * 2) = 1 := by
    rw [mul_comm, pow_mul]; norm_num
  rw [ellTermVRed, ellTermV_def, split_prod_ell_i0 i₀, split_prod_ell_i0 i₀]
  have hite_b : ∀ b ∈ S,
      (ellipticQPochhammer (t * (u i₀ / v b)) p q (k b) /
        if b = i₀ ∧ i₀ = i₀ then ellPochRed (u i₀ / v b) p q (k b) (r - 1)
        else ellipticQPochhammer (u i₀ / v b) p q (k b)) =
      ellipticQPochhammer (t * (u i₀ / v b)) p q (k b) /
        ellipticQPochhammer (u i₀ / v b) p q (k b) := fun b hb ↦ by
    simp [Finset.ne_of_mem_erase hb]
  have hite_j : ∀ j ∈ S,
      (ellipticQPochhammer (t * (u j / v i₀)) p q (k i₀) /
        if i₀ = i₀ ∧ j = i₀ then ellPochRed (u j / v i₀) p q (k i₀) (r - 1)
        else ellipticQPochhammer (u j / v i₀) p q (k i₀)) =
      ellipticQPochhammer (t * (u j / v i₀)) p q (k i₀) /
        ellipticQPochhammer (u j / v i₀) p q (k i₀) := fun j hj ↦ by
    simp [Finset.ne_of_mem_erase hj]
  have hite_tail : ∀ a ∈ S, ∀ j ∈ S,
      (ellipticQPochhammer (t * (u j / v a)) p q (k a) /
        if a = i₀ ∧ j = i₀ then ellPochRed (u j / v a) p q (k a) (r - 1)
        else ellipticQPochhammer (u j / v a) p q (k a)) =
      ellipticQPochhammer (t * (u j / v a)) p q (k a) /
        ellipticQPochhammer (u j / v a) p q (k a) := fun a ha _ _ ↦ by
    simp [Finset.ne_of_mem_erase ha]
  rw [Finset.prod_congr rfl fun b hb ↦ by rw [hite_b b hb],
    Finset.prod_congr rfl hite_j,
    Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl (hite_tail a ha)]
  simp only [and_self, ↓reduceIte]
  have hdiag : (ellipticQPochhammer (q * t) p q (k i₀) / ellipticQPochhammer q p q (k i₀)) *
        (ellipticQPochhammer (t * (u i₀ / v i₀)) p q (k i₀) /
          ellPochRed (u i₀ / v i₀) p q (k i₀) (r - 1)) =
      (-(-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) *
        (ellipticQPochhammer (t * q ^ (1 - (r : ℤ))) p q (2 * r) /
          (ellipticQPochhammer q p q r * ellipticQPochhammer q p q (r - 1)))) *
        ((ellipticQPochhammer (q * t) p q (k' i₀) / ellipticQPochhammer q p q (k' i₀)) *
          (ellipticQPochhammer (t * (u' i₀ / v' i₀)) p q (k' i₀) /
            ellipticQPochhammer (u' i₀ / v' i₀) p q (k' i₀))) := by
    simp only [k', Function.update_self]
    rw [hu_div_v, hu'_div_v']
    have hnum_split : ellipticQPochhammer (q * t) p q (k i₀) *
          ellipticQPochhammer (t * q ^ (1 - (r : ℤ))) p q (k i₀) =
        ellipticQPochhammer (t * q ^ (1 - (r : ℤ))) p q (2 * r) *
          (ellipticQPochhammer (q * t) p q (k i₀ - r) *
            ellipticQPochhammer (t * q ^ (r + 1)) p q (k i₀ - r)) := by
      conv_lhs => rw [hk1, ellipticQPochhammer_add, ellipticQPochhammer_add]
      rw [show 2 * r = r + r by omega, ellipticQPochhammer_add]
      have h1 : q ^ r * (t * q ^ (1 - (r : ℤ))) = q * t := by
        rw [← zpow_natCast q r, mul_left_comm, ← zpow_add₀ hq,
          show (r : ℤ) + (1 - (r : ℤ)) = 1 by ring, zpow_one]; ring
      have h2 : q ^ r * (q * t) = t * q ^ (r + 1) := by rw [pow_succ]; ring
      rw [h1, h2]; ring
    have hden1 : ellipticQPochhammer q p q (k i₀) =
        ellipticQPochhammer q p q r * ellipticQPochhammer (q ^ (r + 1)) p q (k i₀ - r) := by
      conv_lhs => rw [hk1, ellipticQPochhammer_add]
      rw [pow_succ]
    have hden2 : ellPochRed (q ^ (1 - (r : ℤ))) p q (k i₀) (r - 1) =
        -(-1 : ℂ) ^ r * (q ^ (r * (r - 1) / 2))⁻¹ *
          ellipticQPochhammer q p q (r - 1) * ellipticQPochhammer q p q (k i₀ - r) := by
      rw [show (1 - (r : ℤ)) = -((r - 1 : ℕ) : ℤ) by omega,
        ellPochRed_neg_nat hq (by omega),
        show r - 1 + 1 = r by omega, show k i₀ - 1 - (r - 1) = k i₀ - r by omega,
        show (-1 : ℂ) ^ (r - 1) = -(-1 : ℂ) ^ r by
          nth_rw 2 [show r = (r - 1) + 1 by omega]; rw [pow_succ]; ring]
    have hd_r := hqq_ne r; have hd_r1 := hqq_ne (r - 1)
    have hd_kr := hqq_ne (k i₀ - r); have hd_qr := hqr_ne (k i₀ - r)
    have hpm_ne : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have hqp_ne : q ^ (r * (r - 1) / 2) ≠ 0 := pow_ne_zero _ hq
    rw [div_mul_div_comm, hnum_split, hden1, hden2]
    field_simp [hd_r, hd_r1, hd_kr, hd_qr, hpm_ne, hqp_ne]
    ring_nf; rw [hsgn2]; ring
  have hj_blk : (∏ j ∈ S,
        ellipticQPochhammer (t * (u j / v i₀)) p q (k i₀) /
          ellipticQPochhammer (u j / v i₀) p q (k i₀)) =
      ((-1 : ℂ) ^ (S.card * r) * (q ^ (r * (r - 1) / 2)) ^ S.card *
        ∏ j ∈ S, (u i₀ / u j) ^ r *
          (ellipticQPochhammer (t * (u j / v i₀)) p q r /
            ellipticQPochhammer (u i₀ / u j) p q r)) *
        ∏ j ∈ S,
          ellipticQPochhammer (t * (u' j / v' i₀)) p q (k' i₀) /
            ellipticQPochhammer (u' j / v' i₀) p q (k' i₀) := by
    have hpow_s : (-1 : ℂ) ^ (S.card * r) * (q ^ (r * (r - 1) / 2)) ^ S.card =
        ∏ _j ∈ S, ((-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ← pow_mul (-1 : ℂ),
        mul_comm r S.card]
    rw [hpow_s, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
    simp only [u', v', k', Function.update_self, Function.update_of_ne hji]
    have hshift : q ^ r * (u j / v i₀) = u j / (q⁻¹ * u i₀) := by
      rw [hrel]; field_simp [hq, hu i₀]
      nth_rw 1 [show r = r - 1 + 1 by omega]; rw [pow_succ]; ring
    have hshift_t : q ^ r * (t * (u j / v i₀)) = t * (u j / (q⁻¹ * u i₀)) := by
      rw [← mul_left_comm t, hshift]
    have hinv : ellipticQPochhammer (u j / v i₀) p q r =
        (-1 : ℂ) ^ r * ((u i₀ / u j) ^ r)⁻¹ * (q ^ (r * (r - 1) / 2))⁻¹ *
          ellipticQPochhammer (u i₀ / u j) p q r := by
      have h := ellipticQPochhammer_inv (z := u i₀ / u j) (p := p) hq
        (div_ne_zero (hu i₀) (hu j)) r
      have harg : q ^ (-(r - 1 : ℤ)) * (u i₀ / u j)⁻¹ = u j / v i₀ := by
        rw [hrel, inv_div, show -(r - 1 : ℤ) = -((r - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        field_simp [hq, hu i₀, hu j]
      rwa [harg, inv_pow, inv_pow] at h
    have hdu1 : ellipticQPochhammer (u i₀ / u j) p q r ≠ 0 :=
      ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
        rw [← zpow_natCast]; exact huu j hji (s : ℤ) m'
    have hdu2 : ellipticQPochhammer (u j / (q⁻¹ * u i₀)) p q (k i₀ - r) ≠ 0 :=
      ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
        intro heq
        have h1 : q ^ (-((s + 1 : ℕ) : ℤ)) * (u i₀ / u j) = p ^ (-m') := by
          have h2 : q ^ s * (u j / (q⁻¹ * u i₀)) =
              (q ^ (-((s + 1 : ℕ) : ℤ)) * (u i₀ / u j))⁻¹ := by
            rw [zpow_neg, zpow_natCast, pow_succ]; field_simp [hq, hu i₀, hu j]
          rw [h2, inv_eq_iff_eq_inv, ← zpow_neg] at heq
          exact heq
        exact huu j hji (-((s + 1 : ℕ) : ℤ)) (-m') h1
    nth_rw 1 [hk1]; nth_rw 2 [hk1]
    rw [ellipticQPochhammer_add, ellipticQPochhammer_add, hshift, hshift_t, hinv]
    have hpm_ne : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have hu_ne : (u i₀ / u j) ^ r ≠ 0 := pow_ne_zero r (div_ne_zero (hu i₀) (hu j))
    have hqp_ne : q ^ (r * (r - 1) / 2) ≠ 0 := pow_ne_zero _ hq
    field_simp [hdu1, hdu2, hpm_ne, hu_ne, hqp_ne]
    ring_nf; rw [hsgn2]; ring
  have hb_blk : (∏ b ∈ S,
        (ellipticQPochhammer (t⁻¹ * q ^ (-(k b : ℤ)) * (v b / v i₀)) p q (k i₀) /
          ellipticQPochhammer (q ^ (-(k b : ℤ)) * (v b / v i₀)) p q (k i₀)) *
          (ellipticQPochhammer (t⁻¹ * q ^ (-(k i₀ : ℤ)) * (v i₀ / v b)) p q (k b) /
            ellipticQPochhammer (q ^ (-(k i₀ : ℤ)) * (v i₀ / v b)) p q (k b)) *
          (ellipticQPochhammer (t * (u i₀ / v b)) p q (k b) /
            ellipticQPochhammer (u i₀ / v b) p q (k b))) =
      ((-1 : ℂ) ^ (S.card * r) * (q ^ (r * (r - 1) / 2)) ^ S.card *
        t ^ (-(((n - 1) * r : ℕ) : ℤ)) *
        ∏ b ∈ S, (v b / v i₀) ^ r *
          (ellipticQPochhammer (t * (u i₀ / v b)) p q r /
            ellipticQPochhammer (v b / v i₀) p q r)) *
        ∏ b ∈ S,
          (ellipticQPochhammer (t⁻¹ * q ^ (-(k' b : ℤ)) * (v' b / v' i₀)) p q (k' i₀) /
            ellipticQPochhammer (q ^ (-(k' b : ℤ)) * (v' b / v' i₀)) p q (k' i₀)) *
            (ellipticQPochhammer (t⁻¹ * q ^ (-(k' i₀ : ℤ)) * (v' i₀ / v' b)) p q (k' b) /
              ellipticQPochhammer (q ^ (-(k' i₀ : ℤ)) * (v' i₀ / v' b)) p q (k' b)) *
            (ellipticQPochhammer (t * (u' i₀ / v' b)) p q (k' b) /
              ellipticQPochhammer (u' i₀ / v' b) p q (k' b)) := by
    have hcard_S : S.card = n - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    have hpow_s : (-1 : ℂ) ^ (S.card * r) * (q ^ (r * (r - 1) / 2)) ^ S.card *
          t ^ (-(((n - 1) * r : ℕ) : ℤ)) =
        ∏ _b ∈ S, ((-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * t⁻¹ ^ r) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.prod_const, ← pow_mul (-1 : ℂ), mul_comm r S.card, ← pow_mul t⁻¹, hcard_S,
        mul_comm r (n - 1), inv_pow, ← zpow_natCast t, ← zpow_neg]
    rw [hpow_s, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hbi : b ≠ i₀ := Finset.ne_of_mem_erase hb
    simp only [u', v', k', Function.update_self, Function.update_of_ne hbi]
    have hmid : q ^ (-(k i₀ : ℤ)) * (v i₀ / v b) =
        q ^ (-((k i₀ - r : ℕ) : ℤ)) * (q⁻¹ * u i₀ / v b) := by
      have hexp : -(k i₀ : ℤ) + ((r - 1 : ℕ) : ℤ) = -((k i₀ - r : ℕ) : ℤ) + -1 := by
        rw [Nat.cast_sub hrk, Nat.cast_sub hr1]; push_cast; ring
      rw [hrel, ← mul_div_assoc, ← mul_assoc, ← zpow_natCast q (r - 1), ← zpow_add₀ hq,
        ← mul_div_assoc, ← mul_assoc, ← zpow_neg_one q, ← zpow_add₀ hq, hexp]
    have hmid_t : t⁻¹ * q ^ (-(k i₀ : ℤ)) * (v i₀ / v b) =
        t⁻¹ * q ^ (-((k i₀ - r : ℕ) : ℤ)) * (q⁻¹ * u i₀ / v b) := by
      rw [mul_assoc t⁻¹, hmid, ← mul_assoc]
    have hshift_v : q ^ r * (q ^ (-(k b : ℤ)) * (v b / v i₀)) =
        q ^ (-(k b : ℤ)) * (v b / (q⁻¹ * u i₀)) := by
      rw [hrel]; field_simp [hq, hu i₀, hv b]
      rw [← pow_succ, Nat.sub_add_cancel hr1]
    have hshift_vt : q ^ r * (t⁻¹ * q ^ (-(k b : ℤ)) * (v b / v i₀)) =
        t⁻¹ * q ^ (-(k b : ℤ)) * (v b / (q⁻¹ * u i₀)) := by
      rw [mul_assoc t⁻¹, ← mul_left_comm t⁻¹, hshift_v, ← mul_assoc]
    have hdiv_inv : ellipticQPochhammer (t⁻¹ * q ^ (-(k b : ℤ)) * (v b / v i₀)) p q r /
          ellipticQPochhammer (q ^ (-(k b : ℤ)) * (v b / v i₀)) p q r =
        t⁻¹ ^ r *
          (ellipticQPochhammer (q ^ (k b) * (t * (u i₀ / v b))) p q r /
            ellipticQPochhammer (q ^ (k b) * (u i₀ / v b)) p q r) := by
      have h := ellipticQPochhammer_div_inv (a := t) (z := q ^ (k b) * (u i₀ / v b)) (p := p) ht
        (mul_ne_zero (pow_ne_zero _ hq) (div_ne_zero (hu i₀) (hv b))) hq r
      have ha1 : q ^ (-(r - 1 : ℤ)) * (t * (q ^ (k b) * (u i₀ / v b)))⁻¹ =
          t⁻¹ * q ^ (-(k b : ℤ)) * (v b / v i₀) := by
        rw [hrel, mul_inv, mul_inv, inv_div, ← zpow_natCast q (k b), ← zpow_neg,
          show -(r - 1 : ℤ) = -((r - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        field_simp [hq, ht, hu i₀, hv b]
      have ha2 : q ^ (-(r - 1 : ℤ)) * (q ^ (k b) * (u i₀ / v b))⁻¹ =
          q ^ (-(k b : ℤ)) * (v b / v i₀) := by
        rw [hrel, mul_inv, inv_div, ← zpow_natCast q (k b), ← zpow_neg,
          show -(r - 1 : ℤ) = -((r - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        field_simp [hq, hu i₀, hv b]
      have ha3 : t * (q ^ (k b) * (u i₀ / v b)) = q ^ (k b) * (t * (u i₀ / v b)) := by ring
      rwa [ha1, ha2, ha3] at h
    have hcomb_t : ellipticQPochhammer (q ^ (k b) * (t * (u i₀ / v b))) p q r *
          ellipticQPochhammer (t * (u i₀ / v b)) p q (k b) =
        ellipticQPochhammer (t * (u i₀ / v b)) p q r *
          ellipticQPochhammer (t * (q ^ r * u i₀ / v b)) p q (k b) := by
      rw [mul_comm, ← ellipticQPochhammer_add, add_comm (k b) r, ellipticQPochhammer_add,
        show q ^ r * (t * (u i₀ / v b)) = t * (q ^ r * u i₀ / v b) by ring]
    have hcomb_1 : ellipticQPochhammer (q ^ (k b) * (u i₀ / v b)) p q r *
          ellipticQPochhammer (u i₀ / v b) p q (k b) =
        ellipticQPochhammer (u i₀ / v b) p q r *
          ellipticQPochhammer (q ^ r * u i₀ / v b) p q (k b) := by
      rw [mul_comm, ← ellipticQPochhammer_add, add_comm (k b) r, ellipticQPochhammer_add,
        mul_div_assoc]
    have hinv_vb : ellipticQPochhammer (v b / v i₀) p q r =
        (-1 : ℂ) ^ r * (v b / v i₀) ^ r * q ^ (r * (r - 1) / 2) *
          ellipticQPochhammer (u i₀ / v b) p q r := by
      have h := ellipticQPochhammer_inv (z := u i₀ / v b) (p := p) hq
        (div_ne_zero (hu i₀) (hv b)) r
      have harg : q ^ (-(r - 1 : ℤ)) * (u i₀ / v b)⁻¹ = v b / v i₀ := by
        rw [hrel, inv_div, show -(r - 1 : ℤ) = -((r - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
        field_simp [hq, hu i₀, hv b]
      have hpow_v : (u i₀ / v b)⁻¹ ^ r * q⁻¹ ^ (r * (r - 1) / 2) =
          (v b / v i₀) ^ r * q ^ (r * (r - 1) / 2) := by
        have hv_eq : (u i₀ / v b)⁻¹ = q ^ (r - 1) * (v b / v i₀) := by
          rw [hrel, inv_div]; field_simp [hq, hu i₀, hv b]
        rw [hv_eq, mul_pow, mul_right_comm _ ((v b / v i₀) ^ r), mul_comm _ ((v b / v i₀) ^ r)]
        congr 1
        rw [← pow_mul, inv_pow, ← zpow_natCast q, ← zpow_natCast q, ← zpow_neg,
          ← zpow_add₀ hq]
        congr 1
        have hev : 2 ∣ r * (r - 1) := (Nat.even_mul_pred_self r).two_dvd
        have hmul2 : 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hev
        push_cast at hmul2 ⊢
        linarith
      rw [harg, mul_assoc ((-1 : ℂ) ^ r), hpow_v] at h
      simpa only [← mul_assoc] using h
    have hd_uv : ellipticQPochhammer (u i₀ / v b) p q r ≠ 0 :=
      ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
        rw [← zpow_natCast]; exact huv b hbi (s : ℤ) m'
    have hd_qruv : ellipticQPochhammer (q ^ r * u i₀ / v b) p q (k b) ≠ 0 :=
      ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
        rw [mul_div_assoc, ← mul_assoc, ← pow_add, ← zpow_natCast]
        exact huv b hbi ((s + r : ℕ) : ℤ) m'
    nth_rw 1 [hk1]; nth_rw 2 [hk1]
    rw [ellipticQPochhammer_add, ellipticQPochhammer_add, hshift_v, hshift_vt, hmid, hmid_t,
      mul_div_mul_comm, hdiv_inv]
    set M_tail := (ellipticQPochhammer (t⁻¹ * q ^ (-(k b : ℤ)) * (v b / (q⁻¹ * u i₀))) p q
        (k i₀ - r) /
      ellipticQPochhammer (q ^ (-(k b : ℤ)) * (v b / (q⁻¹ * u i₀))) p q (k i₀ - r)) *
      (ellipticQPochhammer (t⁻¹ * q ^ (-((k i₀ - r : ℕ) : ℤ)) * (q⁻¹ * u i₀ / v b)) p q (k b) /
        ellipticQPochhammer (q ^ (-((k i₀ - r : ℕ) : ℤ)) * (q⁻¹ * u i₀ / v b)) p q (k b))
    have hfront : t⁻¹ ^ r *
          (ellipticQPochhammer (q ^ (k b) * (t * (u i₀ / v b))) p q r /
            ellipticQPochhammer (q ^ (k b) * (u i₀ / v b)) p q r) *
          (ellipticQPochhammer (t * (u i₀ / v b)) p q (k b) /
            ellipticQPochhammer (u i₀ / v b) p q (k b)) =
        ((-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * t⁻¹ ^ r *
          ((v b / v i₀) ^ r * (ellipticQPochhammer (t * (u i₀ / v b)) p q r /
            ellipticQPochhammer (v b / v i₀) p q r))) *
          (ellipticQPochhammer (t * (q ^ r * u i₀ / v b)) p q (k b) /
            ellipticQPochhammer (q ^ r * u i₀ / v b) p q (k b)) := by
      rw [mul_assoc (t⁻¹ ^ r), div_mul_div_comm, hcomb_t, hcomb_1, hinv_vb]
      have hpm_ne : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have hvb_ne : (v b / v i₀) ^ r ≠ 0 := pow_ne_zero r (div_ne_zero (hv b) (hv i₀))
      have hqp_ne : q ^ (r * (r - 1) / 2) ≠ 0 := pow_ne_zero _ hq
      field_simp [hd_uv, hd_qruv, hpm_ne, hvb_ne, hqp_ne]
    calc (t⁻¹ ^ r *
            (ellipticQPochhammer (q ^ (k b) * (t * (u i₀ / v b))) p q r /
              ellipticQPochhammer (q ^ (k b) * (u i₀ / v b)) p q r) *
            (ellipticQPochhammer (t⁻¹ * q ^ (-(k b : ℤ)) * (v b / (q⁻¹ * u i₀))) p q (k i₀ - r) /
              ellipticQPochhammer (q ^ (-(k b : ℤ)) * (v b / (q⁻¹ * u i₀))) p q (k i₀ - r))) *
          (ellipticQPochhammer (t⁻¹ * q ^ (-((k i₀ - r : ℕ) : ℤ)) * (q⁻¹ * u i₀ / v b)) p q (k b) /
            ellipticQPochhammer (q ^ (-((k i₀ - r : ℕ) : ℤ)) * (q⁻¹ * u i₀ / v b)) p q (k b)) *
          (ellipticQPochhammer (t * (u i₀ / v b)) p q (k b) /
            ellipticQPochhammer (u i₀ / v b) p q (k b))
        = (t⁻¹ ^ r *
            (ellipticQPochhammer (q ^ (k b) * (t * (u i₀ / v b))) p q r /
              ellipticQPochhammer (q ^ (k b) * (u i₀ / v b)) p q r) *
            (ellipticQPochhammer (t * (u i₀ / v b)) p q (k b) /
              ellipticQPochhammer (u i₀ / v b) p q (k b))) * M_tail := by dsimp [M_tail]; ring
      _ = _ := by rw [hfront]; dsimp [M_tail]; ring
  have htail : (∏ a ∈ S, ellipticQPochhammer (q * t) p q (k a) / ellipticQPochhammer q p q (k a)) *
        (∏ a ∈ S, ∏ b ∈ S.erase a,
          ellipticQPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b) /
            ellipticQPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b)) *
        (∏ a ∈ S, ∏ j ∈ S,
          ellipticQPochhammer (t * (u j / v a)) p q (k a) /
            ellipticQPochhammer (u j / v a) p q (k a)) =
      (∏ a ∈ S, ellipticQPochhammer (q * t) p q (k' a) / ellipticQPochhammer q p q (k' a)) *
        (∏ a ∈ S, ∏ b ∈ S.erase a,
          ellipticQPochhammer (t⁻¹ * q ^ (-(k' a : ℤ)) * (v' a / v' b)) p q (k' b) /
            ellipticQPochhammer (q ^ (-(k' a : ℤ)) * (v' a / v' b)) p q (k' b)) *
        (∏ a ∈ S, ∏ j ∈ S,
          ellipticQPochhammer (t * (u' j / v' a)) p q (k' a) /
            ellipticQPochhammer (u' j / v' a) p q (k' a)) := by
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun a ha ↦ by simp [k', Finset.ne_of_mem_erase ha])
      (Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ by
        simp [v', k', Finset.ne_of_mem_erase ha,
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)]))
      (Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j hj ↦ by
        simp [u', v', k', Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hj])
  rw [hdiag, hb_blk, hj_blk, htail, ellPhiFactor_def]
  have hsgn_S : (-1 : ℂ) ^ (S.card * r) * (-1 : ℂ) ^ (S.card * r) = 1 := by
    rw [← mul_pow]; norm_num
  have hq_tot : q ^ (r * (r - 1) / 2) *
        (q ^ (r * (r - 1) / 2)) ^ S.card * (q ^ (r * (r - 1) / 2)) ^ S.card =
      q ^ ((2 * (n : ℤ) - 1) * ((r * (r - 1) / 2 : ℕ) : ℤ)) := by
    have hcard_S : (S.card : ℤ) = (n : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn1, Nat.cast_one]
    rw [← pow_mul, ← zpow_natCast q, ← zpow_natCast q, ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1; push_cast; rw [hcard_S]; ring
  set C1 := ellipticQPochhammer (t * q ^ (1 - (r : ℤ))) p q (2 * r) /
    (ellipticQPochhammer q p q r * ellipticQPochhammer q p q (r - 1))
  set Pj := ∏ j ∈ S, (u i₀ / u j) ^ r *
    (ellipticQPochhammer (t * (u j / v i₀)) p q r / ellipticQPochhammer (u i₀ / u j) p q r)
  set Pb := ∏ b ∈ S, (v b / v i₀) ^ r *
    (ellipticQPochhammer (t * (u i₀ / v b)) p q r / ellipticQPochhammer (v b / v i₀) p q r)
  set Qp := q ^ (r * (r - 1) / 2)
  calc _ = ((-1 : ℂ) ^ (S.card * r) * (-1 : ℂ) ^ (S.card * r)) *
        (-(-1 : ℂ) ^ r * (Qp * Qp ^ S.card * Qp ^ S.card) *
          t ^ (-(((n - 1) * r : ℕ) : ℤ)) * C1 * Pj * Pb) *
        (((ellipticQPochhammer (q * t) p q (k' i₀) / ellipticQPochhammer q p q (k' i₀)) *
          (ellipticQPochhammer (t * (u' i₀ / v' i₀)) p q (k' i₀) /
            ellipticQPochhammer (u' i₀ / v' i₀) p q (k' i₀))) *
        (∏ b ∈ S,
          (ellipticQPochhammer (t⁻¹ * q ^ (-(k' b : ℤ)) * (v' b / v' i₀)) p q (k' i₀) /
            ellipticQPochhammer (q ^ (-(k' b : ℤ)) * (v' b / v' i₀)) p q (k' i₀)) *
            (ellipticQPochhammer (t⁻¹ * q ^ (-(k' i₀ : ℤ)) * (v' i₀ / v' b)) p q (k' b) /
              ellipticQPochhammer (q ^ (-(k' i₀ : ℤ)) * (v' i₀ / v' b)) p q (k' b)) *
            (ellipticQPochhammer (t * (u' i₀ / v' b)) p q (k' b) /
              ellipticQPochhammer (u' i₀ / v' b) p q (k' b))) *
        (∏ j ∈ S,
          ellipticQPochhammer (t * (u' j / v' i₀)) p q (k' i₀) /
            ellipticQPochhammer (u' j / v' i₀) p q (k' i₀)) *
        ((∏ a ∈ S, ellipticQPochhammer (q * t) p q (k' a) / ellipticQPochhammer q p q (k' a)) *
          (∏ a ∈ S, ∏ b ∈ S.erase a,
            ellipticQPochhammer (t⁻¹ * q ^ (-(k' a : ℤ)) * (v' a / v' b)) p q (k' b) /
              ellipticQPochhammer (q ^ (-(k' a : ℤ)) * (v' a / v' b)) p q (k' b)) *
          (∏ a ∈ S, ∏ j ∈ S,
            ellipticQPochhammer (t * (u' j / v' a)) p q (k' a) /
              ellipticQPochhammer (u' j / v' a) p q (k' a)))) := by ring
    _ = _ := by rw [hsgn_S, one_mul, hq_tot]

private theorem ellTermURed_eq_ellPhiFactor_mul {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b, v b ≠ 0)
    (huu : ∀ j ≠ i₀, ∀ s m : ℤ, q ^ s * (u i₀ / u j) ≠ p ^ m)
    (hvv : ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (v b / v i₀) ≠ p ^ m)
    {k : Fin n → ℕ} {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k i₀)
    (hrel : v i₀ = q ^ (r - 1) * u i₀) :
    ellTermURed p q t u v i₀ k (r - 1) =
      ellPhiFactor p q t u v i₀ r *
        ellTermU p q t (Function.update u i₀ (q ^ r * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - r)) := by
  let u_inv : Fin n → ℂ := fun a ↦ (v a)⁻¹
  let v_inv : Fin n → ℂ := fun i ↦ (u i)⁻¹
  have hrel_inv : v_inv i₀ = q ^ (r - 1) * u_inv i₀ := by
    dsimp only [u_inv, v_inv]; rw [hrel, mul_inv]; field_simp [pow_ne_zero _ hq, hu i₀]
  have huu_inv : ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u_inv i₀ / u_inv b) ≠ p ^ m := fun b hb s m ↦ by
    simpa only [u_inv, inv_div_inv] using hvv b hb s m
  have huv_inv : ∀ j ≠ i₀, ∀ s m : ℤ, q ^ s * (u_inv i₀ / v_inv j) ≠ p ^ m :=
    fun j hj s m heq ↦ by
      have h1 : q ^ (((r - 1 : ℕ) : ℤ) - s) * (u i₀ / u j) = p ^ (-m) := by
        have h2 : q ^ s * (u_inv i₀ / v_inv j) =
            (q ^ (((r - 1 : ℕ) : ℤ) - s) * (u i₀ / u j))⁻¹ := by
          dsimp only [u_inv, v_inv]; rw [inv_div_inv, hrel, zpow_sub₀ hq, zpow_natCast]
          field_simp [hq, zpow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀, hu j]
        rw [h2, inv_eq_iff_eq_inv, ← zpow_neg] at heq; exact heq
      exact huu j hj (((r - 1 : ℕ) : ℤ) - s) (-m) h1
  have hv_red := ellTermVRed_eq_ellPhiFactor_mul hp hq ht hq_pow
    (fun a ↦ inv_ne_zero (hv a)) (fun i ↦ inv_ne_zero (hu i))
    huu_inv huv_inv hr1 hrk hrel_inv (k := k)
  have hswap_red : ellTermVRed p q t u_inv v_inv i₀ k (r - 1) =
      ellTermURed p q t u v i₀ k (r - 1) := by
    rw [← ellTermURed_inv_swap]; simp only [u_inv, v_inv, inv_inv]
  have hswap_phi : ellPhiFactor p q t u_inv v_inv i₀ r = ellPhiFactor p q t u v i₀ r :=
    ellPhiFactor_inv_swap p q t u v i₀ r
  have hupd_u : (fun i ↦ (Function.update v_inv i₀ (q⁻¹ * u_inv i₀) i)⁻¹) =
      Function.update u i₀ (q ^ r * u i₀) := by
    ext i; by_cases hi : i = i₀
    · rw [hi]; dsimp only [u_inv, v_inv]
      simp only [Function.update_self, hrel, mul_inv, inv_inv]
      rw [show q ^ r = q * q ^ (r - 1) by
        nth_rw 1 [show r = (r - 1) + 1 by omega]; rw [pow_succ']]
      ring
    · simp [v_inv, hi]
  have hupd_v : (fun a ↦ (Function.update u_inv i₀ (q ^ r * u_inv i₀) a)⁻¹) =
      Function.update v i₀ (q⁻¹ * u i₀) := by
    ext a; by_cases ha : a = i₀
    · rw [ha]; dsimp only [u_inv]
      simp only [Function.update_self, hrel]
      field_simp [hq, pow_ne_zero r hq, pow_ne_zero (r - 1) hq, hu i₀]
      rw [← pow_succ, Nat.sub_add_cancel hr1]
    · simp [u_inv, ha]
  have hswap_term : ellTermV p q t (Function.update u_inv i₀ (q ^ r * u_inv i₀))
        (Function.update v_inv i₀ (q⁻¹ * u_inv i₀)) (Function.update k i₀ (k i₀ - r)) =
      ellTermU p q t (Function.update u i₀ (q ^ r * u i₀))
        (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - r)) := by
    rw [← ellTermU_inv_swap, hupd_u, hupd_v]
  rw [← hswap_red, hv_red, hswap_phi, hswap_term]

private theorem ellPoch_analyticAt_comp {p q z₀ : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ ellipticQPochhammer (g z) p q k) z₀ :=
  (analyticAt_ellipticQPochhammer hp hq hg0 k).fun_comp hg

private theorem ellPochRed_analyticAt_comp {p q z₀ : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) (k r₀ : ℕ) :
    AnalyticAt ℂ (fun z ↦ ellPochRed (g z) p q k r₀) z₀ := by
  dsimp only [ellPochRed]
  refine Finset.analyticAt_fun_prod _ fun s _ ↦ ?_
  exact AnalyticAt.fun_comp (g := TauCeti.qTheta p) (f := fun z ↦ q ^ s * g z)
    ((TauCeti.differentiableOn_qTheta hp).analyticAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero (pow_ne_zero s hq) hg0)))
    (analyticAt_const.fun_mul hg)

private theorem analyticAt_ellTermURed_mixed {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (_hv : ∀ b ≠ i₀, v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (_huv : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    (k : Fin n → ℕ) {r : ℕ} (_hr1 : 1 ≤ r) :
    AnalyticAt ℂ
      (fun z ↦ ellTermURed p q t u (Function.update v i₀ z) i₀ k (r - 1))
      (q ^ (r - 1) * u i₀) := by
  let z₀ := q ^ (r - 1) * u i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (hu i₀)
  have hu_z₀ : u i₀ / z₀ = q ^ (-((r - 1 : ℕ) : ℤ)) := by
    dsimp only [z₀]; rw [div_mul_eq_div_div_swap, div_self (hu i₀), one_div,
      ← zpow_natCast, ← zpow_neg]
  dsimp only [ellTermURed]
  refine (analyticAt_const.fun_mul analyticAt_const).fun_mul ?_
  refine Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
  by_cases ha : a = i₀
  · rw [ha]
    have hg : AnalyticAt ℂ (fun z : ℂ ↦ u j / z) z₀ := analyticAt_const.fun_div analyticAt_id hz₀
    have hg0 : u j / z₀ ≠ 0 := div_ne_zero (hu j) hz₀
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦ ellipticQPochhammer (t * (u j / z)) p q (k j)) z₀ := by
      by_cases ht0 : t = 0
      · simp only [ht0, zero_mul]; exact analyticAt_const
      · exact ellPoch_analyticAt_comp hp hq (analyticAt_const.fun_mul hg) (mul_ne_zero ht0 hg0) _
    by_cases hj : j = i₀
    · rw [hj]
      simp only [Function.update_self, and_self, ↓reduceIte]
      have hden_ne : ellPochRed (u i₀ / z₀) p q (k i₀) (r - 1) ≠ 0 := by
        dsimp only [ellPochRed]; rw [hu_z₀, Finset.prod_ne_zero_iff]
        intro s hs; rw [Finset.mem_erase] at hs
        refine TauCeti.qTheta_ne_zero hp fun m' ↦ ?_
        rw [← zpow_natCast q s, ← zpow_add₀ hq]
        exact hq_pow ((s : ℤ) + -((r - 1 : ℕ) : ℤ)) (by omega) m'
      have hg_i0 : AnalyticAt ℂ (fun z : ℂ ↦ u i₀ / z) z₀ :=
        analyticAt_const.fun_div analyticAt_id hz₀
      have hg0_i0 : u i₀ / z₀ ≠ 0 := div_ne_zero (hu i₀) hz₀
      have hnum_i0 : AnalyticAt ℂ
          (fun z : ℂ ↦ ellipticQPochhammer (t * (u i₀ / z)) p q (k i₀)) z₀ := by
        simpa only [hj] using hnum
      exact hnum_i0.fun_div (ellPochRed_analyticAt_comp hp hq hg_i0 hg0_i0 (k i₀) (r - 1)) hden_ne
    · simp only [Function.update_self, hj, and_false, ↓reduceIte]
      have hden_ne : ellipticQPochhammer (u j / z₀) p q (k j) ≠ 0 :=
        ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
          have hrew : q ^ s * (u j / z₀) = q ^ ((s : ℤ) - ((r - 1 : ℕ) : ℤ)) * (u j / u i₀) := by
            dsimp only [z₀]; rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
            field_simp [hq, pow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀]
          rw [hrew]; exact huu j i₀ hj _ m'
      exact hnum.fun_div (ellPoch_analyticAt_comp hp hq hg hg0 (k j)) hden_ne
  · simp only [Function.update_of_ne ha, ha, false_and, ↓reduceIte]
    exact analyticAt_const

private theorem analyticAt_ellTermVRed_mixed {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b ≠ i₀, v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (huv : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    (k : Fin n → ℕ) {r : ℕ} (_hr1 : 1 ≤ r) :
    AnalyticAt ℂ
      (fun z ↦ ellTermVRed p q t u (Function.update v i₀ z) i₀ k (r - 1))
      (q ^ (r - 1) * u i₀) := by
  let z₀ := q ^ (r - 1) * u i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (hu i₀)
  have hu_z₀ : u i₀ / z₀ = q ^ (-((r - 1 : ℕ) : ℤ)) := by
    dsimp only [z₀]; rw [div_mul_eq_div_div_swap, div_self (hu i₀), one_div,
      ← zpow_natCast, ← zpow_neg]
  have hp2_an : AnalyticAt ℂ (fun z ↦ ∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      ellipticQPochhammer
        (t⁻¹ * q ^ (-(k a : ℤ)) * (Function.update v i₀ z a / Function.update v i₀ z b)) p q (k b) /
      ellipticQPochhammer
        (q ^ (-(k a : ℤ)) * (Function.update v i₀ z a / Function.update v i₀ z b)) p q (k b))
      z₀ := by
    refine Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun b hb ↦ ?_
    have hab : b ≠ a := Finset.ne_of_mem_erase hb
    by_cases ha : a = i₀
    · have hbi : b ≠ i₀ := ha ▸ hab
      rw [ha]
      simp_rw [Function.update_self, Function.update_of_ne hbi]
      have hg : AnalyticAt ℂ (fun z : ℂ ↦ q ^ (-(k i₀ : ℤ)) * (z / v b)) z₀ :=
        analyticAt_const.fun_mul (analyticAt_id.fun_div analyticAt_const (hv b hbi))
      have hg0 : q ^ (-(k i₀ : ℤ)) * (z₀ / v b) ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hz₀ (hv b hbi))
      have hnum : AnalyticAt ℂ
          (fun z : ℂ ↦ ellipticQPochhammer (t⁻¹ * q ^ (-(k i₀ : ℤ)) * (z / v b)) p q (k b)) z₀ := by
        by_cases ht0 : t = 0
        · simp only [ht0, inv_zero, zero_mul]; exact analyticAt_const
        · have heq : ∀ z : ℂ, t⁻¹ * q ^ (-(k i₀ : ℤ)) * (z / v b) =
              t⁻¹ * (q ^ (-(k i₀ : ℤ)) * (z / v b)) := fun _ ↦ by ring
          simp_rw [heq]
          exact ellPoch_analyticAt_comp hp hq (analyticAt_const.fun_mul hg)
            (mul_ne_zero (inv_ne_zero ht0) hg0) _
      have hden_ne : ellipticQPochhammer (q ^ (-(k i₀ : ℤ)) * (z₀ / v b)) p q (k b) ≠ 0 :=
        ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
          have hrew : q ^ s * (q ^ (-(k i₀ : ℤ)) * (z₀ / v b)) =
              q ^ ((s : ℤ) - (k i₀ : ℤ) + ((r - 1 : ℕ) : ℤ)) * (u i₀ / v b) := by
            dsimp only [z₀]; rw [zpow_neg, zpow_add₀ hq, zpow_sub₀ hq, zpow_natCast, zpow_natCast,
              zpow_natCast]
            field_simp [hq, pow_ne_zero (k i₀) hq, hv b hbi]
          rw [hrew]; exact huv i₀ b hbi _ m'
      exact hnum.fun_div (ellPoch_analyticAt_comp hp hq hg hg0 (k b)) hden_ne
    · by_cases hb0 : b = i₀
      · rw [hb0]
        simp_rw [Function.update_of_ne ha, Function.update_self]
        have hg : AnalyticAt ℂ (fun z : ℂ ↦ q ^ (-(k a : ℤ)) * (v a / z)) z₀ :=
          analyticAt_const.fun_mul (analyticAt_const.fun_div analyticAt_id hz₀)
        have hg0 : q ^ (-(k a : ℤ)) * (v a / z₀) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero (hv a ha) hz₀)
        have hnum : AnalyticAt ℂ
            (fun z : ℂ ↦ ellipticQPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / z)) p q (k i₀))
            z₀ := by
          by_cases ht0 : t = 0
          · simp only [ht0, inv_zero, zero_mul]; exact analyticAt_const
          · have heq : ∀ z : ℂ, t⁻¹ * q ^ (-(k a : ℤ)) * (v a / z) =
                t⁻¹ * (q ^ (-(k a : ℤ)) * (v a / z)) := fun _ ↦ by ring
            simp_rw [heq]
            exact ellPoch_analyticAt_comp hp hq (analyticAt_const.fun_mul hg)
              (mul_ne_zero (inv_ne_zero ht0) hg0) _
        have hden_ne : ellipticQPochhammer (q ^ (-(k a : ℤ)) * (v a / z₀)) p q (k i₀) ≠ 0 :=
          ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
            intro heq
            have h1 : q ^ ((k a : ℤ) + ((r - 1 : ℕ) : ℤ) - (s : ℤ)) * (u i₀ / v a) = p ^ (-m') := by
              have h2 : q ^ s * (q ^ (-(k a : ℤ)) * (v a / z₀)) =
                  (q ^ ((k a : ℤ) + ((r - 1 : ℕ) : ℤ) - (s : ℤ)) * (u i₀ / v a))⁻¹ := by
                dsimp only [z₀]
                rw [zpow_sub₀ hq, zpow_add₀ hq, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
                field_simp [hq, pow_ne_zero s hq, pow_ne_zero (k a) hq, pow_ne_zero (r - 1) hq,
                  hu i₀, hv a ha]
              rw [h2, inv_eq_iff_eq_inv, ← zpow_neg] at heq
              exact heq
            exact huv i₀ a ha _ (-m') h1
        exact hnum.fun_div (ellPoch_analyticAt_comp hp hq hg hg0 (k i₀)) hden_ne
      · simp_rw [Function.update_of_ne ha, Function.update_of_ne hb0]
        exact analyticAt_const
  have hp3_an : AnalyticAt ℂ (fun z ↦ ∏ a : Fin n, ∏ j : Fin n,
      ellipticQPochhammer (t * (u j / Function.update v i₀ z a)) p q (k a) /
        if a = i₀ ∧ j = i₀ then ellPochRed (u j / Function.update v i₀ z a) p q (k a) (r - 1)
        else ellipticQPochhammer (u j / Function.update v i₀ z a) p q (k a)) z₀ := by
    refine Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
    by_cases ha : a = i₀
    · rw [ha]
      have hg : AnalyticAt ℂ (fun z : ℂ ↦ u j / z) z₀ := analyticAt_const.fun_div analyticAt_id hz₀
      have hg0 : u j / z₀ ≠ 0 := div_ne_zero (hu j) hz₀
      have hnum : AnalyticAt ℂ (fun z : ℂ ↦ ellipticQPochhammer (t * (u j / z)) p q (k i₀)) z₀ := by
        by_cases ht0 : t = 0
        · simp only [ht0, zero_mul]; exact analyticAt_const
        · exact ellPoch_analyticAt_comp hp hq (analyticAt_const.fun_mul hg) (mul_ne_zero ht0 hg0) _
      by_cases hj : j = i₀
      · rw [hj]
        simp only [Function.update_self, and_self, ↓reduceIte]
        have hden_ne : ellPochRed (u i₀ / z₀) p q (k i₀) (r - 1) ≠ 0 := by
          dsimp only [ellPochRed]; rw [hu_z₀, Finset.prod_ne_zero_iff]
          intro s hs; rw [Finset.mem_erase] at hs
          refine TauCeti.qTheta_ne_zero hp fun m' ↦ ?_
          rw [← zpow_natCast q s, ← zpow_add₀ hq]
          exact hq_pow ((s : ℤ) + -((r - 1 : ℕ) : ℤ)) (by omega) m'
        have hg_i0 : AnalyticAt ℂ (fun z : ℂ ↦ u i₀ / z) z₀ :=
          analyticAt_const.fun_div analyticAt_id hz₀
        have hg0_i0 : u i₀ / z₀ ≠ 0 := div_ne_zero (hu i₀) hz₀
        have hnum_i0 : AnalyticAt ℂ
            (fun z : ℂ ↦ ellipticQPochhammer (t * (u i₀ / z)) p q (k i₀)) z₀ := by
          simpa only [hj] using hnum
        exact hnum_i0.fun_div (ellPochRed_analyticAt_comp hp hq hg_i0 hg0_i0 (k i₀) (r - 1)) hden_ne
      · simp only [Function.update_self, hj, and_false, ↓reduceIte]
        have hden_ne : ellipticQPochhammer (u j / z₀) p q (k i₀) ≠ 0 :=
          ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
            have hrew : q ^ s * (u j / z₀) = q ^ ((s : ℤ) - ((r - 1 : ℕ) : ℤ)) * (u j / u i₀) := by
              dsimp only [z₀]; rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
              field_simp [hq, pow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀]
            rw [hrew]; exact huu j i₀ hj _ m'
        exact hnum.fun_div (ellPoch_analyticAt_comp hp hq hg hg0 (k i₀)) hden_ne
    · simp only [Function.update_of_ne ha, ha, false_and, ↓reduceIte]
      exact analyticAt_const
  dsimp only [ellTermVRed]
  exact (analyticAt_const.fun_mul hp2_an).fun_mul hp3_an

private theorem sum_filter_ge_sub_eq {n K r : ℕ} (i₀ : Fin n) (f : (Fin n → ℕ) → ℂ) :
    ∑ k ∈ (weakCompositions n K).filter (fun k ↦ r ≤ k i₀),
        f (Function.update k i₀ (k i₀ - r)) =
      if r ≤ K then ∑ m ∈ weakCompositions n (K - r), f m else 0 := by
  by_cases hrK : r ≤ K
  · simp only [hrK, ↓reduceIte]
    refine Finset.sum_bij (fun k _ ↦ Function.update k i₀ (k i₀ - r))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hkW, hrk⟩ := Finset.mem_filter.mp hk
      rw [mem_weakCompositions] at hkW ⊢
      have h1 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ (Function.update k i₀ (k i₀ - r))
        (Finset.mem_univ i₀)
      simp only [Function.update_self] at h2
      have h3 : ∑ x ∈ Finset.univ.erase i₀, Function.update k i₀ (k i₀ - r) x =
          ∑ x ∈ Finset.univ.erase i₀, k x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
      omega
    · obtain ⟨_, hr1⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨_, hr2⟩ := Finset.mem_filter.mp hk₂
      ext i; by_cases hi : i = i₀
      · subst hi; have := congrFun h i; simp only [Function.update_self] at this; omega
      · have := congrFun h i; simpa [hi] using this
    · rw [mem_weakCompositions] at hm
      refine ⟨Function.update m i₀ (m i₀ + r), Finset.mem_filter.mpr ⟨?_, by simp⟩, ?_⟩
      · rw [mem_weakCompositions]
        have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)
        have h2 := Finset.add_sum_erase Finset.univ (Function.update m i₀ (m i₀ + r))
          (Finset.mem_univ i₀)
        simp only [Function.update_self] at h2
        have h3 : ∑ x ∈ Finset.univ.erase i₀, Function.update m i₀ (m i₀ + r) x =
            ∑ x ∈ Finset.univ.erase i₀, m x :=
          Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        omega
      · ext i; by_cases hi : i = i₀ <;> simp [hi]
  · simp only [hrK, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hkW, hrk⟩ := Finset.mem_filter.mp hk
    have hle : k i₀ ≤ K := (mem_weakCompositions.mp hkW) ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega

private theorem hasDerivAt_qTheta_const_div {p z₀ : ℂ} (hp : ‖p‖ < 1) (hz₀ : z₀ ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ TauCeti.qTheta p (z₀ / z))
      (z₀⁻¹ * (∏' m : ℕ, (1 - p ^ (m + 1))) ^ 2) z₀ := by
  have hdiv : HasDerivAt (fun z : ℂ ↦ z₀ / z) (-z₀⁻¹) z₀ := by
    have h1 := (hasDerivAt_inv hz₀).const_mul z₀
    have heq : (fun z : ℂ ↦ z₀ * z⁻¹) = fun z ↦ z₀ / z := by ext z; rw [div_eq_mul_inv]
    have hd : z₀ * -(z₀ ^ 2)⁻¹ = -z₀⁻¹ := by field_simp [hz₀]
    rwa [heq, hd] at h1
  have hcomp := (TauCeti.hasDerivAt_qTheta_one hp).comp_of_eq z₀ hdiv (div_self hz₀).symm
  exact hcomp.congr_deriv (by ring)

private theorem ellSumU_mixed_decomp {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n K : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b ≠ i₀, v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (_hvv : ∀ a ≠ i₀, ∀ b ≠ i₀, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    ∃ R_U N_U : ℂ → ℂ,
      AnalyticAt ℂ R_U (q ^ (r - 1) * u i₀) ∧
      AnalyticAt ℂ N_U (q ^ (r - 1) * u i₀) ∧
      N_U (q ^ (r - 1) * u i₀) =
        ellPhiFactor p q t u (Function.update v i₀ (q ^ (r - 1) * u i₀)) i₀ r *
          ellSumU p q t n (K - r) (Function.update u i₀ (q ^ r * u i₀))
            (Function.update v i₀ (q⁻¹ * u i₀)) ∧
      ∀ᶠ z in 𝓝[≠] (q ^ (r - 1) * u i₀),
        ellSumU p q t n K u (Function.update v i₀ z) =
          R_U z + N_U z / TauCeti.qTheta p ((q ^ (r - 1) * u i₀) / z) := by
  let z₀ := q ^ (r - 1) * u i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (hu i₀)
  let W_lt := (weakCompositions n K).filter (fun k ↦ k i₀ < r)
  let W_ge := (weakCompositions n K).filter (fun k ↦ r ≤ k i₀)
  let R_U : ℂ → ℂ := fun z ↦ ∑ k ∈ W_lt, ellTermU p q t u (Function.update v i₀ z) k
  let N_U : ℂ → ℂ := fun z ↦ ∑ k ∈ W_ge, ellTermURed p q t u (Function.update v i₀ z) i₀ k (r - 1)
  have hR_an : AnalyticAt ℂ R_U z₀ := by
    refine Finset.analyticAt_fun_sum W_lt fun k hk ↦ ?_
    have hkr : k i₀ < r := (Finset.mem_filter.mp hk).2
    simp_rw [ellTermU_def]
    refine (analyticAt_const.fun_mul analyticAt_const).fun_mul
      (Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun j _ ↦ ?_)
    by_cases ha : a = i₀
    · rw [ha]; simp_rw [Function.update_self]
      have hg : AnalyticAt ℂ (fun z : ℂ ↦ u j / z) z₀ := analyticAt_const.fun_div analyticAt_id hz₀
      have hg0 : u j / z₀ ≠ 0 := div_ne_zero (hu j) hz₀
      have hnum : AnalyticAt ℂ (fun z : ℂ ↦ ellipticQPochhammer (t * (u j / z)) p q (k j)) z₀ :=
        ellPoch_analyticAt_comp hp hq (analyticAt_const.fun_mul hg) (mul_ne_zero ht hg0) _
      have hden_ne : ellipticQPochhammer (u j / z₀) p q (k j) ≠ 0 :=
        ellipticQPochhammer_ne_zero hp fun s hs m' ↦ by
          by_cases hj : j = i₀
          · rw [hj]
            have hs_lt : s < r - 1 := by rw [hj] at hs; omega
            have hrew : q ^ s * (u i₀ / z₀) = q ^ ((s : ℤ) - ((r - 1 : ℕ) : ℤ)) := by
              dsimp only [z₀]; rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
              field_simp [hq, pow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀]
            rw [hrew]; exact hq_pow _ (by omega) m'
          · have hrew : q ^ s * (u j / z₀) = q ^ ((s : ℤ) - ((r - 1 : ℕ) : ℤ)) * (u j / u i₀) := by
              dsimp only [z₀]; rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
              field_simp [hq, pow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀]
            rw [hrew]; exact huu j i₀ hj _ m'
      exact hnum.fun_div (ellPoch_analyticAt_comp hp hq hg hg0 (k j)) hden_ne
    · simp_rw [Function.update_of_ne ha]; exact analyticAt_const
  have hN_an : AnalyticAt ℂ N_U z₀ :=
    Finset.analyticAt_fun_sum W_ge fun k _ ↦
      analyticAt_ellTermURed_mixed hp hq hq_pow hu hv huu huv k hr1
  have hN_val : N_U z₀ =
      ellPhiFactor p q t u (Function.update v i₀ z₀) i₀ r *
        ellSumU p q t n (K - r) (Function.update u i₀ (q ^ r * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) := by
    dsimp only [N_U]
    have hv_z₀ : ∀ b, Function.update v i₀ z₀ b ≠ 0 := fun b ↦ by
      by_cases hb : b = i₀
      · rw [hb]; simpa using hz₀
      · simpa [hb] using hv b hb
    have hvv_z₀ : ∀ b ≠ i₀, ∀ s m : ℤ,
        q ^ s * (Function.update v i₀ z₀ b / Function.update v i₀ z₀ i₀) ≠ p ^ m :=
      fun b hb s m heq ↦ by
        simp only [Function.update_self, Function.update_of_ne hb] at heq
        have h1 : q ^ (((r - 1 : ℕ) : ℤ) - s) * (u i₀ / v b) = p ^ (-m) := by
          have h2 : q ^ s * (v b / z₀) = (q ^ (((r - 1 : ℕ) : ℤ) - s) * (u i₀ / v b))⁻¹ := by
            dsimp only [z₀]; rw [zpow_sub₀ hq, zpow_natCast]
            field_simp [hq, zpow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀, hv b hb]
          rw [h2, inv_eq_iff_eq_inv, ← zpow_neg] at heq; exact heq
        exact huv i₀ b hb _ (-m) h1
    have hcongr : ∑ k ∈ W_ge, ellTermURed p q t u (Function.update v i₀ z₀) i₀ k (r - 1) =
        ∑ k ∈ W_ge, ellPhiFactor p q t u (Function.update v i₀ z₀) i₀ r *
          ellTermU p q t (Function.update u i₀ (q ^ r * u i₀))
            (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - r)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hrk : r ≤ k i₀ := (Finset.mem_filter.mp hk).2
        have h1 := ellTermURed_eq_ellPhiFactor_mul hp hq ht hq_pow hu hv_z₀
          (fun j hj ↦ huu i₀ j hj.symm) hvv_z₀ hr1 hrk (by simp [z₀]) (k := k)
        simpa only [Function.update_idem] using h1
    rw [hcongr, ← Finset.mul_sum, sum_filter_ge_sub_eq i₀]
    simp [hrK, ellSumU_def]
  refine ⟨R_U, N_U, hR_an, hN_an, hN_val, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hz ↦ hz] with z _
  rw [ellSumU_def, ← Finset.sum_filter_add_sum_filter_not (weakCompositions n K) (fun k ↦ k i₀ < r)]
  have hnot_eq : (weakCompositions n K).filter (fun k ↦ ¬ k i₀ < r) = W_ge := by
    ext k; simp only [W_ge, Finset.mem_filter, not_lt]
  rw [hnot_eq]; congr 1; dsimp only [N_U]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hrk : r - 1 < k i₀ := by have := (Finset.mem_filter.mp hk).2; omega
  rw [ellTermU_eq_div_qTheta p q t u (Function.update v i₀ z) i₀ k hrk]
  simp only [Function.update_self, mul_div_assoc]

private theorem ellSumV_mixed_decomp {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n K : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b ≠ i₀, v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (_hvv : ∀ a ≠ i₀, ∀ b ≠ i₀, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    ∃ R_V N_V : ℂ → ℂ,
      AnalyticAt ℂ R_V (q ^ (r - 1) * u i₀) ∧
      AnalyticAt ℂ N_V (q ^ (r - 1) * u i₀) ∧
      N_V (q ^ (r - 1) * u i₀) =
        ellPhiFactor p q t u (Function.update v i₀ (q ^ (r - 1) * u i₀)) i₀ r *
          ellSumV p q t n (K - r) (Function.update u i₀ (q ^ r * u i₀))
            (Function.update v i₀ (q⁻¹ * u i₀)) ∧
      ∀ᶠ z in 𝓝[≠] (q ^ (r - 1) * u i₀),
        ellSumV p q t n K u (Function.update v i₀ z) =
          R_V z + N_V z / TauCeti.qTheta p ((q ^ (r - 1) * u i₀) / z) := by
  let z₀ := q ^ (r - 1) * u i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (hu i₀)
  let W_lt := (weakCompositions n K).filter (fun k ↦ k i₀ < r)
  let W_ge := (weakCompositions n K).filter (fun k ↦ r ≤ k i₀)
  let R_V : ℂ → ℂ := fun z ↦ ∑ k ∈ W_lt, ellTermV p q t u (Function.update v i₀ z) k
  let N_V : ℂ → ℂ := fun z ↦ ∑ k ∈ W_ge, ellTermVRed p q t u (Function.update v i₀ z) i₀ k (r - 1)
  have hR_an : AnalyticAt ℂ R_V z₀ := by
    refine Finset.analyticAt_fun_sum W_lt fun k hk ↦ ?_
    have hkr : k i₀ < r := (Finset.mem_filter.mp hk).2
    let u_inv : Fin n → ℂ := fun a ↦ (v a)⁻¹
    let v_inv : Fin n → ℂ := fun i ↦ (u i)⁻¹
    have hana_u := ellTermU_analyticAt_of_ne (p := p) (q := q) (t := t) (u := u_inv)
      (v := v_inv) (i₁ := i₀) hp hq (fun b hb ↦ inv_ne_zero (hv b hb))
      (fun i ↦ inv_ne_zero (hu i)) (k := k) (z := z₀⁻¹) (inv_ne_zero hz₀)
      (fun b hb ↦ ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
        intro heq
        have h1 : q ^ ((k b : ℤ) + ((r - 1 : ℕ) : ℤ) - (s : ℤ)) * (u i₀ / v b) = p ^ (-m') := by
          have h2 : q ^ s * (q ^ (-(k b : ℤ)) * (z₀⁻¹ / u_inv b)) =
              (q ^ ((k b : ℤ) + ((r - 1 : ℕ) : ℤ) - (s : ℤ)) * (u i₀ / v b))⁻¹ := by
            dsimp only [u_inv, z₀]
            rw [zpow_sub₀ hq, zpow_add₀ hq, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
            field_simp [hq, pow_ne_zero s hq, pow_ne_zero (k b) hq, pow_ne_zero (r - 1) hq,
              hu i₀, hv b hb]
          rw [h2, inv_eq_iff_eq_inv, ← zpow_neg] at heq; exact heq
        exact huv i₀ b hb _ (-m') h1)
      (fun b hb ↦ ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
        have hrew : q ^ s * (q ^ (-(k i₀ : ℤ)) * (u_inv b / z₀⁻¹)) =
            q ^ ((s : ℤ) - (k i₀ : ℤ) + ((r - 1 : ℕ) : ℤ)) * (u i₀ / v b) := by
          dsimp only [u_inv, z₀]; rw [zpow_neg, zpow_add₀ hq, zpow_sub₀ hq, zpow_natCast,
            zpow_natCast, zpow_natCast]
          field_simp [hq, pow_ne_zero (k i₀) hq, hv b hb]
        rw [hrew]; exact huv i₀ b hb _ m')
      (fun j ↦ ellipticQPochhammer_ne_zero hp fun s hs m' ↦ by
        by_cases hj : j = i₀
        · rw [hj]
          have hrew : q ^ s * (z₀⁻¹ / v_inv i₀) = q ^ ((s : ℤ) - ((r - 1 : ℕ) : ℤ)) := by
            dsimp only [v_inv, z₀]; rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
            field_simp [hq, pow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀]
          rw [hrew]; exact hq_pow _ (by omega) m'
        · have hrew : q ^ s * (z₀⁻¹ / v_inv j) =
              q ^ ((s : ℤ) - ((r - 1 : ℕ) : ℤ)) * (u j / u i₀) := by
            dsimp only [v_inv, z₀]; rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]
            field_simp [hq, pow_ne_zero s hq, pow_ne_zero (r - 1) hq, hu i₀, hu j]
          rw [hrew]; exact huu j i₀ hj _ m')
    have hcomp := hana_u.fun_comp (analyticAt_id.inv hz₀)
    have hfun : (fun z : ℂ ↦ ellTermU p q t (Function.update u_inv i₀ z⁻¹) v_inv k) =
        fun z ↦ ellTermV p q t u (Function.update v i₀ z) k := by
      ext z; rw [← ellTermU_inv_swap]
      have hupd : (fun a ↦ (Function.update v i₀ z a)⁻¹) = Function.update u_inv i₀ z⁻¹ := by
        ext a; by_cases ha : a = i₀ <;> simp [u_inv, ha]
      rw [hupd]
    rwa [hfun] at hcomp
  have hN_an : AnalyticAt ℂ N_V z₀ :=
    Finset.analyticAt_fun_sum W_ge fun k _ ↦
      analyticAt_ellTermVRed_mixed hp hq hq_pow hu hv huu huv k hr1
  have hN_val : N_V z₀ =
      ellPhiFactor p q t u (Function.update v i₀ z₀) i₀ r *
        ellSumV p q t n (K - r) (Function.update u i₀ (q ^ r * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) := by
    dsimp only [N_V]
    have hv_z₀ : ∀ b, Function.update v i₀ z₀ b ≠ 0 := fun b ↦ by
      by_cases hb : b = i₀
      · rw [hb]; simpa using hz₀
      · simpa [hb] using hv b hb
    have hcongr : ∑ k ∈ W_ge, ellTermVRed p q t u (Function.update v i₀ z₀) i₀ k (r - 1) =
        ∑ k ∈ W_ge, ellPhiFactor p q t u (Function.update v i₀ z₀) i₀ r *
          ellTermV p q t (Function.update u i₀ (q ^ r * u i₀))
            (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - r)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hrk : r ≤ k i₀ := (Finset.mem_filter.mp hk).2
        have h1 := ellTermVRed_eq_ellPhiFactor_mul hp hq ht hq_pow hu hv_z₀
          (fun j hj ↦ huu i₀ j hj.symm)
          (fun b hb s m ↦ by simpa [hb] using huv i₀ b hb s m)
          hr1 hrk (by simp [z₀]) (k := k)
        simpa only [Function.update_idem] using h1
    rw [hcongr, ← Finset.mul_sum, sum_filter_ge_sub_eq i₀]
    simp [hrK, ellSumV_def]
  refine ⟨R_V, N_V, hR_an, hN_an, hN_val, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hz ↦ hz] with z _
  rw [ellSumV_def, ← Finset.sum_filter_add_sum_filter_not (weakCompositions n K) (fun k ↦ k i₀ < r)]
  have hnot_eq : (weakCompositions n K).filter (fun k ↦ ¬ k i₀ < r) = W_ge := by
    ext k; simp only [W_ge, Finset.mem_filter, not_lt]
  rw [hnot_eq]; congr 1; dsimp only [N_V]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hrk : r - 1 < k i₀ := by have := (Finset.mem_filter.mp hk).2; omega
  rw [ellTermV_eq_div_qTheta p q t u (Function.update v i₀ z) i₀ k hrk]
  simp only [Function.update_self, mul_div_assoc]

/-- **Elliptic Lemma 2 (`\label{lemmap2}` elliptic analog, `v`-residue)**: residue recursion for
`z ↦ ellSumU p q t n K u (Function.update v i₀ z)` and `ellSumV` at `z₀ = q ^ (r - 1) * u i₀`
(`1 ≤ r ≤ K`). -/
theorem ell_lemmap2_residue_v {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n K : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b ≠ i₀, v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hvv : ∀ a ≠ i₀, ∀ b ≠ i₀, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    let z₀ := q ^ (r - 1) * u i₀
    let c := (z₀ / (∏' m : ℕ, (1 - p ^ (m + 1))) ^ 2) *
      ellPhiFactor p q t u (Function.update v i₀ z₀) i₀ r
    Tendsto (fun z ↦ (z - z₀) * ellSumU p q t n K u (Function.update v i₀ z))
        (𝓝[≠] z₀)
        (𝓝 (c * ellSumU p q t n (K - r) (Function.update u i₀ (q ^ r * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)))) ∧
      Tendsto (fun z ↦ (z - z₀) * ellSumV p q t n K u (Function.update v i₀ z))
        (𝓝[≠] z₀)
        (𝓝 (c * ellSumV p q t n (K - r) (Function.update u i₀ (q ^ r * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)))) := by
  intro z₀ c
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (hu i₀)
  have hd := hasDerivAt_qTheta_const_div hp hz₀
  have hd_ne : z₀⁻¹ * (∏' m : ℕ, (1 - p ^ (m + 1))) ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero hz₀) (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hp))
  have hslope_inv : Tendsto (fun z : ℂ ↦ (z - z₀) / TauCeti.qTheta p (z₀ / z))
      (𝓝[≠] z₀) (𝓝 (z₀ / (∏' m : ℕ, (1 - p ^ (m + 1))) ^ 2)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).inv₀ hd_ne
    have hinv_eq : (z₀⁻¹ * (∏' m : ℕ, (1 - p ^ (m + 1))) ^ 2)⁻¹ =
        z₀ / (∏' m : ℕ, (1 - p ^ (m + 1))) ^ 2 := by
      rw [mul_inv, inv_inv, div_eq_mul_inv]
    rw [hinv_eq] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [slope_def_field, div_self hz₀]
  have helper : ∀ {f R N : ℂ → ℂ} {val : ℂ},
      AnalyticAt ℂ R z₀ → AnalyticAt ℂ N z₀ → N z₀ = ellPhiFactor p q t u
        (Function.update v i₀ z₀) i₀ r * val →
      (∀ᶠ z in 𝓝[≠] z₀, f z = R z + N z / TauCeti.qTheta p (z₀ / z)) →
      Tendsto (fun z ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 (c * val)) := by
    intro f R N val hR hN hN0 heq
    have hR0 : Tendsto (fun z ↦ (z - z₀) * R z) (𝓝[≠] z₀) (𝓝 0) := by
      have hc : ContinuousAt (fun z ↦ (z - z₀) * R z) z₀ :=
        (continuousAt_id.sub continuousAt_const).mul hR.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hN_lim : Tendsto (fun z ↦ ((z - z₀) / TauCeti.qTheta p (z₀ / z)) * N z)
        (𝓝[≠] z₀) (𝓝 (c * val)) := by
      have hmul := hslope_inv.mul (hN.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [hN0, ← mul_assoc] at hmul; exact hmul
    have hsum := hR0.add hN_lim; rw [zero_add] at hsum
    refine hsum.congr' (heq.mono fun z hz ↦ ?_)
    dsimp only; rw [hz]; ring
  obtain ⟨R_U, N_U, hRU, hNU, hNU0, heqU⟩ :=
    ellSumU_mixed_decomp hp hq ht hq_pow hu hv huu hvv huv hr1 hrK (K := K)
  obtain ⟨R_V, N_V, hRV, hNV, hNV0, heqV⟩ :=
    ellSumV_mixed_decomp hp hq ht hq_pow hu hv huu hvv huv hr1 hrK (K := K)
  exact ⟨helper hRU hNU hNU0 heqU, helper hRV hNV hNV0 heqV⟩

/-- **Elliptic Lemma 2 (`\label{lemmap2}` elliptic analog, `u`-residue)**: residue equality of
`ellDiffW` in `u i₀` at `z₀ = q ^ (1 - (r : ℤ)) * v i₀` (`1 ≤ r ≤ K`), deduced via
`ellDiffW_inv_swap`. -/
theorem ell_lemmap2_residue_u {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n K : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ j ≠ i₀, u j ≠ 0) (hv : ∀ b, v b ≠ 0)
    (huu : ∀ i ≠ i₀, ∀ j ≠ i₀, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hvv : ∀ a b, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ j ≠ i₀, ∀ b, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K)
    (hsub : ellDiffW p q t n (K - r)
      (Function.update u i₀ (q * v i₀)) (Function.update v i₀ (q ^ (-(r : ℤ)) * v i₀)) = 0) :
    Tendsto (fun z ↦ (z - q ^ (1 - (r : ℤ)) * v i₀) *
        ellDiffW p q t n K (Function.update u i₀ z) v)
      (𝓝[≠] (q ^ (1 - (r : ℤ)) * v i₀)) (𝓝 0) := by
  let u_inv : Fin n → ℂ := fun a ↦ (v a)⁻¹
  let v_inv : Fin n → ℂ := fun i ↦ (u i)⁻¹
  let w₀ := q ^ (1 - (r : ℤ)) * v i₀
  have hw₀ : w₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (hv i₀)
  have hw₀_inv : w₀⁻¹ = q ^ (r - 1) * u_inv i₀ := by
    dsimp only [w₀, u_inv]
    rw [mul_inv, ← zpow_neg, show -(1 - (r : ℤ)) = ((r - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hres := ell_lemmap2_residue_v (u := u_inv) (v := v_inv) (i₀ := i₀) (K := K)
    hp hq ht hq_pow (fun b ↦ inv_ne_zero (hv b)) (fun j hj ↦ inv_ne_zero (hu j hj))
    (fun a b hab s m ↦ by simpa only [u_inv, inv_div_inv] using hvv b a hab.symm s m)
    (fun i hi j hj hij s m ↦ by simpa only [v_inv, inv_div_inv] using huu j hj i hi hij.symm s m)
    (fun b j hj s m ↦ by simpa only [u_inv, v_inv, inv_div_inv] using huv j hj b s m)
    hr1 hrK
  have hdiff_res := hres.1.sub hres.2
  have hupd1 : (fun i ↦ (Function.update v_inv i₀ (q⁻¹ * u_inv i₀) i)⁻¹) =
      Function.update u i₀ (q * v i₀) := by
    ext i; by_cases hi : i = i₀
    · rw [hi]; simp [u_inv]; ring
    · simp [v_inv, hi]
  have hupd2 : (fun a ↦ (Function.update u_inv i₀ (q ^ r * u_inv i₀) a)⁻¹) =
      Function.update v i₀ (q ^ (-(r : ℤ)) * v i₀) := by
    ext a; by_cases ha : a = i₀
    · rw [ha]; simp [u_inv, zpow_neg, zpow_natCast]; ring
    · simp [u_inv, ha]
  have hsub_inv : ellSumU p q t n (K - r) (Function.update u_inv i₀ (q ^ r * u_inv i₀))
        (Function.update v_inv i₀ (q⁻¹ * u_inv i₀)) =
      ellSumV p q t n (K - r) (Function.update u_inv i₀ (q ^ r * u_inv i₀))
        (Function.update v_inv i₀ (q⁻¹ * u_inv i₀)) := by
    have h1 := ellDiffW_inv_swap p q t n (K - r)
      (Function.update u_inv i₀ (q ^ r * u_inv i₀)) (Function.update v_inv i₀ (q⁻¹ * u_inv i₀))
    rw [hupd1, hupd2, hsub] at h1
    exact sub_eq_zero.mp (neg_eq_zero.mp h1.symm)
  rw [hsub_inv, sub_self] at hdiff_res
  have htend_inv : Tendsto Inv.inv (𝓝[≠] w₀) (𝓝[≠] (q ^ (r - 1) * u_inv i₀)) := by
    rw [← hw₀_inv]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨(continuousAt_inv₀ hw₀).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz hinv ↦ hz (inv_inj.mp hinv)⟩
  have hcomp := hdiff_res.comp htend_inv
  have hratio : Tendsto (fun z : ℂ ↦ z * w₀) (𝓝[≠] w₀) (𝓝 (w₀ * w₀)) :=
    (continuousAt_id.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hratio.mul hcomp
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall fun _ hz ↦ hz,
    (nhdsWithin_le_nhds : 𝓝[≠] w₀ ≤ 𝓝 w₀) (isOpen_compl_singleton.mem_nhds hw₀)] with z _ hz0
  dsimp only [Function.comp_apply]
  have hswap : ellSumU p q t n K u_inv (Function.update v_inv i₀ z⁻¹) -
        ellSumV p q t n K u_inv (Function.update v_inv i₀ z⁻¹) =
      -ellDiffW p q t n K (Function.update u i₀ z) v := by
    have h := ellDiffW_inv_swap p q t n K (Function.update u i₀ z) v
    have hupd : (fun i ↦ (Function.update u i₀ z i)⁻¹) = Function.update v_inv i₀ z⁻¹ := by
      ext i; by_cases hi : i = i₀ <;> simp [v_inv, hi]
    rwa [hupd, ellDiffW_def] at h
  simp_rw [← mul_sub]
  rw [hswap, ← hw₀_inv, show q ^ (1 - (r : ℤ)) * v i₀ = w₀ from rfl]
  have hz0' : z ≠ 0 := hz0
  have hsub_inv' : z⁻¹ - w₀⁻¹ = (w₀ - z) / (z * w₀) := by field_simp [hz0', hw₀]
  rw [hsub_inv']; field_simp [hz0', hw₀]; ring

/-- Analytic extension of `z ↦ ellDiffW p q t n K u (Function.update v i₀ z)` across the mixed
singularity `p ^ m * (q ^ (r - 1) * u i₀)` (`1 ≤ r ≤ K`) when the shifted `(K - r)` difference
vanishes. -/
theorem ellDiffW_analyticAt_extension_mixed {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (hq : q ≠ 0) (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) {n K : ℕ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ i, u i ≠ 0) (hv : ∀ b ≠ i₀, v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hvv : ∀ a ≠ i₀, ∀ b ≠ i₀, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ j, ∀ b ≠ i₀, ∀ s m : ℤ, q ^ s * (u j / v b) ≠ p ^ m)
    (m : ℤ) {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K)
    (hsub : ellDiffW p q t n (K - r)
      (Function.update u i₀ (q ^ r * u i₀)) (Function.update v i₀ (q⁻¹ * u i₀)) = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (p ^ m * (q ^ (r - 1) * u i₀)) ∧
      ∀ᶠ z in 𝓝[≠] (p ^ m * (q ^ (r - 1) * u i₀)),
        ellDiffW p q t n K u (Function.update v i₀ z) = G z := by
  let z₀ := q ^ (r - 1) * u i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (hu i₀)
  have hbase : ∃ G₀ : ℂ → ℂ, AnalyticAt ℂ G₀ z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, ellDiffW p q t n K u (Function.update v i₀ z) = G₀ z := by
    obtain ⟨R_U, N_U, hRU, hNU, hNU0, heqU⟩ :=
      ellSumU_mixed_decomp hp hq ht hq_pow hu hv huu hvv huv hr1 hrK (K := K)
    obtain ⟨R_V, N_V, hRV, hNV, hNV0, heqV⟩ :=
      ellSumV_mixed_decomp hp hq ht hq_pow hu hv huu hvv huv hr1 hrK (K := K)
    let H : ℂ → ℂ := fun z ↦ N_U z - N_V z
    let D : ℂ → ℂ := fun z ↦ TauCeti.qTheta p (z₀ / z)
    have hH_an : AnalyticAt ℂ H z₀ := hNU.fun_sub hNV
    have hD_an : AnalyticAt ℂ D z₀ :=
      ((TauCeti.differentiableOn_qTheta hp).analyticAt
        (isOpen_compl_singleton.mem_nhds one_ne_zero)).fun_comp_of_eq
        (analyticAt_const.fun_div analyticAt_id hz₀) (div_self hz₀)
    have hD_deriv_ne : deriv D z₀ ≠ 0 := by
      rw [(hasDerivAt_qTheta_const_div hp hz₀).deriv]
      exact mul_ne_zero (inv_ne_zero hz₀) (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hp))
    have hH0 : H z₀ = 0 := by
      dsimp only [H]; rw [hNU0, hNV0, ← mul_sub, ← ellDiffW_def, hsub, mul_zero]
    have hD0 : D z₀ = 0 := by dsimp only [D]; simp [div_self hz₀]
    refine ⟨fun z ↦ (R_U z - R_V z) + dslope H z₀ z / dslope D z₀ z,
      (hRU.fun_sub hRV).fun_add ((hH_an.dslope z₀).fun_div (hD_an.dslope z₀)
        (by simpa only [dslope_same] using hD_deriv_ne)), ?_⟩
    filter_upwards [heqU, heqV, eventually_nhdsWithin_of_forall fun _ hz ↦ hz] with z hzU hzV hzz0
    rw [ellDiffW_def, hzU, hzV, dslope_of_ne H hzz0, dslope_of_ne D hzz0,
      slope_def_field, slope_def_field, hH0, hD0, sub_zero, sub_zero,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr hzz0)]
    dsimp only [H, D]; ring
  rcases hbase with ⟨G₀, hG₀_an, hG₀_eq⟩
  let z₀' := p ^ m * z₀
  have hval : p ^ (-m) * z₀' = z₀ := by
    dsimp only [z₀']; rw [← mul_assoc, ← zpow_add₀ hp₀, neg_add_cancel, zpow_zero, one_mul]
  refine ⟨fun z ↦ (t ^ (K : ℤ)) ^ m * G₀ (p ^ (-m) * z),
    analyticAt_const.fun_mul ((hval ▸ hG₀_an).fun_comp (analyticAt_const.fun_mul analyticAt_id)),
    ?_⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ p ^ (-m) * z) z₀' :=
    continuousAt_const.mul continuousAt_id
  have htend : Tendsto (fun z : ℂ ↦ p ^ (-m) * z) (𝓝[≠] z₀') (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz heq ↦
          hz (mul_left_cancel₀ (zpow_ne_zero _ hp₀) (heq.trans hval.symm))⟩
  filter_upwards [htend.eventually hG₀_eq,
    (htend.mono_right nhdsWithin_le_nhds).eventually_ne hz₀] with z hz_eq hnz
  simpa only [show p ^ m * (p ^ (-m) * z) = z by
      rw [← mul_assoc, ← zpow_add₀ hp₀, add_neg_cancel, zpow_zero, one_mul], hz_eq] using
    ellDiffW_zpow_p_v hp hp₀ hq ht hu hv hnz m (K := K)

end EllipticLemma2

end Papers.arxiv_2303_07350

end
