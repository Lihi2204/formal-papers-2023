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

public import Papers.arxiv_2303_07350.RationalIdentity
public import Papers.arxiv_2303_07350.KernelIdentity

import Mathlib.Algebra.Polynomial.Roots

/-!
# Section 3 Comment 1: Rational Kernel Function Scaling Limits (`\label{A1}`–`\label{A3}`)

Formalization of the small-parameter rational scaling limit `(x, y, α) ↦ (ε x, ε y, ε α)` as
`ε → 0⁺` in Section 3 Comment 1 (`main.tex:476-496`) of N. Belousov, S. Derkachov, S. Kharchev,
and S. Khoroshkin, *Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`),
together with a concrete counterexample to the stray outer `\prod_{i=1}^n` in `main.tex:479`.

## Main declarations

- `Papers.arxiv_2303_07350.sum_perm_prod_lt_eq_card`: permutation-invariant sum identity for
  strictly ordered internal rational factors.
- `Papers.arxiv_2303_07350.ratScaledLHS`, `Papers.arxiv_2303_07350.ratScaledRHS`,
  `Papers.arxiv_2303_07350.ratScaledDiffH`: scaled rational sums and difference `\mathcal{H}_K`.
- `Papers.arxiv_2303_07350.ratKernelDiffK`: rational kernel difference `\mathcal{K}_r`.
- `Papers.arxiv_2303_07350.ratScaledDiffHPaper`,
  `Papers.arxiv_2303_07350.ratScaledDiffHPaper_counterexample`: literal formula with the stray
  outer `\prod_{i=1}^n` in `main.tex:479` and counterexample at `n = 2, K = 1`.
- `Papers.arxiv_2303_07350.ratScaledDiffH_one_eq`,
  `Papers.arxiv_2303_07350.ratScaledDiffH_two_eq`,
  `Papers.arxiv_2303_07350.ratScaledDiffH_eq_add_sum`,
  `Papers.arxiv_2303_07350.ratKernelDiffK_eq_zero_of_ratScaledDiffH`: `\mathcal{H}_1 =
  \mathcal{K}_1`, `\mathcal{H}_2 = \mathcal{K}_2 + \mathcal{K}_1`, general
  triangular expansion, and inductive recovery of `\label{A2}`.
- `Papers.arxiv_2303_07350.tendsto_ratDiff_zero_limit`,
  `Papers.arxiv_2303_07350.ratScaledDiffH_eq_zero`: `ε → 0⁺` convergence from `\label{I2}` and
  resulting proof of `\mathcal{H}_K = 0`.
-/

@[expose] public section

open scoped Finset Polynomial Topology
open Complex Filter

namespace Papers.arxiv_2303_07350

section Helpers

private theorem eval_finset_sum_poly {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (z : R) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Polynomial.eval_add, Finset.sum_insert hi, ih]

private theorem tendsto_finset_prod_rk {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem tendsto_finset_sum_rk {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Helpers

/-! ### Permutation-sum identity for internal rational factors -/

/-- On any `Equiv.Perm (Fin r)`-invariant finite set `S` of `r`-tuples in `ℕ`, the sum of
`∏_{i, j : c_j < c_i} (w_i - w_j - α) / (w_i - w_j)` over `c ∈ S` equals `(S.card : F)`
independent of `α` and pairwise-distinct `w : Fin r → F`. -/
theorem sum_perm_prod_lt_eq_card {F : Type*} [Field F] :
    ∀ (r : ℕ) (S : Finset (Fin r → ℕ)),
      (∀ (c : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), c ∈ S → c ∘ σ ∈ S) →
      ∀ (α : F) (w : Fin r → F), (∀ i j : Fin r, i ≠ j → w i ≠ w j) →
        ∑ c ∈ S, (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j ↦ c j < c i),
          (w i - w j - α) / (w i - w j)) = (S.card : F)
  | 0, S, _, _, _, _ => by simp
  | r + 1, S, hS, α, w, hw => by
    classical
    let D : F[X] := ∏ p : Fin r, (Polynomial.X - Polynomial.C (w p.succ))
    let rest (c : Fin (r + 1) → ℕ) : F :=
      ∏ p : Fin r, ∏ q ∈ Finset.univ.filter (fun q : Fin r ↦ c q.succ < c p.succ),
        (w p.succ - w q.succ - α) / (w p.succ - w q.succ)
    let linFactor (c : Fin (r + 1) → ℕ) (p : Fin r) : F[X] :=
      Polynomial.X - Polynomial.C
        (if c p.succ < c 0 then w p.succ + α
         else if c 0 < c p.succ then w p.succ - α
         else w p.succ)
    let Mpoly (c : Fin (r + 1) → ℕ) : F[X] := ∏ p : Fin r, linFactor c p
    let N (c : Fin (r + 1) → ℕ) : F[X] := Polynomial.C (rest c) * Mpoly c
    let P : F[X] := (∑ c ∈ S, N c) - Polynomial.C (S.card : F) * D
    have hD_monic : D.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hD_deg : D.natDegree = r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hM_monic : ∀ c, (Mpoly c).Monic := fun c ↦ by
      dsimp only [Mpoly, linFactor]
      exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hM_deg : ∀ c, (Mpoly c).natDegree = r := fun c ↦ by
      dsimp only [Mpoly, linFactor]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hrest_sum : ∑ c ∈ S, rest c = (S.card : F) := by
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (fun c (hc : c ∈ S) ↦ Finset.mem_image_of_mem (fun d ↦ d 0) hc) rest).symm
      have hcard_fib : (S.card : F) =
          ∑ m ∈ S.image (fun d ↦ d 0), ((S.filter (fun c ↦ c 0 = m)).card : F) := by
        rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise
          (fun c (hc : c ∈ S) ↦ Finset.mem_image_of_mem (fun d ↦ d 0) hc)]
      rw [hfib, hcard_fib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      let Sm : Finset (Fin r → ℕ) := (S.filter (fun c ↦ c 0 = m)).image (fun c ↦ c ∘ Fin.succ)
      have hinj : Set.InjOn (fun c : Fin (r + 1) → ℕ ↦ c ∘ Fin.succ)
          ↑(S.filter (fun c ↦ c 0 = m)) := by
        intro c₁ hc₁ c₂ hc₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
        ext i; refine Fin.cases (hc₁.2.trans hc₂.2.symm) (fun p ↦ congrFun heq p) i
      have hSm_perm : ∀ (c' : Fin r → ℕ) (τ : Equiv.Perm (Fin r)),
          c' ∈ Sm → c' ∘ τ ∈ Sm := by
        intro c' τ hc'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
        rw [Finset.mem_filter] at hc
        let τ' : Equiv.Perm (Fin (r + 1)) :=
          { toFun := Fin.cases 0 (fun p ↦ (τ p).succ)
            invFun := Fin.cases 0 (fun p ↦ (τ.symm p).succ)
            left_inv := fun i ↦ Fin.cases rfl (fun p ↦ by
              simp only [Fin.cases_succ, Equiv.symm_apply_apply]) i
            right_inv := fun i ↦ Fin.cases rfl (fun p ↦ by
              simp only [Fin.cases_succ, Equiv.apply_symm_apply]) i }
        refine Finset.mem_image.mpr ⟨c ∘ τ', Finset.mem_filter.mpr ⟨hS c τ' hc.1, hc.2⟩, ?_⟩
        ext p; rfl
      have hsum_eq : ∑ c ∈ S.filter (fun c ↦ c 0 = m), rest c =
          ∑ c' ∈ Sm, ∏ p : Fin r, ∏ q ∈ Finset.univ.filter (fun q : Fin r ↦ c' q < c' p),
            (w p.succ - w q.succ - α) / (w p.succ - w q.succ) := by
        rw [Finset.sum_image hinj]; rfl
      have hcard_eq : ((S.filter (fun c ↦ c 0 = m)).card : F) = (Sm.card : F) := by
        rw [Finset.card_image_of_injOn hinj]
      rw [hsum_eq, hcard_eq]
      exact sum_perm_prod_lt_eq_card r Sm hSm_perm α (fun p ↦ w p.succ)
        (fun p q hpq ↦ hw p.succ q.succ (Fin.succ_injective r |>.ne hpq))
    have hP_coeff : ∀ d : ℕ, r ≤ d → P.coeff d = 0 := fun d hd ↦ by
      simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, N, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hd with rfl | hgt
      · have hDc : D.coeff r = 1 := by rw [← hD_deg]; exact hD_monic.leadingCoeff
        have hMc : ∀ c, (Mpoly c).coeff r = 1 := fun c ↦ by
          rw [← hM_deg c]; exact (hM_monic c).leadingCoeff
        simp [hDc, hMc, hrest_sum]
      · have hDc : D.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hD_deg ▸ hgt)
        have hMc : ∀ c, (Mpoly c).coeff d = 0 := fun c ↦
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hM_deg c) ▸ hgt)
        simp [hDc, hMc]
    have hP_eval : ∀ p₀ : Fin r, P.eval (w p₀.succ) = 0 := fun p₀ ↦ by
      have hD0 : D.eval (w p₀.succ) = 0 := by
        simp only [D, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp)
      simp only [P, Polynomial.eval_sub, eval_finset_sum_poly, Polynomial.eval_mul,
        Polynomial.eval_C, hD0, mul_zero, sub_zero]
      let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 p₀.succ
      let w' : Fin (r + 1) → F := Function.update w 0 (w p₀.succ)
      have hw'_σ : ∀ i : Fin (r + 1), w' (σ i) = w' i := fun i ↦ by
        by_cases h0 : i = 0
        · subst h0; simp [σ, w', Fin.succ_ne_zero]
        · by_cases hp : i = p₀.succ
          · subst hp; simp [σ, w', Fin.succ_ne_zero]
          · have hσ : σ i = i := Equiv.swap_apply_of_ne_of_ne h0 hp
            rw [hσ]
      let core (c : Fin (r + 1) → ℕ) : F :=
        (∏ p ∈ Finset.univ.erase p₀, (w p₀.succ - w p.succ)) *
          ∏ i : Fin (r + 1), ∏ j ∈ Finset.univ.filter (fun j ↦
              c j < c i ∧ ¬((i = 0 ∧ j = p₀.succ) ∨ (i = p₀.succ ∧ j = 0))),
            (w' i - w' j - α) / (w' i - w' j)
      have hcore_σ : ∀ c : Fin (r + 1) → ℕ, core (c ∘ σ) = core c := fun c ↦ by
        dsimp only [core]
        congr 1
        refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
        refine Finset.prod_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
          (fun j hj ↦ ⟨σ j, ?_, Equiv.swap_apply_self 0 p₀.succ j⟩)
          (fun j _ ↦ by simp [hw'_σ])
        · obtain ⟨hlt, hnot⟩ := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun h ↦ hnot ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨by have := congrArg σ h1; simpa [σ] using this,
              by have := congrArg σ h2; simpa [σ] using this⟩
          · exact Or.inl ⟨by have := congrArg σ h1; simpa [σ] using this,
              by have := congrArg σ h2; simpa [σ] using this⟩
        · obtain ⟨hlt, hnot⟩ := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun h ↦ hnot ?_⟩
          · simpa only [Function.comp_apply, σ, Equiv.swap_apply_self] using hlt
          · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨by rw [h1]; simp [σ],
                by have := congrArg σ h2; simpa [σ] using this⟩
            · exact Or.inl ⟨by rw [h1]; simp [σ],
                by have := congrArg σ h2; simpa [σ] using this⟩
      have hN_formula : ∀ c : Fin (r + 1) → ℕ, (N c).eval (w p₀.succ) =
          core c * (if c p₀.succ < c 0 then -α else if c 0 < c p₀.succ then α else 0) :=
        fun c ↦ by
          by_cases heq0 : c 0 = c p₀.succ
          · have hlin0 : (linFactor c p₀).eval (w p₀.succ) = 0 := by simp [linFactor, heq0]
            have hM0 : (Mpoly c).eval (w p₀.succ) = 0 := by
              simp only [Mpoly, Polynomial.eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ p₀) hlin0
            simp [N, hM0, heq0]
          · simp only [N, Mpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
            have hlin_p0 : (linFactor c p₀).eval (w p₀.succ) =
                if c p₀.succ < c 0 then -α else if c 0 < c p₀.succ then α else 0 := by
              simp only [linFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              split_ifs <;> ring
            rw [hlin_p0]
            have hlin_er : (∏ p ∈ Finset.univ.erase p₀, (linFactor c p).eval (w p₀.succ)) =
                (∏ p ∈ Finset.univ.erase p₀, (w p₀.succ - w p.succ)) *
                  ((∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
                      c j < c 0 ∧ ¬((0 : Fin (r + 1)) = 0 ∧ j = p₀.succ ∨
                        (0 : Fin (r + 1)) = p₀.succ ∧ j = 0)),
                      (w' 0 - w' j - α) / (w' 0 - w' j)) *
                    (∏ p : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
                        j = 0 ∧ c 0 < c p.succ ∧ ¬(p.succ = p₀.succ)),
                      (w' p.succ - w' j - α) / (w' p.succ - w' j))) := by
              have hp_ne : ∀ p ∈ Finset.univ.erase p₀, w p₀.succ - w p.succ ≠ 0 := fun p hp ↦
                sub_ne_zero.mpr (hw p₀.succ p.succ
                  (Fin.succ_injective r |>.ne (Finset.ne_of_mem_erase hp).symm))
              have hlhs_div : ∀ p ∈ Finset.univ.erase p₀,
                  (linFactor c p).eval (w p₀.succ) = (w p₀.succ - w p.succ) *
                    (if c p.succ < c 0 then (w p₀.succ - w p.succ - α) / (w p₀.succ - w p.succ)
                     else if c 0 < c p.succ then
                       (w p.succ - w p₀.succ - α) / (w p.succ - w p₀.succ)
                     else 1) := fun p hp ↦ by
                have hne := hp_ne p hp
                have hne' : w p.succ - w p₀.succ ≠ 0 :=
                  sub_ne_zero.mpr (hw p.succ p₀.succ
                    (Fin.succ_injective r |>.ne (Finset.ne_of_mem_erase hp)))
                simp only [linFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                split_ifs with h1 h2
                · rw [mul_div_cancel₀ _ hne]; ring
                · field_simp [hne, hne']; ring
                · ring
              rw [Finset.prod_congr rfl hlhs_div, Finset.prod_mul_distrib]
              congr 1
              have hf1 : (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
                    c j < c 0 ∧ ¬((0 : Fin (r + 1)) = 0 ∧ j = p₀.succ ∨
                      (0 : Fin (r + 1)) = p₀.succ ∧ j = 0)),
                    (w' 0 - w' j - α) / (w' 0 - w' j)) =
                  ∏ p ∈ Finset.univ.erase p₀,
                    (if c p.succ < c 0 then (w p₀.succ - w p.succ - α) / (w p₀.succ - w p.succ)
                     else 1) := by
                rw [← Finset.prod_filter]
                refine (Finset.prod_bij (fun p _ ↦ p.succ) (fun p hp ↦ ?_)
                  (fun _ _ _ _ h ↦ Fin.succ_injective r h) (fun j hj ↦ ?_)
                  (fun p _ ↦ by simp [w', Fin.succ_ne_zero])).symm
                · obtain ⟨hp_er, hlt⟩ := Finset.mem_filter.mp hp
                  have hpp0 : p ≠ p₀ := Finset.ne_of_mem_erase hp_er
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun h ↦ ?_⟩
                  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hpp0 (Fin.succ_injective r h2)
                  · exact Fin.succ_ne_zero p₀ h1.symm
                · obtain ⟨_, hlt, hnot⟩ := Finset.mem_filter.mp hj
                  have hj0 : j ≠ 0 := fun h ↦ by subst h; exact lt_irrefl _ hlt
                  obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
                  have hpp0 : p ≠ p₀ := fun h ↦ hnot (Or.inl ⟨rfl, congrArg Fin.succ h⟩)
                  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpp0, Finset.mem_univ p⟩,
                    hlt⟩, rfl⟩
              have hf2 : (∏ p : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
                    j = 0 ∧ c 0 < c p.succ ∧ ¬(p.succ = p₀.succ)),
                    (w' p.succ - w' j - α) / (w' p.succ - w' j)) =
                  ∏ p ∈ Finset.univ.erase p₀,
                    (if c 0 < c p.succ then
                       (w p.succ - w p₀.succ - α) / (w p.succ - w p₀.succ)
                     else 1) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
                have hp0_one : (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
                    j = 0 ∧ c 0 < c p₀.succ ∧ ¬(p₀.succ = p₀.succ)),
                    (w' p₀.succ - w' j - α) / (w' p₀.succ - w' j)) = 1 := by simp
                rw [hp0_one, one_mul]
                refine Finset.prod_congr rfl fun p hp ↦ ?_
                have hpp0 : p.succ ≠ p₀.succ :=
                  Fin.succ_injective r |>.ne (Finset.ne_of_mem_erase hp)
                by_cases hlt : c 0 < c p.succ
                · have hset : Finset.univ.filter (fun j : Fin (r + 1) ↦
                      j = 0 ∧ c 0 < c p.succ ∧ ¬(p.succ = p₀.succ)) = {0} := by
                    ext j; simp [hlt, hpp0]
                  rw [hset, Finset.prod_singleton]
                  simp [hlt, w', Fin.succ_ne_zero]
                · have hset : Finset.univ.filter (fun j : Fin (r + 1) ↦
                      j = 0 ∧ c 0 < c p.succ ∧ ¬(p.succ = p₀.succ)) = ∅ := by
                    ext j; simp [hlt]
                  rw [hset, Finset.prod_empty]; simp [hlt]
              rw [hf1, hf2, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              by_cases h1 : c p.succ < c 0
              · have h2 : ¬ c 0 < c p.succ := not_lt_of_gt h1
                simp [h1, h2]
              · simp [h1]
            have hcore_split : (∏ i : Fin (r + 1), ∏ j ∈ Finset.univ.filter (fun j ↦
                  c j < c i ∧ ¬((i = 0 ∧ j = p₀.succ) ∨ (i = p₀.succ ∧ j = 0))),
                  (w' i - w' j - α) / (w' i - w' j)) =
                (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
                    c j < c 0 ∧ ¬((0 : Fin (r + 1)) = 0 ∧ j = p₀.succ ∨
                      (0 : Fin (r + 1)) = p₀.succ ∧ j = 0)),
                    (w' 0 - w' j - α) / (w' 0 - w' j)) *
                  ((∏ p : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
                      j = 0 ∧ c 0 < c p.succ ∧ ¬(p.succ = p₀.succ)),
                    (w' p.succ - w' j - α) / (w' p.succ - w' j)) * rest c) := by
              rw [Fin.prod_univ_succ]
              congr 1
              dsimp only [rest]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              have hpart : Finset.univ.filter (fun j : Fin (r + 1) ↦
                  c j < c p.succ ∧ ¬((p.succ = 0 ∧ j = p₀.succ) ∨ (p.succ = p₀.succ ∧ j = 0))) =
                  (Finset.univ.filter (fun j : Fin (r + 1) ↦
                    j = 0 ∧ c 0 < c p.succ ∧ ¬(p.succ = p₀.succ))) ∪
                  ((Finset.univ.filter (fun q : Fin r ↦ c q.succ < c p.succ)).map
                    ⟨Fin.succ, Fin.succ_injective r⟩) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, false_and,
                  false_or]
                refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
                · by_cases hj0 : j = 0
                  · subst hj0; exact Or.inl ⟨rfl, hj.1, fun hp ↦ hj.2 ⟨hp, rfl⟩⟩
                  · obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
                    exact Or.inr ⟨q, hj.1, rfl⟩
                · rcases hj with ⟨rfl, h1, h2⟩ | ⟨q, hq, rfl⟩
                  · exact ⟨h1, fun h ↦ h2 h.1⟩
                  · exact ⟨hq, fun h ↦ Fin.succ_ne_zero q h.2⟩
              have hdisj : Disjoint
                  (Finset.univ.filter (fun j : Fin (r + 1) ↦
                    j = 0 ∧ c 0 < c p.succ ∧ ¬(p.succ = p₀.succ)))
                  ((Finset.univ.filter (fun q : Fin r ↦ c q.succ < c p.succ)).map
                    ⟨Fin.succ, Fin.succ_injective r⟩) := by
                rw [Finset.disjoint_left]
                rintro _ h1 h2
                rw [Finset.mem_filter] at h1
                obtain ⟨q, _, hq⟩ := Finset.mem_map.mp h2
                exact Fin.succ_ne_zero q (hq.trans h1.2.1)
              rw [hpart, Finset.prod_union hdisj, Finset.prod_map]
              exact congrArg (_ * ·)
                (Finset.prod_congr rfl fun q _ ↦ by simp [w', Fin.succ_ne_zero])
            dsimp only [core]
            rw [hlin_er, hcore_split]; ring
      rw [Finset.sum_congr rfl fun c _ ↦ hN_formula c]
      let S_eq := S.filter (fun c ↦ c p₀.succ = c 0)
      let S_lt := S.filter (fun c ↦ c p₀.succ < c 0)
      let S_gt := S.filter (fun c ↦ c 0 < c p₀.succ)
      have hS_union : S = S_eq ∪ (S_lt ∪ S_gt) := by
        ext c; simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hc ↦ by
            rcases lt_trichotomy (c p₀.succ) (c 0) with h | h | h
            · exact Or.inr (Or.inl ⟨hc, h⟩)
            · exact Or.inl ⟨hc, h⟩
            · exact Or.inr (Or.inr ⟨hc, h⟩),
          fun h ↦ h.elim And.left (fun h' ↦ h'.elim And.left And.left)⟩
      have hdisj1 : Disjoint S_eq (S_lt ∪ S_gt) := by
        rw [Finset.disjoint_left]; intro c h1 h2
        simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hdisj2 : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]; intro c h1 h2
        simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2; omega
      rw [hS_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      have h0_eq : ∑ c ∈ S_eq,
          core c * (if c p₀.succ < c 0 then -α else if c 0 < c p₀.succ then α else 0) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have heq := (Finset.mem_filter.mp hc).2
          simp [heq]
      have hbij_gt : ∑ c ∈ S_gt,
          core c * (if c p₀.succ < c 0 then -α else if c 0 < c p₀.succ then α else 0) =
          ∑ c ∈ S_lt, -(core c * (-α)) := by
        refine (Finset.sum_bij (fun c _ ↦ c ∘ σ) (fun c hc ↦ ?_)
          (fun c₁ _ c₂ _ h ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_)).symm
        · obtain ⟨hcS, hlt⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨hS c σ hcS, by
            simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt⟩
        · ext i; simpa [σ] using congrFun h (σ i)
        · obtain ⟨hcS, hgt⟩ := Finset.mem_filter.mp hc
          refine ⟨c ∘ σ, Finset.mem_filter.mpr ⟨hS c σ hcS, by
            simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt⟩, ?_⟩
          ext i; simp [σ]
        · have hlt := (Finset.mem_filter.mp hc).2
          have hgt : (c ∘ σ) 0 < (c ∘ σ) p₀.succ := by
            simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
          have hnlt : ¬ (c ∘ σ) p₀.succ < (c ∘ σ) 0 := not_lt_of_gt hgt
          rw [hcore_σ c]
          simp only [hnlt, hgt, ↓reduceIte]; ring
      have hlt_simp : ∑ c ∈ S_lt,
          core c * (if c p₀.succ < c 0 then -α else if c 0 < c p₀.succ then α else 0) =
          ∑ c ∈ S_lt, core c * (-α) :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hlt := (Finset.mem_filter.mp hc).2
          simp only [hlt, ↓reduceIte]
      rw [h0_eq, zero_add, hlt_simp, hbij_gt, Finset.sum_neg_distrib, add_neg_cancel]
    have hP_zero : P = 0 := by
      by_contra hPne
      have hdeg_lt : P.natDegree < r := by
        by_contra hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hPne (hP_coeff P.natDegree (le_of_not_gt hge))
      exact hPne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
        (f := fun p : Fin r ↦ w p.succ)
        (fun p₁ p₂ h ↦ by_contra fun hne ↦ hw p₁.succ p₂.succ (Fin.succ_injective r |>.ne hne) h)
        hP_eval (by simpa using hdeg_lt))
    have hD_w0 : D.eval (w 0) ≠ 0 := by
      simp only [D, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
        sub_ne_zero.mpr (hw 0 p.succ (Fin.succ_ne_zero p).symm)
    have hN_w0 : ∀ c : Fin (r + 1) → ℕ,
        (N c).eval (w 0) / D.eval (w 0) =
          ∏ i : Fin (r + 1), ∏ j ∈ Finset.univ.filter (fun j ↦ c j < c i),
            (w i - w j - α) / (w i - w j) := fun c ↦ by
      simp only [N, Mpoly, D, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have h0_prod : (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ c j < c 0),
            (w 0 - w j - α) / (w 0 - w j)) =
          ∏ p : Fin r, (if c p.succ < c 0 then (w 0 - w p.succ - α) / (w 0 - w p.succ) else 1) := by
        rw [← Finset.prod_filter]
        refine (Finset.prod_bij (fun p _ ↦ p.succ) (fun p hp ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.succ_injective r h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · have hj' := (Finset.mem_filter.mp hj).2
          have hj0 : j ≠ 0 := fun h ↦ by subst h; exact lt_irrefl _ hj'
          obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
      have hsucc_prod : (∏ p : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦
            c j < c p.succ), (w p.succ - w j - α) / (w p.succ - w j)) =
          (∏ p : Fin r,
            (if c 0 < c p.succ then (w p.succ - w 0 - α) / (w p.succ - w 0) else 1)) * rest c := by
        dsimp only [rest]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hpart : Finset.univ.filter (fun j : Fin (r + 1) ↦ c j < c p.succ) =
            (Finset.univ.filter (fun j : Fin (r + 1) ↦ j = 0 ∧ c 0 < c p.succ)) ∪
              ((Finset.univ.filter (fun q : Fin r ↦ c q.succ < c p.succ)).map
                ⟨Fin.succ, Fin.succ_injective r⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun hj ↦ by
              by_cases hj0 : j = 0
              · subst hj0; exact Or.inl ⟨rfl, hj⟩
              · obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hj0; exact Or.inr ⟨q, hj, rfl⟩,
            fun hj ↦ hj.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2) (fun ⟨_, hq, h2⟩ ↦ h2 ▸ hq)⟩
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (r + 1) ↦ j = 0 ∧ c 0 < c p.succ))
            ((Finset.univ.filter (fun q : Fin r ↦ c q.succ < c p.succ)).map
              ⟨Fin.succ, Fin.succ_injective r⟩) := by
          rw [Finset.disjoint_left]; rintro _ h1 h2
          obtain ⟨q, _, hq⟩ := Finset.mem_map.mp h2
          exact Fin.succ_ne_zero q (hq.trans (Finset.mem_filter.mp h1).2.1)
        rw [hpart, Finset.prod_union hdisj, Finset.prod_map]
        congr 1
        by_cases hlt : c 0 < c p.succ
        · have hs : Finset.univ.filter (fun j : Fin (r + 1) ↦ j = 0 ∧ c 0 < c p.succ) = {0} := by
            ext j; simp [hlt]
          rw [hs, Finset.prod_singleton]; simp only [hlt, ↓reduceIte]
        · have hs : Finset.univ.filter (fun j : Fin (r + 1) ↦ j = 0 ∧ c 0 < c p.succ) = ∅ := by
            ext j; simp [hlt]
          rw [hs, Finset.prod_empty]; simp only [hlt, ↓reduceIte]
      have hlin_div : (∏ p : Fin r, (linFactor c p).eval (w 0) /
            (Polynomial.X - Polynomial.C (w p.succ)).eval (w 0)) =
          (∏ p : Fin r,
            (if c p.succ < c 0 then (w 0 - w p.succ - α) / (w 0 - w p.succ) else 1)) *
          (∏ p : Fin r,
            (if c 0 < c p.succ then (w p.succ - w 0 - α) / (w p.succ - w 0) else 1)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hne1 : w 0 - w p.succ ≠ 0 := sub_ne_zero.mpr (hw 0 p.succ (Fin.succ_ne_zero p).symm)
        have hne2 : w p.succ - w 0 ≠ 0 := sub_ne_zero.mpr (hw p.succ 0 (Fin.succ_ne_zero p))
        simp only [linFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        by_cases h1 : c p.succ < c 0
        · have h2 : ¬ c 0 < c p.succ := not_lt_of_gt h1
          simp only [h1, h2, ↓reduceIte, mul_one]; congr 1; ring
        · simp only [h1, ↓reduceIte, one_mul]
          by_cases h2 : c 0 < c p.succ
          · simp only [h2, ↓reduceIte]; field_simp [hne1, hne2]; ring
          · simp [h2, div_self hne1]
      rw [mul_div_assoc, ← Finset.prod_div_distrib, hlin_div, Fin.prod_univ_succ,
        h0_prod, hsucc_prod]
      ring
    have heval0 : P.eval (w 0) = 0 := by rw [hP_zero, Polynomial.eval_zero]
    simp only [P, Polynomial.eval_sub, eval_finset_sum_poly, Polynomial.eval_mul,
      Polynomial.eval_C] at heval0
    have hsum_eq : (∑ c ∈ S, (N c).eval (w 0)) = (S.card : F) * D.eval (w 0) :=
      sub_eq_zero.mp heval0
    calc ∑ c ∈ S, ∏ i : Fin (r + 1), ∏ j ∈ Finset.univ.filter (fun j ↦ c j < c i),
            (w i - w j - α) / (w i - w j)
        = ∑ c ∈ S, (N c).eval (w 0) / D.eval (w 0) :=
          Finset.sum_congr rfl fun c _ ↦ (hN_w0 c).symm
      _ = (∑ c ∈ S, (N c).eval (w 0)) / D.eval (w 0) := (Finset.sum_div _ _ _).symm
      _ = ((S.card : F) * D.eval (w 0)) / D.eval (w 0) := by rw [hsum_eq]
      _ = (S.card : F) := mul_div_cancel_right₀ _ hD_w0

/-! ### Scaled rational sums `\label{A1}`–`\label{A3}` and literal erratum counterexample -/

/-- Left-hand side sum of the scaled rational identity `\label{A1}` (`main.tex:479-480`, with the
typographical outer `\prod_{i=1}^n` removed; see `ratScaledDiffHPaper_counterexample`). -/
noncomputable def ratScaledLHS {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M,
    (∏ i ∈ Finset.univ.filter (fun i ↦ k i ≠ 0),
      ∏ j ∈ Finset.univ.filter (fun j ↦ k j = 0), (x i - x j - α) / (x i - x j)) *
    (∏ j ∈ Finset.univ.filter (fun j ↦ k j ≠ 0), ∏ a : Fin n, (x j - y a + α) / (x j - y a))

/-- Right-hand side sum of the scaled rational identity `\label{A1}` (`main.tex:481-483`). -/
noncomputable def ratScaledRHS {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M,
    (∏ a ∈ Finset.univ.filter (fun a ↦ k a = 0),
      ∏ b ∈ Finset.univ.filter (fun b ↦ k b ≠ 0), (y a - y b - α) / (y a - y b)) *
    (∏ a ∈ Finset.univ.filter (fun a ↦ k a ≠ 0), ∏ j : Fin n, (x j - y a + α) / (x j - y a))

/-- Scaled rational difference `\mathcal{H}_K` (`\label{A1}`, `main.tex:485`). -/
noncomputable def ratScaledDiffH {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) : K :=
  ratScaledLHS α M x y - ratScaledRHS α M x y

/-- Rational kernel difference `\mathcal{K}_r` (`\label{A2}`, `main.tex:485-491`). -/
def ratKernelDiffK {n : ℕ} {K : Type*} [Field K] (α : K) (r : ℕ) (x y : Fin n → K) : K :=
  kernelSumLHS (id : K → K) n r x y α - kernelSumRHS (id : K → K) n r x y α

/-- Literal transcription of the left-hand side of `\label{A1}` (`main.tex:479`) retaining the
stray outer `\prod_{i=1}^n` before `\prod_{i,j=1}^n`. -/
noncomputable def ratScaledLHSPaper {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M,
    (∏ _i : Fin n, ∏ i ∈ Finset.univ.filter (fun i ↦ k i ≠ 0),
      ∏ j ∈ Finset.univ.filter (fun j ↦ k j = 0), (x i - x j - α) / (x i - x j)) *
    (∏ j ∈ Finset.univ.filter (fun j ↦ k j ≠ 0), ∏ a : Fin n, (x j - y a + α) / (x j - y a))

/-- Literal difference `\mathcal{H}_K` with the stray outer `\prod_{i=1}^n` from `main.tex:479`. -/
noncomputable def ratScaledDiffHPaper {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) : K :=
  ratScaledLHSPaper α M x y - ratScaledRHS α M x y

/-- **Counterexample to the literal outer `\prod_{i=1}^n` in `main.tex:479`**: for `n = 2, K = 1`,
`α = -1`, `x = ![0, 2]`, `y = ![1, 4]` (all denominators nonzero), `ratScaledDiffHPaper` neither
vanishes nor equals `ratKernelDiffK`. -/
theorem ratScaledDiffHPaper_counterexample :
    let x : Fin 2 → ℚ := ![0, 2]
    let y : Fin 2 → ℚ := ![1, 4]
    (∀ i j : Fin 2, i ≠ j → x i - x j ≠ 0) ∧
    (∀ a b : Fin 2, a ≠ b → y a - y b ≠ 0) ∧
    (∀ i a : Fin 2, x i - y a ≠ 0) ∧
    ratScaledDiffHPaper (-1 : ℚ) 1 x y ≠ 0 ∧
    ratScaledDiffHPaper (-1 : ℚ) 1 x y ≠ ratKernelDiffK (-1 : ℚ) 1 x y := by
  have hp : ((Finset.univ : Finset (Fin 2)).powersetCard 1) = {{0}, {1}} := by decide
  have hf0_ne : (Finset.univ : Finset (Fin 2)).filter
      (fun i : Fin 2 ↦ (if i ∈ ({0} : Finset (Fin 2)) then 1 else 0) ≠ 0) = {0} := by decide
  have hf0_eq : (Finset.univ : Finset (Fin 2)).filter
      (fun i : Fin 2 ↦ (if i ∈ ({0} : Finset (Fin 2)) then 1 else 0) = 0) = {1} := by decide
  have hf1_ne : (Finset.univ : Finset (Fin 2)).filter
      (fun i : Fin 2 ↦ (if i ∈ ({1} : Finset (Fin 2)) then 1 else 0) ≠ 0) = {1} := by decide
  have hf1_eq : (Finset.univ : Finset (Fin 2)).filter
      (fun i : Fin 2 ↦ (if i ∈ ({1} : Finset (Fin 2)) then 1 else 0) = 0) = {0} := by decide
  have hs0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hs1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two]; norm_num
  · simp only [Fin.forall_fin_two]; norm_num
  · simp only [Fin.forall_fin_two]; norm_num
  · simp only [ratScaledDiffHPaper, ratScaledLHSPaper, ratScaledRHS,
      sum_weakCompositions_one_right, hp]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [hf0_ne, hf0_eq, hf1_ne, hf1_eq, Finset.prod_singleton, Fin.prod_univ_two]
    norm_num
  · simp only [ratScaledDiffHPaper, ratScaledLHSPaper, ratScaledRHS, ratKernelDiffK,
      kernelSumLHS_def, kernelSumRHS_def, id_eq, sum_weakCompositions_one_right, hp]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [hf0_ne, hf0_eq, hf1_ne, hf1_eq, hs0, hs1, Finset.prod_singleton,
      Fin.prod_univ_two]
    norm_num

private theorem ratScaledLHS_eq_compSupport {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) :
    ratScaledLHS α M x y = ∑ k ∈ weakCompositions n M,
      ∏ i ∈ compSupport k,
        ((∏ j ∈ Finset.univ \ compSupport k, (x i - x j - α) / (x i - x j)) *
          ∏ a : Fin n, (x i - y a + α) / (x i - y a)) := by
  simp only [ratScaledLHS]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs1 : Finset.univ.filter (fun i ↦ k i ≠ 0) = compSupport k := rfl
  have hs0 : Finset.univ.filter (fun j ↦ k j = 0) = Finset.univ \ compSupport k := by
    ext j; simp [mem_compSupport]
  rw [hs1, hs0, Finset.prod_mul_distrib]

private theorem ratScaledRHS_eq_compSupport {n : ℕ} {K : Type*} [Field K] (α : K) (M : ℕ)
    (x y : Fin n → K) :
    ratScaledRHS α M x y = ∑ k ∈ weakCompositions n M,
      ∏ a ∈ compSupport k,
        ((∏ b ∈ Finset.univ \ compSupport k, (y a - y b + α) / (y a - y b)) *
          ∏ j : Fin n, (x j - y a + α) / (x j - y a)) := by
  simp only [ratScaledRHS]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs1 : Finset.univ.filter (fun b ↦ k b ≠ 0) = compSupport k := rfl
  have hs0 : Finset.univ.filter (fun a ↦ k a = 0) = Finset.univ \ compSupport k := by
    ext a; simp [mem_compSupport]
  rw [hs1, hs0, Finset.prod_comm (s := Finset.univ \ compSupport k), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦
    congrArg (fun z : K ↦ z * ∏ j : Fin n, (x j - y a + α) / (x j - y a))
      (Finset.prod_congr rfl fun b _ ↦ ?_)
  have h1 : y b - y a - α = -(y a - y b + α) := by ring
  have h2 : y b - y a = -(y a - y b) := by ring
  rw [h1, h2, neg_div_neg_eq]

/-- Identity `\mathcal{H}_1 = \mathcal{K}_1` (`main.tex:492`). -/
theorem ratScaledDiffH_one_eq {n : ℕ} {K : Type*} [Field K] (α : K) (x y : Fin n → K) :
    ratScaledDiffH α 1 x y = ratKernelDiffK α 1 x y := by
  rw [ratScaledDiffH, ratScaledLHS_eq_compSupport, ratScaledRHS_eq_compSupport,
    sum_weakCompositions_one_right_compSupport n (fun I ↦
      ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, (x i - x j - α) / (x i - x j)) *
        ∏ a : Fin n, (x i - y a + α) / (x i - y a))),
    sum_weakCompositions_one_right_compSupport n (fun A ↦
      ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A, (y a - y b + α) / (y a - y b)) *
        ∏ j : Fin n, (x j - y a + α) / (x j - y a)))]
  simp only [ratKernelDiffK, kernelSumLHS_def, kernelSumRHS_def, id_eq]

/-- Identity `\mathcal{H}_2 = \mathcal{K}_2 + \mathcal{K}_1` (`\label{A3}`, `main.tex:493`). -/
theorem ratScaledDiffH_two_eq {n : ℕ} {K : Type*} [Field K] (α : K) (x y : Fin n → K) :
    ratScaledDiffH α 2 x y = ratKernelDiffK α 2 x y + ratKernelDiffK α 1 x y := by
  rw [ratScaledDiffH, ratScaledLHS_eq_compSupport, ratScaledRHS_eq_compSupport,
    sum_weakCompositions_two_right_compSupport n (fun I ↦
      ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, (x i - x j - α) / (x i - x j)) *
        ∏ a : Fin n, (x i - y a + α) / (x i - y a))),
    sum_weakCompositions_two_right_compSupport n (fun A ↦
      ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A, (y a - y b + α) / (y a - y b)) *
        ∏ j : Fin n, (x j - y a + α) / (x j - y a)))]
  simp only [ratKernelDiffK, kernelSumLHS_def, kernelSumRHS_def, id_eq]
  ring

/-- General triangular expansion of `\mathcal{H}_K` (`1 ≤ K`) in terms of `\mathcal{K}_K` and
`\mathcal{K}_r` (`1 ≤ r < K`, `main.tex:495`). -/
theorem ratScaledDiffH_eq_add_sum {n : ℕ} {F : Type*} [Field F] (α : F) {K : ℕ} (hK : 1 ≤ K)
    (x y : Fin n → F) :
    ratScaledDiffH α K x y = ratKernelDiffK α K x y +
      ∑ r ∈ Finset.Ico 1 K, ((weakCompositions r (K - r)).card : F) * ratKernelDiffK α r x y := by
  rw [ratScaledDiffH, ratScaledLHS_eq_compSupport, ratScaledRHS_eq_compSupport,
    sum_weakCompositions_compSupport n hK (fun I ↦
      ∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, (x i - x j - α) / (x i - x j)) *
        ∏ a : Fin n, (x i - y a + α) / (x i - y a))),
    sum_weakCompositions_compSupport n hK (fun A ↦
      ∏ a ∈ A, ((∏ b ∈ Finset.univ \ A, (y a - y b + α) / (y a - y b)) *
        ∏ j : Fin n, (x j - y a + α) / (x j - y a)))]
  simp only [ratKernelDiffK, kernelSumLHS_def, kernelSumRHS_def, id_eq, nsmul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- Inductive recovery of all rational kernel function identities `\mathcal{K}_r = 0`
from `\mathcal{H}_K = 0` (`\label{A1}`, `main.tex:495-496`). -/
theorem ratKernelDiffK_eq_zero_of_ratScaledDiffH {n : ℕ} {F : Type*} [Field F] (α : F)
    (x y : Fin n → F) (hH : ∀ K : ℕ, 1 ≤ K → ratScaledDiffH α K x y = 0) :
    ∀ r : ℕ, 1 ≤ r → ratKernelDiffK α r x y = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    have h := hH r hr
    rw [ratScaledDiffH_eq_add_sum α hr x y] at h
    have hlow : ∑ s ∈ Finset.Ico 1 r,
        ((weakCompositions s (r - s)).card : F) * ratKernelDiffK α s x y = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [ih s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1, mul_zero]
    rw [hlow, add_zero] at h
    exact h

/-! ### `ε → 0⁺` convergence from `\label{I2}` to `\label{A1}` -/

private theorem tendsto_ascPochhammer_scaled_div (w z : ℂ) (m s : ℕ) (_hz : z ≠ 0) :
    Tendsto (fun ε : ℝ ↦
        (ascPochhammer ℂ m).eval ((ε : ℂ) * w - (s : ℂ)) /
          (ascPochhammer ℂ m).eval ((ε : ℂ) * z - (s : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (if s < m then w / z else 1)) := by
  simp_rw [ascPochhammer_eval_eq_prod_range, ← Finset.prod_div_distrib]
  have hc_eps : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have hc_lin : ∀ (c : ℂ) (r : ℕ),
      Tendsto (fun ε : ℝ ↦ (ε : ℂ) * c - (s : ℂ) + (r : ℂ)) (𝓝[>] 0) (𝓝 ((r : ℂ) - (s : ℂ))) :=
    fun c r ↦ by
      have h : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * c - (s : ℂ) + (r : ℂ)) 0 :=
        ((hc_eps.mul continuousAt_const).sub continuousAt_const).add continuousAt_const
      have h0 : (0 : ℂ) * c - (s : ℂ) + (r : ℂ) = (r : ℂ) - (s : ℂ) := by ring
      rw [← h0]
      exact h.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hsm : s < m
  · simp only [hsm, ↓reduceIte]
    have hprod_val : w / z = ∏ r ∈ Finset.range m, (if r = s then w / z else 1) := by
      rw [← Finset.mul_prod_erase (Finset.range m) _ (Finset.mem_range.mpr hsm)]
      simp only [↓reduceIte]
      rw [Finset.prod_eq_one fun r hr ↦ by simp [Finset.ne_of_mem_erase hr], mul_one]
    rw [hprod_val]
    refine tendsto_finset_prod_rk (Finset.range m) fun r _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have h1 : (ε : ℂ) * w - (r : ℂ) + (r : ℂ) = (ε : ℂ) * w := by ring
      have h2 : (ε : ℂ) * z - (r : ℂ) + (r : ℂ) = (ε : ℂ) * z := by ring
      rw [h1, h2, mul_div_mul_left _ _ hε0]
    · simp only [hrs, ↓reduceIte]
      have hdiff_ne : (r : ℂ) - (s : ℂ) ≠ 0 := by
        intro h0; apply hrs
        have hz_eq : (r : ℤ) = (s : ℤ) := by exact_mod_cast sub_eq_zero.mp h0
        omega
      simpa [div_self hdiff_ne, Pi.div_def] using (hc_lin w r).div (hc_lin z r) hdiff_ne
  · simp only [hsm, ↓reduceIte]
    have h1 : (1 : ℂ) = ∏ _r ∈ Finset.range m, (1 : ℂ) := by simp
    rw [h1]
    refine tendsto_finset_prod_rk (Finset.range m) fun r hr ↦ ?_
    have hrs : r ≠ s := by have := Finset.mem_range.mp hr; omega
    have hdiff_ne : (r : ℂ) - (s : ℂ) ≠ 0 := by
      intro h0; apply hrs
      have hz_eq : (r : ℤ) = (s : ℤ) := by exact_mod_cast sub_eq_zero.mp h0
      omega
    simpa [div_self hdiff_ne, Pi.div_def] using (hc_lin w r).div (hc_lin z r) hdiff_ne

private theorem sum_filter_compSupport_lt_eq {n K r : ℕ} {F : Type*} [Field F]
    {I : Finset (Fin n)} (hI : I.card = r) (hrK : r ≤ K) (α : F) (w : Fin n → F)
    (hw : ∀ i j : Fin n, i ≠ j → w i ≠ w j) :
    ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
      (∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ k j < k i), (w i - w j - α) / (w i - w j)) =
      ∑ _k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), (1 : F) := by
  classical
  let e : Fin r ≃ I := (I.orderIsoOfFin hI).toEquiv
  let S : Finset (Fin r → ℕ) := weakCompositions r (K - r)
  have hsum_supp : ∀ k : Fin n → ℕ, ∑ i ∈ compSupport k, k i = ∑ i : Fin n, k i := fun k ↦
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [mem_compSupport, not_not] at hi; exact hi
  have hbij : ∀ (g : (Fin n → ℕ) → F) (g' : (Fin r → ℕ) → F),
      (∀ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
        g k = g' (fun p ↦ k (e p).1 - 1)) →
      ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), g k =
        ∑ c ∈ S, g' c := fun g g' hgg' ↦ by
    refine Finset.sum_bij (fun k _ p ↦ k (e p).1 - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun c hc ↦ ?_) hgg'
    · obtain ⟨hkW, hsup⟩ := Finset.mem_filter.mp hk
      rw [mem_weakCompositions] at hkW ⊢
      have hge : ∀ p : Fin r, 1 ≤ k (e p).1 := fun p ↦ by
        have hp : (e p).1 ∈ compSupport k := hsup.symm ▸ (e p).2
        rw [mem_compSupport] at hp; omega
      have hsum_I : ∑ p : Fin r, k (e p).1 = K := by
        calc ∑ p : Fin r, k (e p).1 = ∑ i : I, k i.1 := e.sum_comp (fun i : I ↦ k i.1)
          _ = ∑ i ∈ I, k i := Finset.sum_coe_sort I k
          _ = ∑ i ∈ compSupport k, k i := by rw [hsup]
          _ = K := (hsum_supp k).trans hkW
      have hadd : (∑ p : Fin r, (k (e p).1 - 1)) + r = ∑ p : Fin r, k (e p).1 := by
        calc (∑ p : Fin r, (k (e p).1 - 1)) + r
            = ∑ p : Fin r, (k (e p).1 - 1 + 1) := by rw [Finset.sum_add_distrib]; simp
          _ = ∑ p : Fin r, k (e p).1 := Finset.sum_congr rfl fun p _ ↦ Nat.sub_add_cancel (hge p)
      omega
    · obtain ⟨_, hsup₁⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨_, hsup₂⟩ := Finset.mem_filter.mp hk₂
      ext i
      by_cases hi : i ∈ I
      · obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
        have h1 : 1 ≤ k₁ (e p).1 := by
          have hm : (e p).1 ∈ compSupport k₁ := hsup₁.symm ▸ (e p).2
          rw [mem_compSupport] at hm; omega
        have h2 : 1 ≤ k₂ (e p).1 := by
          have hm : (e p).1 ∈ compSupport k₂ := hsup₂.symm ▸ (e p).2
          rw [mem_compSupport] at hm; omega
        have hv := congrFun h p
        have heq_i : (e p).1 = i := congrArg Subtype.val hp
        rw [← heq_i]; omega
      · have hn1 : k₁ i = 0 := by
          have hm : i ∉ compSupport k₁ := hsup₁.symm ▸ hi
          simpa [mem_compSupport] using hm
        have hn2 : k₂ i = 0 := by
          have hm : i ∉ compSupport k₂ := hsup₂.symm ▸ hi
          simpa [mem_compSupport] using hm
        exact hn1.trans hn2.symm
    · rw [mem_weakCompositions] at hc
      let k : Fin n → ℕ := fun i ↦ if hi : i ∈ I then c (e.symm ⟨i, hi⟩) + 1 else 0
      refine ⟨k, Finset.mem_filter.mpr ⟨mem_weakCompositions.mpr ?_, ?_⟩, ?_⟩
      · calc ∑ i, k i = ∑ i ∈ Finset.univ \ I, k i + ∑ i ∈ I, k i :=
              (Finset.sum_sdiff (Finset.subset_univ I)).symm
          _ = ∑ i ∈ I, k i := by
              rw [Finset.sum_eq_zero fun i hi ↦ by simp [k, (Finset.mem_sdiff.mp hi).2], zero_add]
          _ = ∑ i : I, (c (e.symm i) + 1) := by
              rw [← Finset.sum_coe_sort I k]
              exact Finset.sum_congr rfl fun i _ ↦ by simp [k, i.2]
          _ = ∑ p : Fin r, (c p + 1) := e.symm.sum_comp (fun p ↦ c p + 1)
          _ = (∑ p : Fin r, c p) + r := by rw [Finset.sum_add_distrib]; simp
          _ = K := by omega
      · ext i; by_cases hi : i ∈ I <;> simp [mem_compSupport, k, hi]
      · ext p; simp [k, (e p).2]
  rw [hbij _ (fun c ↦ ∏ p : Fin r, ∏ q ∈ Finset.univ.filter (fun q ↦ c q < c p),
      (w (e p).1 - w (e q).1 - α) / (w (e p).1 - w (e q).1)) ?_,
    hbij (fun _ ↦ (1 : F)) (fun _ ↦ (1 : F)) (fun _ _ ↦ rfl)]
  · rw [Finset.sum_const, nsmul_one]
    exact sum_perm_prod_lt_eq_card r S
      (fun c σ hc ↦ (comp_perm_mem_weakCompositions σ).mpr hc) α (fun p ↦ w (e p).1)
      (fun p q hpq ↦ hw (e p).1 (e q).1 fun heq ↦ hpq (e.injective (Subtype.ext heq)))
  · intro k hk
    obtain ⟨_, hsup⟩ := Finset.mem_filter.mp hk
    have hge : ∀ p : Fin r, 1 ≤ k (e p).1 := fun p ↦ by
      have hm : (e p).1 ∈ compSupport k := hsup.symm ▸ (e p).2
      rw [mem_compSupport] at hm; omega
    rw [← Finset.prod_coe_sort I]
    refine (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun p _ ↦ ?_)
    refine (Finset.prod_bij (fun q _ ↦ (e q).1) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ e.injective (Subtype.ext h)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
    · have hlt : k (e q).1 - 1 < k (e p).1 - 1 := (Finset.mem_filter.mp hq).2
      have hlt' : k (e q).1 < k (e p).1 := by
        generalize ha : k (e p).1 = a, hb : k (e q).1 = b at hlt
        omega
      exact Finset.mem_filter.mpr ⟨(e q).2, hlt'⟩
    · obtain ⟨hjI, hlt⟩ := Finset.mem_filter.mp hj
      obtain ⟨q, hq⟩ := e.surjective ⟨j, hjI⟩
      have h1 : 1 ≤ k (e p).1 := hge p
      have heq_j : (e q).1 = j := congrArg Subtype.val hq
      have hlt' : k (e q).1 < k (e p).1 := heq_j.symm ▸ hlt
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_lt_sub_right (hge q) hlt'⟩,
        heq_j⟩

/-- **Section 3 Comment 1 rational scaling limit (`main.tex:476-484`)**: rescaling
`(x, y, α) ↦ (ε x, ε y, ε α)` in `\label{I2}`, the difference
`ratSumLHS (ε α) K (ε x) (ε y) - ratSumRHS (ε α) K (ε x) (ε y)` converges as `ε → 0⁺` to
`ratScaledDiffH α K x y`. -/
theorem tendsto_ratDiff_zero_limit {n : ℕ} (α : ℂ) (K : ℕ) {x y : Fin n → ℂ}
    (hxx : ∀ i j, i ≠ j → x i ≠ x j) (hyy : ∀ a b, a ≠ b → y a ≠ y b)
    (hxy : ∀ j a, x j ≠ y a) :
    Tendsto (fun ε : ℝ ↦
        ratSumLHS ((ε : ℂ) * α) K (fun i ↦ (ε : ℂ) * x i) (fun a ↦ (ε : ℂ) * y a) -
          ratSumRHS ((ε : ℂ) * α) K (fun i ↦ (ε : ℂ) * x i) (fun a ↦ (ε : ℂ) * y a))
      (𝓝[>] (0 : ℝ)) (𝓝 (ratScaledDiffH α K x y)) := by
  have hc_eps : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have h1_lim : ∀ m : ℕ, Tendsto (fun ε : ℝ ↦
      (ascPochhammer ℂ m).eval (1 + (ε : ℂ) * α) / (m.factorial : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := fun m ↦ by
    have hprod : Tendsto (fun ε : ℝ ↦ (ascPochhammer ℂ m).eval (1 + (ε : ℂ) * α))
        (𝓝[>] (0 : ℝ)) (𝓝 ((m.factorial : ℂ))) := by
      rw [← ascPochhammer_eval_one ℂ m, ascPochhammer_eval_eq_prod_range]
      simp_rw [ascPochhammer_eval_eq_prod_range]
      refine tendsto_finset_prod_rk (Finset.range m) fun r _ ↦ ?_
      have hc : ContinuousAt (fun ε : ℝ ↦ 1 + (ε : ℂ) * α + (r : ℂ)) 0 :=
        (continuousAt_const.add (hc_eps.mul continuousAt_const)).add continuousAt_const
      simpa [zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simpa [div_self hfac] using hprod.div_const (m.factorial : ℂ)
  have hL_term : ∀ k ∈ weakCompositions n K, Tendsto (fun ε : ℝ ↦
      ratTermLHS ((ε : ℂ) * α) (fun i ↦ (ε : ℂ) * x i) (fun a ↦ (ε : ℂ) * y a) k)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∏ i ∈ compSupport k,
          ((∏ j ∈ Finset.univ \ compSupport k, (x i - x j - α) / (x i - x j)) *
            ∏ a : Fin n, (x i - y a + α) / (x i - y a))) *
        ∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).filter (fun j ↦ k j < k i),
          (x i - x j - α) / (x i - x j))) := fun k _ ↦ by
    simp only [ratTermLHS_def]
    have hp1 : Tendsto (fun ε : ℝ ↦ ∏ i : Fin n,
        (ascPochhammer ℂ (k i)).eval (1 + (ε : ℂ) * α) / ((k i).factorial : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_finset_prod_rk Finset.univ fun i _ ↦ h1_lim (k i)
    have hp2 : Tendsto (fun ε : ℝ ↦ ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        (ascPochhammer ℂ (k i)).eval
          ((ε : ℂ) * x i - (ε : ℂ) * x j - (k j : ℂ) - (ε : ℂ) * α) /
          (ascPochhammer ℂ (k i)).eval ((ε : ℂ) * x i - (ε : ℂ) * x j - (k j : ℂ)))
        (𝓝[>] 0)
        (𝓝 (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          if k j < k i then (x i - x j - α) / (x i - x j) else 1)) := by
      refine tendsto_finset_prod_rk Finset.univ fun i _ ↦
        tendsto_finset_prod_rk (Finset.univ.erase i) fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have harg1 : ∀ ε : ℝ, (ε : ℂ) * x i - (ε : ℂ) * x j - (k j : ℂ) - (ε : ℂ) * α =
          (ε : ℂ) * (x i - x j - α) - (k j : ℂ) := fun _ ↦ by ring
      have harg2 : ∀ ε : ℝ, (ε : ℂ) * x i - (ε : ℂ) * x j - (k j : ℂ) =
          (ε : ℂ) * (x i - x j) - (k j : ℂ) := fun _ ↦ by ring
      simp_rw [harg1, harg2]
      exact tendsto_ascPochhammer_scaled_div (x i - x j - α) (x i - x j) (k i) (k j)
        (sub_ne_zero.mpr (hxx i j hij))
    have hp3 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n, ∏ j : Fin n,
        (ascPochhammer ℂ (k j)).eval ((ε : ℂ) * x j - (ε : ℂ) * y a + (ε : ℂ) * α) /
          (ascPochhammer ℂ (k j)).eval ((ε : ℂ) * x j - (ε : ℂ) * y a))
        (𝓝[>] 0)
        (𝓝 (∏ a : Fin n, ∏ j : Fin n,
          if 0 < k j then (x j - y a + α) / (x j - y a) else 1)) := by
      refine tendsto_finset_prod_rk Finset.univ fun a _ ↦
        tendsto_finset_prod_rk Finset.univ fun j _ ↦ ?_
      have harg1 : ∀ ε : ℝ, (ε : ℂ) * x j - (ε : ℂ) * y a + (ε : ℂ) * α =
          (ε : ℂ) * (x j - y a + α) - ((0 : ℕ) : ℂ) := fun _ ↦ by simp; ring
      have harg2 : ∀ ε : ℝ, (ε : ℂ) * x j - (ε : ℂ) * y a =
          (ε : ℂ) * (x j - y a) - ((0 : ℕ) : ℂ) := fun _ ↦ by simp; ring
      simp_rw [harg1, harg2]
      exact tendsto_ascPochhammer_scaled_div (x j - y a + α) (x j - y a) (k j) 0
        (sub_ne_zero.mpr (hxy j a))
    have hval_eq : 1 * (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          if k j < k i then (x i - x j - α) / (x i - x j) else 1) *
        (∏ a : Fin n, ∏ j : Fin n, if 0 < k j then (x j - y a + α) / (x j - y a) else 1) =
        (∏ i ∈ compSupport k,
          ((∏ j ∈ Finset.univ \ compSupport k, (x i - x j - α) / (x i - x j)) *
            ∏ a : Fin n, (x i - y a + α) / (x i - y a))) *
        ∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).filter (fun j ↦ k j < k i),
          (x i - x j - α) / (x i - x j) := by
      rw [one_mul, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
      have hmix : (∏ j : Fin n, ∏ a : Fin n,
            if 0 < k j then (x j - y a + α) / (x j - y a) else 1) =
          ∏ i ∈ compSupport k, ∏ a : Fin n, (x i - y a + α) / (x i - y a) := by
        rw [← Finset.prod_subset (Finset.subset_univ (compSupport k))]
        · refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun a _ ↦ ?_
          have hip : 0 < k i := Nat.pos_of_ne_zero (mem_compSupport.mp hi)
          simp only [hip, ↓reduceIte]
        · intro i _ hi
          rw [mem_compSupport, not_not] at hi
          simp [hi]
      have hdiag : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            if k j < k i then (x i - x j - α) / (x i - x j) else 1) =
          (∏ i ∈ compSupport k, ∏ j ∈ Finset.univ \ compSupport k,
            (x i - x j - α) / (x i - x j)) *
          (∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).filter (fun j ↦ k j < k i),
            (x i - x j - α) / (x i - x j)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_subset (Finset.subset_univ (compSupport k))]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi_pos : 0 < k i := Nat.pos_of_ne_zero (mem_compSupport.mp hi)
          rw [← Finset.prod_filter]
          have hpart : (Finset.univ.erase i).filter (fun j ↦ k j < k i) =
              (Finset.univ \ compSupport k) ∪ (compSupport k).filter (fun j ↦ k j < k i) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
              Finset.mem_union, Finset.mem_sdiff, mem_compSupport, not_not]
            exact ⟨fun ⟨_, hlt⟩ ↦ by
                by_cases hj : k j = 0
                · exact Or.inl hj
                · exact Or.inr ⟨hj, hlt⟩,
              fun h ↦ h.elim
                (fun hj0 ↦ ⟨fun hji ↦ by rw [hji] at hj0; omega, hj0 ▸ hi_pos⟩)
                (fun ⟨_, hlt⟩ ↦ ⟨fun hji ↦ by rw [hji] at hlt; exact lt_irrefl _ hlt, hlt⟩)⟩
          have hdisj : Disjoint (Finset.univ \ compSupport k)
              ((compSupport k).filter (fun j ↦ k j < k i)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1
          rw [hpart, Finset.prod_union hdisj]
        · intro i _ hi
          rw [mem_compSupport, not_not] at hi
          simp [hi]
      rw [hmix, hdiag, Finset.prod_mul_distrib]; ring
    rw [← hval_eq]
    exact (hp1.mul hp2).mul hp3
  have hR_term : ∀ k ∈ weakCompositions n K, Tendsto (fun ε : ℝ ↦
      ratTermRHS ((ε : ℂ) * α) (fun i ↦ (ε : ℂ) * x i) (fun a ↦ (ε : ℂ) * y a) k)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∏ a ∈ compSupport k,
          ((∏ b ∈ Finset.univ \ compSupport k, (y a - y b + α) / (y a - y b)) *
            ∏ j : Fin n, (x j - y a + α) / (x j - y a))) *
        ∏ b ∈ compSupport k, ∏ a ∈ (compSupport k).filter (fun a ↦ k a < k b),
          (y b - y a - (-α)) / (y b - y a))) := fun k _ ↦ by
    simp only [ratTermRHS_def]
    have hp1 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n,
        (ascPochhammer ℂ (k a)).eval (1 + (ε : ℂ) * α) / ((k a).factorial : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_finset_prod_rk Finset.univ fun a _ ↦ h1_lim (k a)
    have hp2 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
        (ascPochhammer ℂ (k b)).eval
          ((ε : ℂ) * y a - (ε : ℂ) * y b - (k a : ℂ) - (ε : ℂ) * α) /
          (ascPochhammer ℂ (k b)).eval ((ε : ℂ) * y a - (ε : ℂ) * y b - (k a : ℂ)))
        (𝓝[>] 0)
        (𝓝 (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          if k a < k b then (y a - y b - α) / (y a - y b) else 1)) := by
      refine tendsto_finset_prod_rk Finset.univ fun a _ ↦
        tendsto_finset_prod_rk (Finset.univ.erase a) fun b hb ↦ ?_
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      have harg1 : ∀ ε : ℝ, (ε : ℂ) * y a - (ε : ℂ) * y b - (k a : ℂ) - (ε : ℂ) * α =
          (ε : ℂ) * (y a - y b - α) - (k a : ℂ) := fun _ ↦ by ring
      have harg2 : ∀ ε : ℝ, (ε : ℂ) * y a - (ε : ℂ) * y b - (k a : ℂ) =
          (ε : ℂ) * (y a - y b) - (k a : ℂ) := fun _ ↦ by ring
      simp_rw [harg1, harg2]
      exact tendsto_ascPochhammer_scaled_div (y a - y b - α) (y a - y b) (k b) (k a)
        (sub_ne_zero.mpr (hyy a b hab))
    have hp3 : Tendsto (fun ε : ℝ ↦ ∏ a : Fin n, ∏ j : Fin n,
        (ascPochhammer ℂ (k a)).eval ((ε : ℂ) * x j - (ε : ℂ) * y a + (ε : ℂ) * α) /
          (ascPochhammer ℂ (k a)).eval ((ε : ℂ) * x j - (ε : ℂ) * y a))
        (𝓝[>] 0)
        (𝓝 (∏ a : Fin n, ∏ j : Fin n,
          if 0 < k a then (x j - y a + α) / (x j - y a) else 1)) := by
      refine tendsto_finset_prod_rk Finset.univ fun a _ ↦
        tendsto_finset_prod_rk Finset.univ fun j _ ↦ ?_
      have harg1 : ∀ ε : ℝ, (ε : ℂ) * x j - (ε : ℂ) * y a + (ε : ℂ) * α =
          (ε : ℂ) * (x j - y a + α) - ((0 : ℕ) : ℂ) := fun _ ↦ by simp; ring
      have harg2 : ∀ ε : ℝ, (ε : ℂ) * x j - (ε : ℂ) * y a =
          (ε : ℂ) * (x j - y a) - ((0 : ℕ) : ℂ) := fun _ ↦ by simp; ring
      simp_rw [harg1, harg2]
      exact tendsto_ascPochhammer_scaled_div (x j - y a + α) (x j - y a) (k a) 0
        (sub_ne_zero.mpr (hxy j a))
    have hval_eq : 1 * (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          if k a < k b then (y a - y b - α) / (y a - y b) else 1) *
        (∏ a : Fin n, ∏ j : Fin n, if 0 < k a then (x j - y a + α) / (x j - y a) else 1) =
        (∏ a ∈ compSupport k,
          ((∏ b ∈ Finset.univ \ compSupport k, (y a - y b + α) / (y a - y b)) *
            ∏ j : Fin n, (x j - y a + α) / (x j - y a))) *
        ∏ b ∈ compSupport k, ∏ a ∈ (compSupport k).filter (fun a ↦ k a < k b),
          (y b - y a - (-α)) / (y b - y a) := by
      rw [one_mul]
      have hmix : (∏ a : Fin n, ∏ j : Fin n,
            if 0 < k a then (x j - y a + α) / (x j - y a) else 1) =
          ∏ a ∈ compSupport k, ∏ j : Fin n, (x j - y a + α) / (x j - y a) := by
        rw [← Finset.prod_subset (Finset.subset_univ (compSupport k))]
        · refine Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          have hap : 0 < k a := Nat.pos_of_ne_zero (mem_compSupport.mp ha)
          simp only [hap, ↓reduceIte]
        · intro a _ ha; rw [mem_compSupport, not_not] at ha; simp [ha]
      have hswap_prod : (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
            if k a < k b then (y a - y b - α) / (y a - y b) else 1) =
          ∏ b : Fin n, ∏ a ∈ Finset.univ.erase b,
            if k a < k b then (y b - y a + α) / (y b - y a) else 1 := by
        have hp_ext : ∀ a : Fin n,
            (∏ b ∈ Finset.univ.erase a,
              if k a < k b then (y a - y b - α) / (y a - y b) else 1) =
            ∏ b : Fin n, if k a < k b then (y b - y a + α) / (y b - y a) else 1 := fun a ↦ by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          simp only [lt_irrefl, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun b _ ↦ ?_
          split_ifs with h
          · have h1 : y a - y b - α = -(y b - y a + α) := by ring
            have h2 : y a - y b = -(y b - y a) := by ring
            rw [h1, h2, neg_div_neg_eq]
          · rfl
        simp_rw [hp_ext]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
        simp only [lt_irrefl, ↓reduceIte, one_mul]
      have hdiag : (∏ b : Fin n, ∏ a ∈ Finset.univ.erase b,
            if k a < k b then (y b - y a + α) / (y b - y a) else 1) =
          (∏ b ∈ compSupport k, ∏ a ∈ Finset.univ \ compSupport k,
            (y b - y a + α) / (y b - y a)) *
          (∏ b ∈ compSupport k, ∏ a ∈ (compSupport k).filter (fun a ↦ k a < k b),
            (y b - y a - (-α)) / (y b - y a)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_subset (Finset.subset_univ (compSupport k))]
        · refine Finset.prod_congr rfl fun b hb ↦ ?_
          have hb_pos : 0 < k b := Nat.pos_of_ne_zero (mem_compSupport.mp hb)
          rw [← Finset.prod_filter]
          have hpart : (Finset.univ.erase b).filter (fun a ↦ k a < k b) =
              (Finset.univ \ compSupport k) ∪ (compSupport k).filter (fun a ↦ k a < k b) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
              Finset.mem_union, Finset.mem_sdiff, mem_compSupport, not_not]
            exact ⟨fun ⟨_, hlt⟩ ↦ by
                by_cases ha : k a = 0
                · exact Or.inl ha
                · exact Or.inr ⟨ha, hlt⟩,
              fun h ↦ h.elim
                (fun ha0 ↦ ⟨fun hab ↦ by rw [hab] at ha0; omega, ha0 ▸ hb_pos⟩)
                (fun ⟨_, hlt⟩ ↦ ⟨fun hab ↦ by rw [hab] at hlt; exact lt_irrefl _ hlt, hlt⟩)⟩
          have hdisj : Disjoint (Finset.univ \ compSupport k)
              ((compSupport k).filter (fun a ↦ k a < k b)) := by
            rw [Finset.disjoint_left]; intro a h1 h2
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1
          rw [hpart, Finset.prod_union hdisj]
          simp_rw [sub_neg_eq_add]
        · intro b _ hb; rw [mem_compSupport, not_not] at hb; simp [hb]
      rw [hmix, hswap_prod, hdiag, Finset.prod_mul_distrib]; ring
    rw [← hval_eq]
    exact (hp1.mul hp2).mul hp3
  have hsumL_eq : (∑ k ∈ weakCompositions n K,
        (∏ i ∈ compSupport k,
          ((∏ j ∈ Finset.univ \ compSupport k, (x i - x j - α) / (x i - x j)) *
            ∏ a : Fin n, (x i - y a + α) / (x i - y a))) *
        ∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).filter (fun j ↦ k j < k i),
          (x i - x j - α) / (x i - x j)) = ratScaledLHS α K x y := by
    rw [ratScaledLHS_eq_compSupport]
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simp
    · rw [sum_weakCompositions_by_support_of_pos n hKpos,
        sum_weakCompositions_by_support_of_pos n hKpos]
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun I hI ↦ ?_
      have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
      have hrK : r ≤ K := le_trans (Finset.mem_Icc.mp hr).2 (min_le_right n K)
      have hcongr1 : (∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
            (∏ i ∈ compSupport k,
              ((∏ j ∈ Finset.univ \ compSupport k, (x i - x j - α) / (x i - x j)) *
                ∏ a : Fin n, (x i - y a + α) / (x i - y a))) *
            ∏ i ∈ compSupport k, ∏ j ∈ (compSupport k).filter (fun j ↦ k j < k i),
              (x i - x j - α) / (x i - x j)) =
          (∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, (x i - x j - α) / (x i - x j)) *
              ∏ a : Fin n, (x i - y a + α) / (x i - y a))) *
            ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
              ∏ i ∈ I, ∏ j ∈ I.filter (fun j ↦ k j < k i), (x i - x j - α) / (x i - x j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      have hcongr2 : (∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
            ∏ i ∈ compSupport k,
              ((∏ j ∈ Finset.univ \ compSupport k, (x i - x j - α) / (x i - x j)) *
                ∏ a : Fin n, (x i - y a + α) / (x i - y a))) =
          (∏ i ∈ I, ((∏ j ∈ Finset.univ \ I, (x i - x j - α) / (x i - x j)) *
              ∏ a : Fin n, (x i - y a + α) / (x i - y a))) *
            ∑ _k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), (1 : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, mul_one]
      rw [hcongr1, hcongr2, sum_filter_compSupport_lt_eq hIcard hrK α x hxx]
  have hsumR_eq : (∑ k ∈ weakCompositions n K,
        (∏ a ∈ compSupport k,
          ((∏ b ∈ Finset.univ \ compSupport k, (y a - y b + α) / (y a - y b)) *
            ∏ j : Fin n, (x j - y a + α) / (x j - y a))) *
        ∏ b ∈ compSupport k, ∏ a ∈ (compSupport k).filter (fun a ↦ k a < k b),
          (y b - y a - (-α)) / (y b - y a)) = ratScaledRHS α K x y := by
    rw [ratScaledRHS_eq_compSupport]
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simp
    · rw [sum_weakCompositions_by_support_of_pos n hKpos,
        sum_weakCompositions_by_support_of_pos n hKpos]
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun I hI ↦ ?_
      have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
      have hrK : r ≤ K := le_trans (Finset.mem_Icc.mp hr).2 (min_le_right n K)
      have hcongr1 : (∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
            (∏ a ∈ compSupport k,
              ((∏ b ∈ Finset.univ \ compSupport k, (y a - y b + α) / (y a - y b)) *
                ∏ j : Fin n, (x j - y a + α) / (x j - y a))) *
            ∏ b ∈ compSupport k, ∏ a ∈ (compSupport k).filter (fun a ↦ k a < k b),
              (y b - y a - (-α)) / (y b - y a)) =
          (∏ a ∈ I, ((∏ b ∈ Finset.univ \ I, (y a - y b + α) / (y a - y b)) *
              ∏ j : Fin n, (x j - y a + α) / (x j - y a))) *
            ∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
              ∏ b ∈ I, ∏ a ∈ I.filter (fun a ↦ k a < k b),
                (y b - y a - (-α)) / (y b - y a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      have hcongr2 : (∑ k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I),
            ∏ a ∈ compSupport k,
              ((∏ b ∈ Finset.univ \ compSupport k, (y a - y b + α) / (y a - y b)) *
                ∏ j : Fin n, (x j - y a + α) / (x j - y a))) =
          (∏ a ∈ I, ((∏ b ∈ Finset.univ \ I, (y a - y b + α) / (y a - y b)) *
              ∏ j : Fin n, (x j - y a + α) / (x j - y a))) *
            ∑ _k ∈ (weakCompositions n K).filter (fun k ↦ compSupport k = I), (1 : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, mul_one]
      rw [hcongr1, hcongr2, sum_filter_compSupport_lt_eq hIcard hrK (-α) y hyy]
  rw [ratScaledDiffH, ← hsumL_eq, ← hsumR_eq]
  exact (tendsto_finset_sum_rk (weakCompositions n K) hL_term).sub
    (tendsto_finset_sum_rk (weakCompositions n K) hR_term)

/-- **Scaled rational identity `\mathcal{H}_K = 0` (`\label{A1}`, `main.tex:479-484`)**: derived
directly from `rationalHypergeometricIdentity` via `tendsto_ratDiff_zero_limit`. -/
theorem ratScaledDiffH_eq_zero {n : ℕ} (α : ℂ) (K : ℕ) {x y : Fin n → ℂ}
    (hxx : ∀ i j, i ≠ j → x i ≠ x j) (hyy : ∀ a b, a ≠ b → y a ≠ y b)
    (hxy : ∀ j a, x j ≠ y a) :
    ratScaledDiffH α K x y = 0 := by
  have _ : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hc_eps : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have hev_xx : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      ∀ p ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (ε : ℂ) * x i - (ε : ℂ) * x j ≠ (p : ℂ) :=
    Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all_finset (Finset.univ.erase i) |>.mpr fun j hj ↦
        Filter.eventually_all_finset (Finset.Ioo (-(K : ℤ)) (K : ℤ)) |>.mpr fun p _ ↦ by
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          by_cases hp0 : p = 0
          · subst hp0
            filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε) heq
            have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
            exact sub_ne_zero.mpr (hxx i j hij)
              (mul_left_cancel₀ hε0 (by linear_combination heq))
          · have hp_ne : (0 : ℂ) ≠ (p : ℂ) := by exact_mod_cast Ne.symm hp0
            have hc : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * x i - (ε : ℂ) * x j) 0 :=
              (hc_eps.mul continuousAt_const).sub (hc_eps.mul continuousAt_const)
            have h0 : (0 : ℂ) * x i - (0 : ℂ) * x j ≠ (p : ℂ) := by simpa using hp_ne
            exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne h0
  have hev_yy : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      ∀ p ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (ε : ℂ) * y a - (ε : ℂ) * y b ≠ (p : ℂ) :=
    Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.univ.erase a) |>.mpr fun b hb ↦
        Filter.eventually_all_finset (Finset.Ioo (-(K : ℤ)) (K : ℤ)) |>.mpr fun p _ ↦ by
          have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
          by_cases hp0 : p = 0
          · subst hp0
            filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε) heq
            have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
            exact sub_ne_zero.mpr (hyy a b hab)
              (mul_left_cancel₀ hε0 (by linear_combination heq))
          · have hp_ne : (0 : ℂ) ≠ (p : ℂ) := by exact_mod_cast Ne.symm hp0
            have hc : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * y a - (ε : ℂ) * y b) 0 :=
              (hc_eps.mul continuousAt_const).sub (hc_eps.mul continuousAt_const)
            have h0 : (0 : ℂ) * y a - (0 : ℂ) * y b ≠ (p : ℂ) := by simpa using hp_ne
            exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne h0
  have hev_xy : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ j : Fin n, ∀ a : Fin n,
      ∀ r ∈ Finset.range K, (ε : ℂ) * x j - (ε : ℂ) * y a ≠ -(r : ℂ) :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.range K) |>.mpr fun r _ ↦ by
        by_cases hr0 : r = 0
        · subst hr0
          filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε) heq
          have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
          exact sub_ne_zero.mpr (hxy j a)
            (mul_left_cancel₀ hε0 (by simpa using (show (ε : ℂ) * (x j - y a) = 0 by
              linear_combination heq)))
        · have hr_ne : (0 : ℂ) ≠ -(r : ℂ) :=
            (neg_ne_zero.mpr (show (r : ℂ) ≠ 0 by exact_mod_cast hr0)).symm
          have hc : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * x j - (ε : ℂ) * y a) 0 :=
            (hc_eps.mul continuousAt_const).sub (hc_eps.mul continuousAt_const)
          have h0 : (0 : ℂ) * x j - (0 : ℂ) * y a ≠ -(r : ℂ) := by simpa using hr_ne
          exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne h0
  have hev0 : (fun ε : ℝ ↦
      ratSumLHS ((ε : ℂ) * α) K (fun i ↦ (ε : ℂ) * x i) (fun a ↦ (ε : ℂ) * y a) -
        ratSumRHS ((ε : ℂ) * α) K (fun i ↦ (ε : ℂ) * x i) (fun a ↦ (ε : ℂ) * y a)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [hev_xx, hev_yy, hev_xy] with ε h1 h2 h3
    refine sub_eq_zero.mpr (rationalHypergeometricIdentity ((ε : ℂ) * α) ?_)
    exact
      { hxx := fun i j hij p hlo hhi ↦
          h1 i j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) p
            (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
        hyy := fun a b hab p hlo hhi ↦
          h2 a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) p
            (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
        hxy := fun j a r hr ↦ h3 j a r (Finset.mem_range.mpr hr) }
  exact tendsto_nhds_unique (tendsto_ratDiff_zero_limit α K hxx hyy hxy)
    (tendsto_const_nhds.congr' hev0.symm)

end Papers.arxiv_2303_07350

end
