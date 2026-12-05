module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.CovMatrices
public import Papers.arxiv_2312_15774.Overlaps

import Mathlib.Tactic
import all Papers.arxiv_2312_15774.ErrataBasis

/-!
# Source Discrepancies: Moment Growth and Asymptotic Covariance `C_0`

This module records formal counterexamples on canonical Ghatak-Sherrington spin-glass carriers
under the standing high-temperature hypotheses (`1 ≤ S`, `1 ≤ N`, `0 ≤ β < betaTilde S`,
`0 ≤ h`, `D : ℝ`) for higher-moment and covariance discrepancies in `arXiv:2312.15774v1`.
All proofs use only standard Lean axioms.

## Main declarations

- **Higher-moment growth factor in `k`**: `counterexample_cor_moment_bound_no_k`.
- **Asymptotic covariance `C_0` prefactor and squaring**: `literalScaledCovC0`,
  `literalScaledCovC0_def`, `counterexample_covC0_missing_half`,
  `counterexample_covC0_sq_mismatch`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - `\label{cor: moment bound}` (line 661), `\label{thm: var ST}` (line 1959),
    `\label{thm:main}` (line 221).
-/

public section

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open scoped Spin

/-! ### 6. Corollary 3.8 (`\label{cor: moment bound}`): Missing Growth Factor `k` in `(C' / N)^k` -/

private lemma sum_pow_eq_sum_pi {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∀ m : ℕ, (∑ i : ι, f i) ^ m = ∑ u : Fin m → ι, ∏ j : Fin m, f (u j)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', sum_pow_eq_sum_pi f m, Finset.sum_mul_sum,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ι)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fin.prod_univ_succ]; simp

private lemma factorial_mul_pow_le_add_factorial :
    ∀ a m : ℕ, a.factorial * a ^ m ≤ (a + m).factorial
  | _, 0 => by simp
  | a, m + 1 => by
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ']
    calc
      a.factorial * (a * a ^ m) = a * (a.factorial * a ^ m) := by ring
      _ ≤ (a + m + 1) * (a + m).factorial :=
        Nat.mul_le_mul (by omega) (factorial_mul_pow_le_add_factorial a m)

/-- Counterexample for the `k`-free upper bound `(C' / N)^k` in Corollary 3.8
(`\label{cor: moment bound}`, `main.tex:661`): at standing high-temperature parameter
`β = 0 ∈ [0, betaTilde 1)` with `S = 1`, `D = 0`, `h = 0`, no constant `C' > 0` satisfies
`ν((R^-_{0, 1} - q)^{2k}) ≤ (C' / N)^k` uniformly over all `k ≥ 1` and `N ≥ 1`, because Gaussian /
multinomial pairing moments grow at rate `((2k - 1)!! / N^k) = Θ((k / N)^k)`. -/
theorem counterexample_cor_moment_bound_no_k :
    (0 : ℝ) ∈ Set.Ico (0 : ℝ) (betaTilde 1) ∧
      ¬ ∃ C' : ℝ, 0 < C' ∧
        ∀ (k N : ℕ) (hN : 1 ≤ N), 1 ≤ k →
          nu (N := N) (S := 1) (n := 2) 0 0 0
              (fun σ ↦
                (overlapMinus hN 0 1 σ - targetOverlap 1 0 0 0 (0 : Fin 2) 1) ^ (2 * k)) ≤
            (C' / (N : ℝ)) ^ k := by
  refine ⟨⟨le_rfl, betaTilde_pos 1⟩, ?_⟩
  rintro ⟨C', hC'_pos, hbd⟩
  let k : ℕ := Nat.ceil (18 * C') + 1
  have hk1 : 1 ≤ k := by omega
  let M : ℕ := 3 * k
  let N : ℕ := M + 1
  have hN : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq0 : targetOverlap 1 0 0 0 (0 : Fin 2) 1 = 0 := by
    rw [targetOverlap_of_ne 1 0 0 0 (by decide : (0 : Fin 2) ≠ 1),
      (fixedPoint_spin_one_zero_field le_rfl (betaTilde_pos 1)).1]
  have hinst := hbd k N hN hk1
  rw [hq0] at hinst
  let ιM : Fin M ↪ Fin N := Fin.castLEEmb (by omega : M ≤ N)
  let X : Fin M → (Fin 2 → Config N 1) → ℝ := fun i σ ↦
    Spin.toReal (σ 0 (ιM i)) * Spin.toReal (σ 1 (ιM i))
  have hw1 : ∀ (g : Disorder N) (τ : Config N 1), gibbsWeight 0 0 0 g τ = 1 := fun g τ ↦ by
    simp [gibbsWeight_def, hamiltonian_def]
  have hZ : ∀ g : Disorder N, partitionFun (N := N) (S := 1) 0 0 0 g = (3 : ℝ) ^ N := fun g ↦ by
    rw [partitionFun_def]
    simp_rw [hw1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Spin.card 1,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hnu_uniform : ∀ F : (Fin 2 → Config N 1) → ℝ,
      nu (N := N) (S := 1) (n := 2) 0 0 0 F =
        (∑ σ : Fin 2 → Config N 1, F σ) / ((3 : ℝ) ^ N) ^ 2 := fun F ↦ by
    rw [nu_def]
    have hq : ∀ g : Disorder N, quenchedExpect (N := N) (S := 1) (n := 2) 0 0 0 g F =
        (∑ σ : Fin 2 → Config N 1, F σ) / ((3 : ℝ) ^ N) ^ 2 := fun g ↦ by
      rw [quenchedExpect_def, hZ g]; simp [hw1]
    simp_rw [hq, integral_const, probReal_univ, one_smul]
  let term : (Fin (2 * k) → Fin M) → ℝ := fun u ↦
    ((∑ τ : Config N 1, ∏ j : Fin (2 * k), Spin.toReal (τ (ιM (u j)))) / (3 : ℝ) ^ N) ^ 2
  have hterm_nonneg : ∀ u, 0 ≤ term u := fun _ ↦ sq_nonneg _
  have hmom_eq : nu (N := N) (S := 1) (n := 2) 0 0 0
      (fun σ ↦ (overlapMinus hN 0 1 σ - 0) ^ (2 * k)) =
      (∑ u : Fin (2 * k) → Fin M, term u) / (N : ℝ) ^ (2 * k) := by
    have hrew : (fun σ : Fin 2 → Config N 1 ↦ (overlapMinus hN 0 1 σ - 0) ^ (2 * k)) =
        fun σ ↦ (∑ u : Fin (2 * k) → Fin M, ∏ j : Fin (2 * k), X (u j) σ) / (N : ℝ) ^ (2 * k) := by
      ext σ
      rw [sub_zero, overlapMinus_eq_sum_init hN 0 1 σ, div_pow,
        ← sum_pow_eq_sum_pi (fun i : Fin M ↦ X i σ) (2 * k)]
      rfl
    rw [hrew, nu_div_const, hnu_uniform]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsq_sum : (∑ σ : Fin 2 → Config N 1, ∏ j : Fin (2 * k), X (u j) σ) =
        (∑ τ : Config N 1, ∏ j : Fin (2 * k), Spin.toReal (τ (ιM (u j)))) ^ 2 := by
      rw [← Equiv.sum_comp (finTwoArrowEquiv (Config N 1)).symm, Fintype.sum_prod_type, sq,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      rw [← Finset.prod_mul_distrib]; rfl
    rw [hsq_sum]; dsimp [term]; rw [div_pow]
  let Dset := {s : Finset (Fin M) // s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin M))}
  let pairEquiv : Fin (2 * k) ≃ Fin k × Fin 2 :=
    (finCongr (by omega : 2 * k = k * 2)).trans finProdFinEquiv.symm
  let Φ : Dset × Equiv.Perm (Fin (2 * k)) → (Fin (2 * k) → Fin M) := fun x j ↦
    (x.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp x.1.2).2) (pairEquiv (x.2 j)).1
  have hterm_Φ : ∀ x : Dset × Equiv.Perm (Fin (2 * k)), term (Φ x) = (4 / 9 : ℝ) ^ k := by
    rintro ⟨⟨s, hs⟩, π⟩
    have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    let emb : Fin k ↪ Fin N := (s.orderEmbOfFin hscard).toEmbedding.trans ιM
    have hprod_eq : ∀ τ : Config N 1,
        (∏ j : Fin (2 * k), Spin.toReal (τ (ιM (Φ (⟨s, hs⟩, π) j)))) =
          ∏ r : Fin k, (Spin.toReal (τ (emb r))) ^ 2 := fun τ ↦ by
      dsimp [Φ, emb]
      rw [← Equiv.prod_comp π.symm, ← Equiv.prod_comp pairEquiv.symm, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Fin.prod_univ_two]
      simp [sq]
    have hss_w : ∀ t : Spin 1, singleSpinWeight 0 0 0 0 0 0 t = 1 := fun t ↦ by
      simp [singleSpinWeight_def]
    have hss_p : singleSpinPart 1 0 0 0 0 0 0 = 3 := by
      rw [singleSpinPart_def, sum_spin_one, hss_w, hss_w, hss_w]; norm_num
    have hss_eq : (∑ τ : Config N 1, ∏ r : Fin k, (Spin.toReal (τ (emb r))) ^ 2) / (3 : ℝ) ^ N =
        (2 / 3 : ℝ) ^ k := by
      have h1 : (∑ τ : Config N 1, ∏ r : Fin k, (Spin.toReal (τ (emb r))) ^ 2) / (3 : ℝ) ^ N =
          singleSpinQuenched (S := 1) (n := N) 0 0 0 0 0 0
            (fun τ ↦ ∏ r : Fin k, (Spin.toReal ((τ ∘ emb) r)) ^ 2) := by
        rw [singleSpinQuenched_def, hss_p]
        simp [hss_w]
      rw [h1, singleSpinQuenched_reindex 0 0 0 0 0 0 emb
        (fun v : Fin k → Spin 1 ↦ ∏ r : Fin k, (Spin.toReal (v r)) ^ 2),
        singleSpinQuenched_def, hss_p]
      simp_rw [hss_w, Finset.prod_const_one, mul_one]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (t : Spin 1) ↦ (Spin.toReal t) ^ 2),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_spin_one]
      simp only [Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
      rw [← div_pow]; congr 1; norm_num
    dsimp [term]
    simp_rw [hprod_eq, hss_eq, ← pow_mul]
    calc
      ((2 / 3 : ℝ) ^ (k * 2)) = ((2 / 3 : ℝ) ^ 2) ^ k := by rw [mul_comm, pow_mul]
      _ = (4 / 9 : ℝ) ^ k := by norm_num
  have hcard_im : (2 * k ^ 2) ^ k ≤ 4 ^ k * (Finset.univ.image Φ).card := by
    have hfib : ∀ u ∈ Finset.univ.image Φ,
        (Finset.univ.filter (fun x ↦ Φ x = u)).card ≤ 4 ^ k := by
      intro u _
      let proj : Dset × Equiv.Perm (Fin (2 * k)) → (Fin (2 * k) → Fin 2) :=
        fun x j ↦ (pairEquiv (x.2 j)).2
      have hinj : Set.InjOn proj ↑(Finset.univ.filter (fun x ↦ Φ x = u)) := by
        rintro ⟨⟨s₁, hs₁⟩, π₁⟩ hx₁ ⟨⟨s₂, hs₂⟩, π₂⟩ hx₂ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have himg : ∀ (s : Finset (Fin M)) (hs : s ∈ Finset.powersetCard k Finset.univ)
            (π : Equiv.Perm (Fin (2 * k))),
            Finset.univ.image (Φ (⟨s, hs⟩, π)) = s := fun s hs π ↦ by
          have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
          have hsub : Finset.univ.image (Φ (⟨s, hs⟩, π)) ⊆ s := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
            exact Finset.orderEmbOfFin_mem s hsc _
          have hsup : Finset.univ.image (s.orderEmbOfFin hsc) ⊆
              Finset.univ.image (Φ (⟨s, hs⟩, π)) := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
            refine Finset.mem_image.mpr ⟨π.symm (pairEquiv.symm (r, 0)), Finset.mem_univ _, ?_⟩
            dsimp [Φ]; simp
          have hc_eq : (Finset.univ.image (s.orderEmbOfFin hsc)).card = s.card := by
            rw [Finset.card_image_of_injective _ (s.orderEmbOfFin hsc).injective,
              Finset.card_univ, Fintype.card_fin, hsc]
          exact Finset.eq_of_subset_of_card_le hsub (hc_eq ▸ Finset.card_le_card hsup)
        have hs_eq : s₁ = s₂ := by
          rw [← himg s₁ hs₁ π₁, ← himg s₂ hs₂ π₂, hx₁, hx₂]
        subst hs_eq
        have hsub_eq : (⟨s₁, hs₁⟩ : Dset) = ⟨s₁, hs₂⟩ := Subtype.ext rfl
        have hπ_eq : π₁ = π₂ := by
          ext j
          have h12 : Φ (⟨s₁, hs₁⟩, π₁) j = Φ (⟨s₁, hs₂⟩, π₂) j := by rw [hx₁, hx₂]
          have hf1 := (s₁.orderEmbOfFin (Finset.mem_powersetCard.mp hs₁).2).injective h12
          have hf2 : (pairEquiv (π₁ j)).2 = (pairEquiv (π₂ j)).2 := congrFun hp j
          exact congrArg Fin.val (pairEquiv.injective (Prod.ext hf1 hf2))
        exact Prod.ext hsub_eq hπ_eq
      have hle_univ : (Finset.univ.filter (fun x ↦ Φ x = u)).card ≤
          (Finset.univ : Finset (Fin (2 * k) → Fin 2)).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hc4 : (Finset.univ : Finset (Fin (2 * k) → Fin 2)).card = 4 ^ k := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
        norm_num
      exact hle_univ.trans_eq hc4
    have hmul_im := Finset.card_le_mul_card_image (f := Φ) Finset.univ (4 ^ k) hfib
    have hD_card : (Finset.univ : Finset (Dset × Equiv.Perm (Fin (2 * k)))).card =
        M.choose k * (2 * k).factorial := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
    rw [hD_card] at hmul_im
    have hc1 : (2 * k).factorial * (2 * k) ^ k ≤ M.choose k * k.factorial * (2 * k).factorial := by
      have hid := Nat.add_choose_mul_factorial_mul_factorial (2 * k) k
      have hM_eq : 2 * k + k = M := by dsimp [M]; omega
      have hid' : M.choose k * k.factorial * (2 * k).factorial = (2 * k + k).factorial := by
        rw [← hM_eq]
        linarith
      rw [hid']
      exact factorial_mul_pow_le_add_factorial (2 * k) k
    have hc1' : (2 * k) ^ k ≤ M.choose k * k.factorial :=
      Nat.le_of_mul_le_mul_left (by simpa only [mul_comm] using hc1) (Nat.factorial_pos (2 * k))
    have hc2 : k.factorial * k ^ k ≤ (2 * k).factorial := by
      simpa only [two_mul] using factorial_mul_pow_le_add_factorial k k
    have hprod_nat : k.factorial * (2 * k ^ 2) ^ k ≤
        k.factorial * (M.choose k * (2 * k).factorial) := by
      calc
        k.factorial * (2 * k ^ 2) ^ k
          = (2 * k) ^ k * (k.factorial * k ^ k) := by
              rw [show 2 * k ^ 2 = (2 * k) * k by ring, mul_pow]; ring
        _ ≤ (M.choose k * k.factorial) * (2 * k).factorial := Nat.mul_le_mul hc1' hc2
        _ = k.factorial * (M.choose k * (2 * k).factorial) := by ring
    exact (Nat.le_of_mul_le_mul_left hprod_nat (Nat.factorial_pos k)).trans hmul_im
  have hsum_ge : ((Finset.univ.image Φ).card : ℝ) * (4 / 9 : ℝ) ^ k ≤
      ∑ u : Fin (2 * k) → Fin M, term u := by
    calc
      ((Finset.univ.image Φ).card : ℝ) * (4 / 9 : ℝ) ^ k
        = ∑ u ∈ Finset.univ.image Φ, (4 / 9 : ℝ) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ u ∈ Finset.univ.image Φ, term u := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
            exact (hterm_Φ x).symm
      _ ≤ ∑ u : Fin (2 * k) → Fin M, term u :=
            Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
  have hcard_real : ((k : ℝ) ^ 2 / 2) ^ k ≤ ((Finset.univ.image Φ).card : ℝ) := by
    have hcast : ((2 * k ^ 2 : ℕ) : ℝ) ^ k ≤ (4 : ℝ) ^ k * ((Finset.univ.image Φ).card : ℝ) := by
      exact_mod_cast hcard_im
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hdiv : ((2 * (k : ℝ) ^ 2) / 4) ^ k ≤ ((Finset.univ.image Φ).card : ℝ) := by
      rw [div_pow, div_le_iff₀ h4pos]
      push_cast at hcast
      linarith
    simpa [show (2 * (k : ℝ) ^ 2) / 4 = (k : ℝ) ^ 2 / 2 by ring] using hdiv
  have hN_le : (N : ℝ) ≤ 4 * (k : ℝ) := by
    have : N ≤ 4 * k := by dsimp [N, M]; omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlower : ((k : ℝ) / 18 / (N : ℝ)) ^ k ≤
      (∑ u : Fin (2 * k) → Fin M, term u) / (N : ℝ) ^ (2 * k) := by
    have hN2k : (N : ℝ) ^ (2 * k) = (N : ℝ) ^ k * (N : ℝ) ^ k := by
      rw [← pow_add, two_mul]
    rw [hN2k, div_pow, le_div_iff₀ (mul_pos (pow_pos hN_pos k) (pow_pos hN_pos k))]
    have hNk_le : (N : ℝ) ^ k ≤ (4 * (k : ℝ)) ^ k := pow_le_pow_left₀ hN_pos.le hN_le k
    calc
      ((k : ℝ) / 18) ^ k / (N : ℝ) ^ k * ((N : ℝ) ^ k * (N : ℝ) ^ k)
        = ((k : ℝ) / 18) ^ k * (N : ℝ) ^ k := by
            field_simp [(pow_pos hN_pos k).ne']
      _ ≤ ((k : ℝ) / 18) ^ k * (4 * (k : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hNk_le (by positivity)
      _ = ((k : ℝ) ^ 2 / 2) ^ k * (4 / 9 : ℝ) ^ k := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ ((Finset.univ.image Φ).card : ℝ) * (4 / 9 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ ≤ ∑ u : Fin (2 * k) → Fin M, term u := hsum_ge
  rw [hmom_eq] at hinst
  have hC'_lt : C' / (N : ℝ) < (k : ℝ) / 18 / (N : ℝ) := by
    refine div_lt_div_of_pos_right ?_ hN_pos
    have hceil : 18 * C' ≤ (Nat.ceil (18 * C') : ℝ) := Nat.le_ceil _
    have hk_cast : (k : ℝ) = (Nat.ceil (18 * C') : ℝ) + 1 := by dsimp [k]; push_cast; ring
    linarith
  have hpow_lt : (C' / (N : ℝ)) ^ k < ((k : ℝ) / 18 / (N : ℝ)) ^ k :=
    pow_lt_pow_left₀ hC'_lt (div_nonneg hC'_pos.le hN_pos.le) (by omega)
  linarith

/-! ### 7. Theorem 4.17 (`\label{thm: var ST}`): `C_0` Prefactor `1 / 2` and `C_0` vs `C_0^2` -/

/-- Finite-`N` covariance formula from Theorem 4.17 (`\label{thm: var ST}`, `main.tex:1959`)
with `1 / N`-scaled `B_1^2, C_1^2` factors, retaining the literal `(1/2 M_2 I_5 + β^2 E K_4) B_1^2`
coefficient without the factor `1 / 2` on `β^2 E K_4`. -/
noncomputable def literalScaledCovC0 (N S : ℕ) (β D h : ℝ) : ℝ :=
  (β ^ 2 / constM S β D h) * (1 / 2 * constM2 S β D h * constI5 S β D h +
      β ^ 2 * constE S β D h * constK4 S β D h) * scaledVarB1 N S β D h +
    (β ^ 2 / constM S β D h) *
      (constM2 S β D h * (2 * constG S β D h - constI3 S β D h) +
        β ^ 2 * constE S β D h * (constE S β D h - constK3 S β D h)) *
        scaledCovC1 N S β D h +
    (1 / ((N : ℝ) * constM S β D h)) * (constM2 S β D h * constI5 S β D h +
      β ^ 2 * constE S β D h * constK4 S β D h)

theorem literalScaledCovC0_def (N S : ℕ) (β D h : ℝ) :
    literalScaledCovC0 N S β D h =
      (β ^ 2 / constM S β D h) * (1 / 2 * constM2 S β D h * constI5 S β D h +
          β ^ 2 * constE S β D h * constK4 S β D h) * scaledVarB1 N S β D h +
        (β ^ 2 / constM S β D h) *
          (constM2 S β D h * (2 * constG S β D h - constI3 S β D h) +
            β ^ 2 * constE S β D h * (constE S β D h - constK3 S β D h)) *
            scaledCovC1 N S β D h +
        (1 / ((N : ℝ) * constM S β D h)) * (constM2 S β D h * constI5 S β D h +
          β ^ 2 * constE S β D h * constK4 S β D h) := by rfl

private lemma literalScaledCovC0_sub_scaledCovC0 (N S : ℕ) (β D h : ℝ) :
    literalScaledCovC0 N S β D h - scaledCovC0 N S β D h =
      (β ^ 4 / (2 * constM S β D h)) * constE S β D h * constK4 S β D h *
        scaledVarB1 N S β D h := by
  simp only [literalScaledCovC0_def, scaledCovC0_def, covC0_def, scaledVarB1_def,
    scaledCovC1_def, div_eq_mul_inv, mul_inv]
  ring

private lemma integral_gaussianReal_pos_of_nonneg {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f (gaussianReal 0 1)) (hf_nn : ∀ η, 0 ≤ f η)
    {η₀ : ℝ} (hη₀ : 0 < f η₀) :
    0 < ∫ η, f η ∂(gaussianReal 0 1) := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf_nn) hf_int]
  exact hf_cont.isOpen_support.measure_pos (gaussianReal 0 1) ⟨η₀, hη₀.ne'⟩

private noncomputable def ssMean1 (β p q η : ℝ) : ℝ :=
  singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ Spin.toReal (s 0))

private noncomputable def ssSqMean1 (β p q η : ℝ) : ℝ :=
  singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ (Spin.toReal (s 0)) ^ 2)

private lemma ssMean1_and_sqMean1_eq (β p q η : ℝ) :
    let a := β * Real.sqrt q * η + 1
    let E := Real.exp (β ^ 2 / 2 * (p - q))
    let w := Real.exp a + Real.exp (-a)
    ssMean1 β p q η = E * (Real.exp a - Real.exp (-a)) / (1 + E * w) ∧
      ssSqMean1 β p q η = E * w / (1 + E * w) ∧
      (ssMean1 β p q η) ^ 2 =
        (ssSqMean1 β p q η) ^ 2 - 4 * E ^ 2 * (1 - ssSqMean1 β p q η) ^ 2 := by
  intro a E w
  have hw_bot : singleSpinWeight β 0 1 p q η (Spin.bot 1) = E * Real.exp (-a) := by
    rw [singleSpinWeight_def, Spin.toReal_bot]
    dsimp [a, E]; rw [← Real.exp_add]; congr 1; ring
  have hw_zero : singleSpinWeight β 0 1 p q η (Spin.zero 1) = 1 := by
    simp [singleSpinWeight_def, Spin.toReal_zero]
  have hw_top : singleSpinWeight β 0 1 p q η (Spin.top 1) = E * Real.exp a := by
    rw [singleSpinWeight_def, Spin.toReal_top]
    dsimp [a, E]; rw [← Real.exp_add]; congr 1; ring
  have hpart : singleSpinPart 1 β 0 1 p q η = 1 + E * w := by
    rw [singleSpinPart_def, sum_spin_one, hw_bot, hw_zero, hw_top]; dsimp [w]; ring
  let e1 : (Fin 1 → Spin 1) ≃ Spin 1 := Equiv.funUnique (Fin 1) (Spin 1)
  have he1 : ∀ t : Spin 1, e1.symm t 0 = t := fun _ ↦ rfl
  have hm1 : ssMean1 β p q η = E * (Real.exp a - Real.exp (-a)) / (1 + E * w) := by
    rw [ssMean1, singleSpinQuenched_def, pow_one, hpart, ← Equiv.sum_comp e1.symm, sum_spin_one]
    simp only [Fin.prod_univ_one, he1, hw_bot, hw_zero, hw_top,
      Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
    ring
  have hm2 : ssSqMean1 β p q η = E * w / (1 + E * w) := by
    rw [ssSqMean1, singleSpinQuenched_def, pow_one, hpart, ← Equiv.sum_comp e1.symm, sum_spin_one]
    simp only [Fin.prod_univ_one, he1, hw_bot, hw_zero, hw_top,
      Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]
    dsimp [w]; ring
  refine ⟨hm1, hm2, ?_⟩
  rw [hm1, hm2]
  have hE : 0 < E := Real.exp_pos _
  have hw_ge : 2 ≤ w := exp_add_exp_neg_ge_two a
  have hden : 1 + E * w ≠ 0 := by positivity
  have hprod : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hden]
  dsimp [w]
  linear_combination -4 * hprod

private lemma ssIdx (β p q η : ℝ) {m : ℕ} (r : Fin m) (f : Spin 1 → ℝ) :
    singleSpinQuenched (S := 1) (n := m) β 0 1 p q η (fun s ↦ f (s r)) =
      singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f (s 0)) :=
  singleSpinQuenched_reindex β 0 1 p q η
    ⟨fun _ ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩ (fun s ↦ f (s 0))

private lemma ssSplit2 (β p q η : ℝ) {m : ℕ} (r₀ r₁ : Fin m) (hne : r₀ ≠ r₁)
    (f₀ f₁ : Spin 1 → ℝ) :
    singleSpinQuenched (S := 1) (n := m) β 0 1 p q η (fun s ↦ f₀ (s r₀) * f₁ (s r₁)) =
      singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₀ (s 0)) *
        singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₁ (s 0)) :=
  singleSpinQuenched_mul_of_disjoint β 0 1 p q η
    ⟨fun _ ↦ r₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    ⟨fun _ ↦ r₁, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    (fun _ _ h ↦ hne h) (fun s ↦ f₀ (s 0)) (fun s ↦ f₁ (s 0))

private lemma ssSplit3 (β p q η : ℝ) {m : ℕ} (r₀ r₁ r₂ : Fin m)
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) (f₀ f₁ f₂ : Spin 1 → ℝ) :
    singleSpinQuenched (S := 1) (n := m) β 0 1 p q η
        (fun s ↦ f₀ (s r₀) * f₁ (s r₁) * f₂ (s r₂)) =
      singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₀ (s 0)) *
        singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₁ (s 0)) *
        singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₂ (s 0)) := by
  let e01 : Fin 2 ↪ Fin m := ⟨![r₀, r₁], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let e2 : Fin 1 ↪ Fin m := ⟨fun _ ↦ r₂, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hd : ∀ i : Fin 2, ∀ j : Fin 1, e01 i ≠ e2 j := fun i _ hij ↦ by
    fin_cases i
    · exact h02 hij
    · exact h12 hij
  have hsp := singleSpinQuenched_mul_of_disjoint (S := 1) β 0 1 p q η e01 e2 hd
    (fun s : Fin 2 → Spin 1 ↦ f₀ (s 0) * f₁ (s 1)) (fun s : Fin 1 → Spin 1 ↦ f₂ (s 0))
  rw [ssSplit2 β p q η 0 1 (by decide) f₀ f₁] at hsp
  exact hsp

private lemma ssSplit4 (β p q η : ℝ) {m : ℕ} (r₀ r₁ r₂ r₃ : Fin m)
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h03 : r₀ ≠ r₃)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) (f₀ f₁ f₂ f₃ : Spin 1 → ℝ) :
    singleSpinQuenched (S := 1) (n := m) β 0 1 p q η
        (fun s ↦ f₀ (s r₀) * f₁ (s r₁) * f₂ (s r₂) * f₃ (s r₃)) =
      singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₀ (s 0)) *
        singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₁ (s 0)) *
        singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₂ (s 0)) *
        singleSpinQuenched (S := 1) (n := 1) β 0 1 p q η (fun s ↦ f₃ (s 0)) := by
  let e012 : Fin 3 ↪ Fin m :=
    ⟨![r₀, r₁, r₂], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let e3 : Fin 1 ↪ Fin m := ⟨fun _ ↦ r₃, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hd : ∀ i : Fin 3, ∀ j : Fin 1, e012 i ≠ e3 j := fun i _ hij ↦ by
    fin_cases i
    · exact h03 hij
    · exact h13 hij
    · exact h23 hij
  have hsp := singleSpinQuenched_mul_of_disjoint (S := 1) β 0 1 p q η e012 e3 hd
    (fun s : Fin 3 → Spin 1 ↦ f₀ (s 0) * f₁ (s 1) * f₂ (s 2)) (fun s : Fin 1 → Spin 1 ↦ f₃ (s 0))
  rw [ssSplit3 β p q η 0 1 2 (by decide) (by decide) (by decide) f₀ f₁ f₂] at hsp
  exact hsp

private lemma constK4_spin_one_pos {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (betaTilde 1))
    (hq_pos : 0 < fixedPointQ 1 β 0 1) :
    0 < constK4 1 β 0 1 := by
  let p := fixedPointP 1 β 0 1
  let q := fixedPointQ 1 β 0 1
  let u : ℝ → ℝ := ssSqMean1 β p q
  have hu_int : Integrable u (gaussianReal 0 1) := integrable_singleSpinQuenched _ _ _ _ _ _
  have hu_mean : ∫ η, u η ∂(gaussianReal 0 1) = p := fixedPointP_eq 1 0 1 hβ.1.le hβ.2
  have hK4_int : ∀ η, singleSpinQuenched (S := 1) (n := 2) β 0 1 p q η
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - p) * (Spin.toReal (s 1)) ^ 2) =
      (u η) ^ 2 - p * u η := fun η ↦ by
    have heq : (fun s : Fin 2 → Spin 1 ↦ ((Spin.toReal (s 0)) ^ 2 - p) * (Spin.toReal (s 1)) ^ 2) =
        fun s ↦ (Spin.toReal (s 0)) ^ 2 * (Spin.toReal (s 1)) ^ 2 - p * (Spin.toReal (s 1)) ^ 2 :=
      funext fun _ ↦ by ring
    rw [heq, singleSpinQuenched_sub, singleSpinQuenched_const_mul,
      ssSplit2 β p q η 0 1 (by decide) (fun x ↦ x.toReal ^ 2) (fun x ↦ x.toReal ^ 2),
      ssIdx β p q η 1 (fun x ↦ x.toReal ^ 2)]
    dsimp [u, ssSqMean1]; ring
  have hK4_eq : constK4 1 β 0 1 = ∫ η, (u η - p) ^ 2 ∂(gaussianReal 0 1) := by
    have hu2_int : Integrable (fun η ↦ (u η) ^ 2 - p * u η) (gaussianReal 0 1) := by
      rw [show (fun η ↦ (u η) ^ 2 - p * u η) = _ from funext fun η ↦ (hK4_int η).symm]
      exact integrable_singleSpinQuenched _ _ _ _ _ _
    have hpu_int : Integrable (fun η ↦ p * u η - p ^ 2) (gaussianReal 0 1) :=
      (hu_int.const_mul p).sub (integrable_const _)
    have hrew : (fun η ↦ (u η - p) ^ 2) =
        fun η ↦ ((u η) ^ 2 - p * u η) - (p * u η - p ^ 2) := funext fun _ ↦ by ring
    have hs1 : ∫ η, ((u η) ^ 2 - p * u η) - (p * u η - p ^ 2) ∂(gaussianReal 0 1) =
        (∫ η, (u η) ^ 2 - p * u η ∂(gaussianReal 0 1)) -
          ∫ η, p * u η - p ^ 2 ∂(gaussianReal 0 1) := integral_sub hu2_int hpu_int
    have hs2 : ∫ η, p * u η - p ^ 2 ∂(gaussianReal 0 1) =
        (∫ η, p * u η ∂(gaussianReal 0 1)) - ∫ _η, p ^ 2 ∂(gaussianReal 0 1) :=
      integral_sub (hu_int.const_mul p) (integrable_const _)
    rw [integral_const_mul, integral_const, probReal_univ, one_smul, hu_mean] at hs2
    have hc : constK4 1 β 0 1 = ∫ η, ((u η) ^ 2 - p * u η) ∂(gaussianReal 0 1) := by
      rw [constK4_def, nu0Fixed_def, nu0Single_def]
      exact integral_congr_ae (Eventually.of_forall hK4_int)
    rw [hrew]; linarith
  let E := Real.exp (β ^ 2 / 2 * (p - q))
  have hE_pos : 0 < E := Real.exp_pos _
  let η₁ : ℝ := -1 / (β * Real.sqrt q)
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have ha₁ : β * Real.sqrt q * η₁ + 1 = 0 := by
    dsimp [η₁]; field_simp [hβ.1.ne', hsq_pos.ne']; ring
  have hu₁ : u η₁ = E * 2 / (1 + E * 2) := by
    dsimp only [u]; rw [(ssMean1_and_sqMean1_eq β p q η₁).2.1]; simp [ha₁, E]; norm_num
  have hu₀ : u 0 = E * (Real.exp 1 + Real.exp (-1)) / (1 + E * (Real.exp 1 + Real.exp (-1))) := by
    dsimp only [u]; rw [(ssMean1_and_sqMean1_eq β p q 0).2.1]; simp [E]
  have hw₀_gt : 2 < Real.exp 1 + Real.exp (-1) := exp_add_exp_neg_gt_two one_ne_zero
  have hu_lt : u η₁ < u 0 := by
    rw [hu₁, hu₀, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hex : ∃ η₀ : ℝ, u η₀ ≠ p := by
    by_contra! hall
    linarith [hall η₁, hall 0]
  rcases hex with ⟨η₀, hη₀⟩
  rw [hK4_eq]
  have hf_cont : Continuous (fun η ↦ (u η - p) ^ 2) :=
    ((continuous_singleSpinQuenched β 0 1 p q _).sub continuous_const).pow 2
  have hf_int : Integrable (fun η ↦ (u η - p) ^ 2) (gaussianReal 0 1) := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable ((3 + |p|) ^ 2)
      (Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hu_abs : |u η| ≤ 3 :=
      (abs_singleSpinQuenched_le_sum β 0 1 p q η _).trans (by
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Spin 1)).symm, sum_spin_one]
        simp [Spin.toReal_bot, Spin.toReal_zero, Spin.toReal_top]; norm_num)
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  exact integral_gaussianReal_pos_of_nonneg hf_cont hf_int (fun _ ↦ sq_nonneg _)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hη₀))

private lemma constI5_spin_one_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < betaTilde 1) :
    0 ≤ constI5 1 β 0 1 := by
  let p := fixedPointP 1 β 0 1
  let q := fixedPointQ 1 β 0 1
  let E := Real.exp (β ^ 2 / 2 * (p - q))
  let u : ℝ → ℝ := ssSqMean1 β p q
  let v : ℝ → ℝ := fun η ↦ (ssMean1 β p q η) ^ 2
  have hu_nn : ∀ η, 0 ≤ u η := fun η ↦ singleSpinQuenched_nonneg _ _ _ _ _ _ fun _ ↦ sq_nonneg _
  have hu_le : ∀ η, u η ≤ 1 := fun η ↦ (le_abs_self _).trans
    (abs_singleSpinQuenched_le_of_bdd β 0 1 p q η fun s ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; simpa using Spin.toReal_sq_le (s 0))
  have hv_eq : ∀ η, singleSpinQuenched (S := 1) (n := 2) β 0 1 p q η
      (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) = v η := fun η ↦ by
    rw [ssSplit2 β p q η 0 1 (by decide) Spin.toReal Spin.toReal, ← sq]; rfl
  have hu_int : Integrable u (gaussianReal 0 1) := integrable_singleSpinQuenched _ _ _ _ _ _
  have hv_int : Integrable v (gaussianReal 0 1) := by
    rw [show v = _ from funext fun η ↦ (hv_eq η).symm]
    exact integrable_singleSpinQuenched _ _ _ _ _ _
  have hu_mean : ∫ η, u η ∂(gaussianReal 0 1) = p := fixedPointP_eq 1 0 1 hβ0 hβ
  have hv_mean : ∫ η, v η ∂(gaussianReal 0 1) = q := by
    dsimp only [q]; rw [← fixedPointQ_eq 1 0 1 hβ0 hβ, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ (hv_eq η).symm)
  have hI5_int : ∀ η, singleSpinQuenched (S := 1) (n := 3) β 0 1 p q η
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - q) * (Spin.toReal (s 2)) ^ 2) =
      (v η - q) * u η := fun η ↦ by
    have heq : (fun s : Fin 3 → Spin 1 ↦
        (Spin.toReal (s 0) * Spin.toReal (s 1) - q) * (Spin.toReal (s 2)) ^ 2) =
        fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1) * (Spin.toReal (s 2)) ^ 2 -
          q * (Spin.toReal (s 2)) ^ 2 := funext fun _ ↦ by ring
    rw [heq, singleSpinQuenched_sub, singleSpinQuenched_const_mul,
      ssSplit3 β p q η 0 1 2 (by decide) (by decide) (by decide)
        Spin.toReal Spin.toReal (fun x ↦ x.toReal ^ 2),
      ssIdx β p q η 2 (fun x ↦ x.toReal ^ 2)]
    dsimp [u, v, ssMean1, ssSqMean1]; ring
  have hvu_int : Integrable (fun η ↦ (v η - q) * u η) (gaussianReal 0 1) := by
    rw [show (fun η ↦ (v η - q) * u η) = _ from funext fun η ↦ (hI5_int η).symm]
    exact integrable_singleSpinQuenched _ _ _ _ _ _
  have hI5_eq : ∫ η, (v η - q) * u η ∂(gaussianReal 0 1) = constI5 1 β 0 1 := by
    rw [constI5_def, nu0Fixed_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ (hI5_int η).symm)
  have hpt : ∀ η₁ η₂ : ℝ, 0 ≤ (v η₁ - v η₂) * (u η₁ - u η₂) := fun η₁ η₂ ↦ by
    have hv1 : v η₁ = (u η₁) ^ 2 - 4 * E ^ 2 * (1 - u η₁) ^ 2 :=
      (ssMean1_and_sqMean1_eq β p q η₁).2.2
    have hv2 : v η₂ = (u η₂) ^ 2 - 4 * E ^ 2 * (1 - u η₂) ^ 2 :=
      (ssMean1_and_sqMean1_eq β p q η₂).2.2
    have hid : (v η₁ - v η₂) * (u η₁ - u η₂) =
        (u η₁ - u η₂) ^ 2 * (u η₁ + u η₂ + 4 * E ^ 2 * ((1 - u η₁) + (1 - u η₂))) := by
      rw [hv1, hv2]; ring
    rw [hid]
    have h1 : 0 ≤ 1 - u η₁ := sub_nonneg.mpr (hu_le η₁)
    have h2 : 0 ≤ 1 - u η₂ := sub_nonneg.mpr (hu_le η₂)
    have hfac : 0 ≤ u η₁ + u η₂ + 4 * E ^ 2 * ((1 - u η₁) + (1 - u η₂)) :=
      add_nonneg (add_nonneg (hu_nn η₁) (hu_nn η₂)) (mul_nonneg (by positivity) (add_nonneg h1 h2))
    exact mul_nonneg (sq_nonneg _) hfac
  have hstep1 : ∀ η₂ : ℝ,
      0 ≤ constI5 1 β 0 1 + (v η₂ - q) * u η₂ + (q - v η₂) * p := fun η₂ ↦ by
    have hrew : (fun η₁ ↦ (v η₁ - v η₂) * (u η₁ - u η₂)) =
        fun η₁ ↦ ((v η₁ - q) * u η₁ - u η₂ * v η₁) + ((q - v η₂) * u η₁ + v η₂ * u η₂) :=
      funext fun _ ↦ by ring
    have hint0 : 0 ≤ ∫ η₁, (v η₁ - v η₂) * (u η₁ - u η₂) ∂(gaussianReal 0 1) :=
      integral_nonneg fun η₁ ↦ hpt η₁ η₂
    have hi_l : Integrable (fun η₁ ↦ (v η₁ - q) * u η₁ - u η₂ * v η₁) (gaussianReal 0 1) :=
      hvu_int.sub (hv_int.const_mul _)
    have hi_r : Integrable (fun η₁ ↦ (q - v η₂) * u η₁ + v η₂ * u η₂) (gaussianReal 0 1) :=
      (hu_int.const_mul _).add (integrable_const _)
    have ha1 := integral_add hi_l hi_r
    have ha2 : ∫ η₁, (v η₁ - q) * u η₁ - u η₂ * v η₁ ∂(gaussianReal 0 1) =
        constI5 1 β 0 1 - u η₂ * q := by
      rw [integral_sub hvu_int (hv_int.const_mul _), integral_const_mul, hI5_eq, hv_mean]
    have ha3 : ∫ η₁, (q - v η₂) * u η₁ + v η₂ * u η₂ ∂(gaussianReal 0 1) =
        (q - v η₂) * p + v η₂ * u η₂ := by
      rw [integral_add (hu_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul, hu_mean]
    rw [hrew] at hint0
    linarith
  have hint2 : 0 ≤ ∫ η₂, (constI5 1 β 0 1 + (v η₂ - q) * u η₂) +
      (q - v η₂) * p ∂(gaussianReal 0 1) :=
    integral_nonneg fun η₂ ↦ by change 0 ≤ _; linarith [hstep1 η₂]
  have hi_l2 : Integrable (fun η₂ ↦ constI5 1 β 0 1 + (v η₂ - q) * u η₂) (gaussianReal 0 1) :=
    (integrable_const _).add hvu_int
  have hi_r2 : Integrable (fun η₂ ↦ (q - v η₂) * p) (gaussianReal 0 1) :=
    ((integrable_const q).sub hv_int).mul_const p
  have hb1 := integral_add hi_l2 hi_r2
  have hb2 : ∫ η₂, constI5 1 β 0 1 + (v η₂ - q) * u η₂ ∂(gaussianReal 0 1) =
      2 * constI5 1 β 0 1 := by
    rw [integral_add (integrable_const _) hvu_int, integral_const, probReal_univ, one_smul, hI5_eq]
    ring
  have hb3 : ∫ η₂, (q - v η₂) * p ∂(gaussianReal 0 1) = 0 := by
    rw [integral_mul_const, integral_sub (integrable_const _) hv_int, integral_const,
      probReal_univ, one_smul, hv_mean, sub_self, zero_mul]
  linarith

private noncomputable def βSeq (n : ℕ) : ℝ :=
  betaPrime 1 / ((n : ℝ) + 2)

private lemma βSeq_mem (n : ℕ) : βSeq n ∈ Set.Ioo (0 : ℝ) (betaPrime 1) := by
  refine ⟨div_pos (betaPrime_pos 1) (by positivity), ?_⟩
  exact div_lt_self (betaPrime_pos 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma βSeq_lt_tilde (n : ℕ) : βSeq n < betaTilde 1 := by
  rw [← betaPrime_def]; exact (βSeq_mem n).2

private lemma tendsto_βSeq : Tendsto βSeq atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

private lemma tendsto_nu0Fixed_βSeq {m : ℕ} (F : (Fin m → Spin 1) → ℝ) :
    Tendsto (fun n ↦ nu0Fixed (S := 1) (n := m) (βSeq n) 0 1 F) atTop
      (𝓝 (nu0Fixed (S := 1) (n := m) 0 0 1 F)) := by
  have hlim : ∀ η : ℝ,
      Tendsto (fun n ↦ singleSpinQuenched (S := 1) (n := m) (βSeq n) 0 1
          (fixedPointP 1 (βSeq n) 0 1) (fixedPointQ 1 (βSeq n) 0 1) η F)
        atTop (𝓝 (singleSpinQuenched (S := 1) (n := m) 0 0 1
          (fixedPointP 1 0 0 1) (fixedPointQ 1 0 0 1) η F)) := fun η ↦ by
    have ha : Tendsto (fun n ↦ βSeq n * Real.sqrt (fixedPointQ 1 (βSeq n) 0 1) * η)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using tendsto_βSeq.norm.mul_const |η|)
      have hsq_le : Real.sqrt (fixedPointQ 1 (βSeq n) 0 1) ≤ 1 :=
        Real.sqrt_le_one.mpr (by simpa using fixedPointQ_le 1 (βSeq n) 0 1)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        |βSeq n| * Real.sqrt (fixedPointQ 1 (βSeq n) 0 1) * |η|
          ≤ |βSeq n| * 1 * |η| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (abs_nonneg _))
              (abs_nonneg _)
        _ = |βSeq n| * |η| := by ring
    have hb : Tendsto (fun n ↦ (βSeq n) ^ 2 / 2 *
        (fixedPointP 1 (βSeq n) 0 1 - fixedPointQ 1 (βSeq n) 0 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using tendsto_βSeq.pow 2)
      have hp0 := fixedPointP_nonneg 1 (βSeq n) 0 1
      have hp1 : fixedPointP 1 (βSeq n) 0 1 ≤ 1 := by simpa using fixedPointP_le 1 (βSeq n) 0 1
      have hq0 := fixedPointQ_nonneg 1 (βSeq n) 0 1
      have hq1 : fixedPointQ 1 (βSeq n) 0 1 ≤ 1 := by simpa using fixedPointQ_le 1 (βSeq n) 0 1
      have hsub : |fixedPointP 1 (βSeq n) 0 1 - fixedPointQ 1 (βSeq n) 0 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (βSeq n) ^ 2 / 2)]
      calc
        (βSeq n) ^ 2 / 2 * |fixedPointP 1 (βSeq n) 0 1 - fixedPointQ 1 (βSeq n) 0 1|
          ≤ (βSeq n) ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ ≤ (βSeq n) ^ 2 := by nlinarith [sq_nonneg (βSeq n)]
    let Φ : ℝ × ℝ → ℝ := fun x ↦
      (∑ s : Fin m → Spin 1, F s * ∏ r : Fin m,
          Real.exp (Spin.toReal (s r) * (x.1 + 1) + (Spin.toReal (s r)) ^ 2 * x.2)) /
        (∑ t : Spin 1, Real.exp (Spin.toReal t * (x.1 + 1) + (Spin.toReal t) ^ 2 * x.2)) ^ m
    have hΦ : Continuous Φ := by
      refine Continuous.div ?_ ((continuous_finsetSum Finset.univ fun _ _ ↦ by fun_prop).pow m)
        fun _ ↦ pow_ne_zero m (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
      exact continuous_finsetSum Finset.univ fun s _ ↦
        continuous_const.mul (continuous_finsetProd Finset.univ fun r _ ↦ by fun_prop)
    have hΦ0 : Φ (0, 0) = singleSpinQuenched (S := 1) (n := m) 0 0 1
        (fixedPointP 1 0 0 1) (fixedPointQ 1 0 0 1) η F := by
      simp [Φ, singleSpinQuenched_def, singleSpinPart_def, singleSpinWeight_def]
    have hΦn : (fun n ↦ singleSpinQuenched (S := 1) (n := m) (βSeq n) 0 1
        (fixedPointP 1 (βSeq n) 0 1) (fixedPointQ 1 (βSeq n) 0 1) η F) =
        fun n ↦ Φ (βSeq n * Real.sqrt (fixedPointQ 1 (βSeq n) 0 1) * η,
          (βSeq n) ^ 2 / 2 * (fixedPointP 1 (βSeq n) 0 1 - fixedPointQ 1 (βSeq n) 0 1)) := by
      ext n; simp [Φ, singleSpinQuenched_def, singleSpinPart_def, singleSpinWeight_def]
    rw [hΦn, ← hΦ0]
    exact hΦ.continuousAt.tendsto.comp (ha.prodMk_nhds hb)
  simp_rw [nu0Fixed_def, nu0Single_def]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ∑ s : Fin m → Spin 1, |F s|)
    (fun n ↦ (continuous_singleSpinQuenched _ _ _ _ _ F).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs]; exact abs_singleSpinQuenched_le_sum _ _ _ _ _ η F)
    (Eventually.of_forall hlim)

private lemma exists_beta_pos_covC0_lt_one :
    ∃ β ∈ Set.Ioo (0 : ℝ) (betaPrime 1),
      0 < constE 1 β 0 1 ∧ 0 < constK4 1 β 0 1 ∧ 0 < varB1 1 β 0 1 ∧
        0 < covC0 1 β 0 1 ∧ covC0 1 β 0 1 < 1 := by
  have hnu0_eq : ∀ {m : ℕ} (F : (Fin m → Spin 1) → ℝ),
      nu0Fixed (S := 1) (n := m) 0 0 1 F =
        singleSpinQuenched (S := 1) (n := m) 0 0 1 0 0 0 F := fun {m} F ↦ by
    rw [nu0Fixed_def, nu0Single_def]
    have hc : ∀ η : ℝ, singleSpinQuenched (S := 1) (n := m) 0 0 1
        (fixedPointP 1 0 0 1) (fixedPointQ 1 0 0 1) η F =
        singleSpinQuenched (S := 1) (n := m) 0 0 1 0 0 0 F := fun η ↦ by
      have hw : ∀ t : Spin 1, singleSpinWeight 0 0 1
          (fixedPointP 1 0 0 1) (fixedPointQ 1 0 0 1) η t =
          singleSpinWeight 0 0 1 0 0 0 t := fun t ↦ by simp [singleSpinWeight_def]
      simp only [singleSpinQuenched_def, singleSpinPart_def, hw]
    simp_rw [hc, integral_const, probReal_univ, one_smul]
  have hpow3 : ∀ t : Spin 1, (Spin.toReal t) ^ 3 = Spin.toReal t := fun t ↦ by
    have h1 := t.2.1; have h2 := t.2.2; rw [Spin.toReal_mk t.1 t.2]
    rcases (by omega : t.1 = -1 ∨ t.1 = 0 ∨ t.1 = 1) with ht | ht | ht <;> norm_num [ht]
  have hpow4 : ∀ t : Spin 1, (Spin.toReal t) ^ 4 = (Spin.toReal t) ^ 2 := fun t ↦ by
    have h1 := t.2.1; have h2 := t.2.2; rw [Spin.toReal_mk t.1 t.2]
    rcases (by omega : t.1 = -1 ∨ t.1 = 0 ∨ t.1 = 1) with ht | ht | ht <;> norm_num [ht]
  let w₀ := Real.exp 1 + Real.exp (-1)
  have hw₀_gt : 2 < w₀ := exp_add_exp_neg_gt_two one_ne_zero
  let u₀ := ssSqMean1 0 0 0 0
  let v₀ := (ssMean1 0 0 0 0) ^ 2
  have hu₀_val : u₀ = w₀ / (1 + w₀) := by
    have h := (ssMean1_and_sqMean1_eq 0 0 0 0).2.1
    simpa [u₀, w₀] using h
  have hv₀_val : v₀ = u₀ ^ 2 - 4 * (1 - u₀) ^ 2 := by
    have h := (ssMean1_and_sqMean1_eq 0 0 0 0).2.2
    simpa [u₀, v₀] using h
  have hu₀_pos : 0 < u₀ ∧ u₀ < 1 := by
    rw [hu₀_val]
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hv₀_pos : 0 < v₀ := by
    rw [hv₀_val, hu₀_val]
    have hden : 1 + w₀ ≠ 0 := by linarith
    have heq : (w₀ / (1 + w₀)) ^ 2 - 4 * (1 - w₀ / (1 + w₀)) ^ 2 =
        (w₀ ^ 2 - 4) / (1 + w₀) ^ 2 := by field_simp [hden]; ring
    rw [heq]
    exact div_pos (by nlinarith) (by positivity)
  have huv_gt : 0 < u₀ - v₀ := by
    rw [hv₀_val, hu₀_val]
    have hden : 1 + w₀ ≠ 0 := by linarith
    have heq : w₀ / (1 + w₀) - ((w₀ / (1 + w₀)) ^ 2 - 4 * (1 - w₀ / (1 + w₀)) ^ 2) =
        (w₀ + 4) / (1 + w₀) ^ 2 := by field_simp [hden]; ring
    rw [heq]; positivity
  have hp0_eq : fixedPointP 1 0 0 1 = u₀ :=
    (fixedPointP_eq 1 0 1 le_rfl (betaTilde_pos 1)).symm.trans (hnu0_eq _)
  have hq0_eq : fixedPointQ 1 0 0 1 = v₀ := by
    rw [← fixedPointQ_eq 1 0 1 le_rfl (betaTilde_pos 1), ← nu0Fixed_def, hnu0_eq,
      ssSplit2 0 0 0 0 0 1 (by decide) Spin.toReal Spin.toReal, ← sq]
    rfl
  have hD0_pos : 0 < constD 1 0 0 1 := by
    rw [constD_def, hnu0_eq]
    have heq : (fun s : Fin 2 → Spin 1 ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
        (Spin.toReal (s 0)) ^ 2) =
        fun s ↦ (Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 0)) ^ 2 * (Spin.toReal (s 1)) ^ 2 :=
      funext fun s ↦ by linear_combination hpow4 (s 0)
    rw [heq, singleSpinQuenched_sub, ssIdx 0 0 0 0 0 (fun x ↦ x.toReal ^ 2),
      ssSplit2 0 0 0 0 0 1 (by decide) (fun x ↦ x.toReal ^ 2) (fun x ↦ x.toReal ^ 2)]
    change 0 < u₀ - u₀ * u₀
    nlinarith [hu₀_pos.1, hu₀_pos.2]
  have hE0_pos : 0 < constE 1 0 0 1 := by
    rw [constE_def, hnu0_eq]
    have heq : (fun s : Fin 3 → Spin 1 ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
        (Spin.toReal (s 0) * Spin.toReal (s 2))) =
        fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 2) -
          Spin.toReal (s 0) * (Spin.toReal (s 1)) ^ 2 * Spin.toReal (s 2) :=
      funext fun s ↦ by linear_combination (Spin.toReal (s 2)) * hpow3 (s 0)
    rw [heq, singleSpinQuenched_sub,
      ssSplit2 0 0 0 0 0 2 (by decide) Spin.toReal Spin.toReal,
      ssSplit3 0 0 0 0 0 1 2 (by decide) (by decide) (by decide)
        Spin.toReal (fun x ↦ x.toReal ^ 2) Spin.toReal]
    have hval : ssMean1 0 0 0 0 * ssMean1 0 0 0 0 -
        ssMean1 0 0 0 0 * u₀ * ssMean1 0 0 0 0 = v₀ * (1 - u₀) := by dsimp [v₀]; ring
    change 0 < ssMean1 0 0 0 0 * ssMean1 0 0 0 0 - ssMean1 0 0 0 0 * u₀ * ssMean1 0 0 0 0
    rw [hval]
    nlinarith [hv₀_pos, hu₀_pos.2]
  have hG0_pos : 0 < constG 1 0 0 1 := by
    rw [constG_def, hnu0_eq]
    have heq : (fun s : Fin 4 → Spin 1 ↦
        (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
          (Spin.toReal (s 0) * Spin.toReal (s 3))) =
        fun s ↦ (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 2) * Spin.toReal (s 3) -
          Spin.toReal (s 0) * Spin.toReal (s 1) * Spin.toReal (s 2) * Spin.toReal (s 3) :=
      funext fun _ ↦ by ring
    rw [heq, singleSpinQuenched_sub,
      ssSplit3 0 0 0 0 0 2 3 (by decide) (by decide) (by decide)
        (fun x ↦ x.toReal ^ 2) Spin.toReal Spin.toReal,
      ssSplit4 0 0 0 0 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) Spin.toReal Spin.toReal Spin.toReal Spin.toReal]
    have hval : u₀ * ssMean1 0 0 0 0 * ssMean1 0 0 0 0 -
        ssMean1 0 0 0 0 * ssMean1 0 0 0 0 * ssMean1 0 0 0 0 * ssMean1 0 0 0 0 =
        (u₀ - v₀) * v₀ := by dsimp [v₀]; ring
    change 0 < u₀ * ssMean1 0 0 0 0 * ssMean1 0 0 0 0 -
      ssMean1 0 0 0 0 * ssMean1 0 0 0 0 * ssMean1 0 0 0 0 * ssMean1 0 0 0 0
    rw [hval]
    exact mul_pos huv_gt hv₀_pos
  have hI3_zero : constI3 1 0 0 1 = 0 := by
    rw [constI3_def, hnu0_eq, hq0_eq]
    have heq : (fun s : Fin 4 → Spin 1 ↦
        (Spin.toReal (s 0) * Spin.toReal (s 1) - v₀) * (Spin.toReal (s 2) * Spin.toReal (s 3))) =
        fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1) * Spin.toReal (s 2) * Spin.toReal (s 3) -
          v₀ * (Spin.toReal (s 2) * Spin.toReal (s 3)) := funext fun _ ↦ by ring
    rw [heq, singleSpinQuenched_sub, singleSpinQuenched_const_mul,
      ssSplit4 0 0 0 0 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) Spin.toReal Spin.toReal Spin.toReal Spin.toReal,
      ssSplit2 0 0 0 0 2 3 (by decide) Spin.toReal Spin.toReal]
    change ssMean1 0 0 0 0 * ssMean1 0 0 0 0 * ssMean1 0 0 0 0 * ssMean1 0 0 0 0 -
      v₀ * (ssMean1 0 0 0 0 * ssMean1 0 0 0 0) = 0
    dsimp [v₀]; ring
  have hI5_zero : constI5 1 0 0 1 = 0 := by
    rw [constI5_def, hnu0_eq, hq0_eq]
    have heq : (fun s : Fin 3 → Spin 1 ↦
        (Spin.toReal (s 0) * Spin.toReal (s 1) - v₀) * (Spin.toReal (s 2)) ^ 2) =
        fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1) * (Spin.toReal (s 2)) ^ 2 -
          v₀ * (Spin.toReal (s 2)) ^ 2 := funext fun _ ↦ by ring
    rw [heq, singleSpinQuenched_sub, singleSpinQuenched_const_mul,
      ssSplit3 0 0 0 0 0 1 2 (by decide) (by decide) (by decide)
        Spin.toReal Spin.toReal (fun x ↦ x.toReal ^ 2),
      ssIdx 0 0 0 0 2 (fun x ↦ x.toReal ^ 2)]
    change ssMean1 0 0 0 0 * ssMean1 0 0 0 0 * u₀ - v₀ * u₀ = 0
    dsimp [v₀]; ring
  have ht_p : Tendsto (fun n ↦ fixedPointP 1 (βSeq n) 0 1) atTop (𝓝 (fixedPointP 1 0 0 1)) := by
    have h1 : (fun n ↦ fixedPointP 1 (βSeq n) 0 1) =
        fun n ↦ nu0Fixed (S := 1) (n := 1) (βSeq n) 0 1 (fun s ↦ (Spin.toReal (s 0)) ^ 2) :=
      funext fun n ↦ (fixedPointP_eq 1 0 1 (βSeq_mem n).1.le (βSeq_lt_tilde n)).symm
    rw [h1, ← fixedPointP_eq 1 0 1 le_rfl (betaTilde_pos 1), ← nu0Fixed_def]
    exact tendsto_nu0Fixed_βSeq _
  have ht_q : Tendsto (fun n ↦ fixedPointQ 1 (βSeq n) 0 1) atTop (𝓝 (fixedPointQ 1 0 0 1)) := by
    have h1 : (fun n ↦ fixedPointQ 1 (βSeq n) 0 1) =
        fun n ↦ nu0Fixed (S := 1) (n := 2) (βSeq n) 0 1
          (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1)) :=
      funext fun n ↦ (fixedPointQ_eq 1 0 1 (βSeq_mem n).1.le (βSeq_lt_tilde n)).symm
    rw [h1, ← fixedPointQ_eq 1 0 1 le_rfl (betaTilde_pos 1), ← nu0Fixed_def]
    exact tendsto_nu0Fixed_βSeq _
  have ht_D : Tendsto (fun n ↦ constD 1 (βSeq n) 0 1) atTop (𝓝 (constD 1 0 0 1)) :=
    tendsto_nu0Fixed_βSeq _
  have ht_E : Tendsto (fun n ↦ constE 1 (βSeq n) 0 1) atTop (𝓝 (constE 1 0 0 1)) :=
    tendsto_nu0Fixed_βSeq _
  have ht_F : Tendsto (fun n ↦ constF 1 (βSeq n) 0 1) atTop (𝓝 (constF 1 0 0 1)) :=
    tendsto_nu0Fixed_βSeq _
  have ht_G : Tendsto (fun n ↦ constG 1 (βSeq n) 0 1) atTop (𝓝 (constG 1 0 0 1)) :=
    tendsto_nu0Fixed_βSeq _
  have ht_subQ : ∀ {m : ℕ} (G : (Fin m → Spin 1) → ℝ) (h0 : 0 < m) (h1 : 1 < m),
      Tendsto (fun n ↦ nu0Fixed (S := 1) (n := m) (βSeq n) 0 1
        (fun s ↦ (Spin.toReal (s ⟨0, h0⟩) * Spin.toReal (s ⟨1, h1⟩) -
          fixedPointQ 1 (βSeq n) 0 1) * G s)) atTop
        (𝓝 (nu0Fixed (S := 1) (n := m) 0 0 1
          (fun s ↦ (Spin.toReal (s ⟨0, h0⟩) * Spin.toReal (s ⟨1, h1⟩) -
            fixedPointQ 1 0 0 1) * G s))) := fun {m} G h0 h1 ↦ by
    have hrew : ∀ β : ℝ, nu0Fixed (S := 1) (n := m) β 0 1
        (fun s ↦ (Spin.toReal (s ⟨0, h0⟩) * Spin.toReal (s ⟨1, h1⟩) - fixedPointQ 1 β 0 1) * G s) =
        nu0Fixed (S := 1) (n := m) β 0 1
          (fun s ↦ Spin.toReal (s ⟨0, h0⟩) * Spin.toReal (s ⟨1, h1⟩) * G s) -
          fixedPointQ 1 β 0 1 * nu0Fixed (S := 1) (n := m) β 0 1 G := fun β ↦ by
      rw [nu0Fixed_def, show (fun s : Fin m → Spin 1 ↦
          (Spin.toReal (s ⟨0, h0⟩) * Spin.toReal (s ⟨1, h1⟩) - fixedPointQ 1 β 0 1) * G s) =
          fun s ↦ Spin.toReal (s ⟨0, h0⟩) * Spin.toReal (s ⟨1, h1⟩) * G s -
            fixedPointQ 1 β 0 1 * G s from funext fun _ ↦ by ring,
        nu0Single_sub, nu0Single_const_mul]; rfl
    simp_rw [hrew]
    exact (tendsto_nu0Fixed_βSeq _).sub (ht_q.mul (tendsto_nu0Fixed_βSeq _))
  have ht_subP : ∀ {m : ℕ} (G : (Fin m → Spin 1) → ℝ) (h0 : 0 < m),
      Tendsto (fun n ↦ nu0Fixed (S := 1) (n := m) (βSeq n) 0 1
        (fun s ↦ ((Spin.toReal (s ⟨0, h0⟩)) ^ 2 - fixedPointP 1 (βSeq n) 0 1) * G s)) atTop
        (𝓝 (nu0Fixed (S := 1) (n := m) 0 0 1
          (fun s ↦ ((Spin.toReal (s ⟨0, h0⟩)) ^ 2 - fixedPointP 1 0 0 1) * G s))) :=
    fun {m} G h0 ↦ by
    have hrew : ∀ β : ℝ, nu0Fixed (S := 1) (n := m) β 0 1
        (fun s ↦ ((Spin.toReal (s ⟨0, h0⟩)) ^ 2 - fixedPointP 1 β 0 1) * G s) =
        nu0Fixed (S := 1) (n := m) β 0 1 (fun s ↦ (Spin.toReal (s ⟨0, h0⟩)) ^ 2 * G s) -
          fixedPointP 1 β 0 1 * nu0Fixed (S := 1) (n := m) β 0 1 G := fun β ↦ by
      rw [nu0Fixed_def, show (fun s : Fin m → Spin 1 ↦
          ((Spin.toReal (s ⟨0, h0⟩)) ^ 2 - fixedPointP 1 β 0 1) * G s) =
          fun s ↦ (Spin.toReal (s ⟨0, h0⟩)) ^ 2 * G s -
            fixedPointP 1 β 0 1 * G s from funext fun _ ↦ by ring,
        nu0Single_sub, nu0Single_const_mul]; rfl
    simp_rw [hrew]
    exact (tendsto_nu0Fixed_βSeq _).sub (ht_p.mul (tendsto_nu0Fixed_βSeq _))
  have ht_I3 : Tendsto (fun n ↦ constI3 1 (βSeq n) 0 1) atTop (𝓝 (constI3 1 0 0 1)) :=
    ht_subQ (fun s : Fin 4 → Spin 1 ↦ Spin.toReal (s 2) * Spin.toReal (s 3)) (by decide) (by decide)
  have ht_I5 : Tendsto (fun n ↦ constI5 1 (βSeq n) 0 1) atTop (𝓝 (constI5 1 0 0 1)) :=
    ht_subQ (fun s : Fin 3 → Spin 1 ↦ (Spin.toReal (s 2)) ^ 2) (by decide) (by decide)
  have ht_K3 : Tendsto (fun n ↦ constK3 1 (βSeq n) 0 1) atTop (𝓝 (constK3 1 0 0 1)) :=
    ht_subP (fun s : Fin 3 → Spin 1 ↦ Spin.toReal (s 1) * Spin.toReal (s 2)) (by decide)
  have ht_K4 : Tendsto (fun n ↦ constK4 1 (βSeq n) 0 1) atTop (𝓝 (constK4 1 0 0 1)) :=
    ht_subP (fun s : Fin 2 → Spin 1 ↦ (Spin.toReal (s 1)) ^ 2) (by decide)
  have ht_M1 : Tendsto (fun n ↦ constM1 1 (βSeq n) 0 1) atTop (𝓝 (constM1 1 0 0 1)) := by
    simp_rw [constM1_def]
    exact tendsto_const_nhds.sub ((tendsto_βSeq.pow 2).mul (ht_F.sub (ht_G.const_mul 3)))
  have ht_M2 : Tendsto (fun n ↦ constM2 1 (βSeq n) 0 1) atTop (𝓝 (constM2 1 0 0 1)) := by
    simp_rw [constM2_def]
    exact tendsto_const_nhds.sub (((tendsto_βSeq.pow 2).div_const 2).mul ht_D)
  have ht_M : Tendsto (fun n ↦ constM 1 (βSeq n) 0 1) atTop (𝓝 (constM 1 0 0 1)) := by
    simp_rw [constM_def]
    exact (ht_M1.mul ht_M2).add ((tendsto_βSeq.pow 4).mul (ht_E.pow 2))
  have hM0_ne : constM 1 0 0 1 ≠ 0 := (constM_pos 1 0 1 le_rfl (betaTilde_pos 1)).ne'
  have ht_B1 : Tendsto (fun n ↦ varB1 1 (βSeq n) 0 1) atTop (𝓝 (varB1 1 0 0 1)) := by
    simp_rw [varB1_def]
    exact ((ht_D.mul ht_M1).sub (((tendsto_βSeq.pow 2).const_mul 2).mul (ht_E.pow 2))).div
      ht_M hM0_ne
  have ht_C1 : Tendsto (fun n ↦ covC1 1 (βSeq n) 0 1) atTop (𝓝 (covC1 1 0 0 1)) := by
    simp_rw [covC1_def]; exact ht_E.div ht_M hM0_ne
  have ht_mid : Tendsto (fun n ↦ constM2 1 (βSeq n) 0 1 *
        (2 * constG 1 (βSeq n) 0 1 - constI3 1 (βSeq n) 0 1) +
      (βSeq n) ^ 2 * constE 1 (βSeq n) 0 1 *
        (constE 1 (βSeq n) 0 1 - constK3 1 (βSeq n) 0 1)) atTop
      (𝓝 (constM2 1 0 0 1 * (2 * constG 1 0 0 1 - constI3 1 0 0 1) +
        0 ^ 2 * constE 1 0 0 1 * (constE 1 0 0 1 - constK3 1 0 0 1))) :=
    (ht_M2.mul ((ht_G.const_mul 2).sub ht_I3)).add
      (((tendsto_βSeq.pow 2).mul ht_E).mul (ht_E.sub ht_K3))
  have ht_C0 : Tendsto (fun n ↦ covC0 1 (βSeq n) 0 1) atTop (𝓝 (covC0 1 0 0 1)) := by
    simp_rw [covC0_def]
    have ht1 := (((tendsto_βSeq.pow 2).div ht_M hM0_ne).mul
      (((ht_M2.const_mul (1 / 2)).mul ht_I5).add
        ((((tendsto_βSeq.pow 2).const_mul (1 / 2)).mul ht_E).mul ht_K4))).mul ht_B1
    have ht2 := (((tendsto_βSeq.pow 2).div ht_M hM0_ne).mul ht_mid).mul ht_C1
    have ht3 := ((tendsto_const_nhds (x := (1 : ℝ))).div ht_M hM0_ne).mul
      ((ht_M2.mul ht_I5).add (((tendsto_βSeq.pow 2).mul ht_E).mul ht_K4))
    exact (ht1.add ht2).add ht3
  have hB1_0 : 0 < varB1 1 0 0 1 := by
    simp only [varB1_def, constM_def, constM1_def, constM2_def]
    norm_num; exact hD0_pos
  have hmid_0 : 0 < constM2 1 0 0 1 * (2 * constG 1 0 0 1 - constI3 1 0 0 1) +
      0 ^ 2 * constE 1 0 0 1 * (constE 1 0 0 1 - constK3 1 0 0 1) := by
    rw [constM2_def, hI3_zero]; norm_num; linarith
  have hC0_0 : covC0 1 0 0 1 < 1 := by
    simp only [covC0_def, constM_def, constM1_def, constM2_def, hI5_zero]
    norm_num
  have hev := (ht_q.eventually (lt_mem_nhds (hq0_eq ▸ hv₀_pos))).and
    ((ht_E.eventually (lt_mem_nhds hE0_pos)).and
      ((ht_B1.eventually (lt_mem_nhds hB1_0)).and
        ((ht_mid.eventually (lt_mem_nhds hmid_0)).and
          (ht_C0.eventually (gt_mem_nhds hC0_0)))))
  obtain ⟨n, hq_n, hE_n, hB1_n, hmid_n, hC0_n⟩ := hev.exists
  let β := βSeq n
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) (betaPrime 1) := βSeq_mem n
  have hβ_lt : β < betaTilde 1 := βSeq_lt_tilde n
  have hK4_n : 0 < constK4 1 β 0 1 := constK4_spin_one_pos ⟨hβ_mem.1, hβ_lt⟩ hq_n
  have hI5_n : 0 ≤ constI5 1 β 0 1 := constI5_spin_one_nonneg hβ_mem.1.le hβ_lt
  have hM_n : 0 < constM 1 β 0 1 := constM_pos 1 0 1 hβ_mem.1.le hβ_lt
  have hM2_n : 0 < constM2 1 β 0 1 := constM2_pos 1 0 1 hβ_mem.1.le hβ_lt
  have hC1_n : 0 < covC1 1 β 0 1 := by rw [covC1_def]; exact div_pos hE_n hM_n
  have hC0_pos : 0 < covC0 1 β 0 1 := by
    rw [covC0_def]
    have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ_mem.1
    have hs1 : 0 < (β ^ 2 / constM 1 β 0 1) * (1 / 2 * constM2 1 β 0 1 * constI5 1 β 0 1 +
        1 / 2 * β ^ 2 * constE 1 β 0 1 * constK4 1 β 0 1) * varB1 1 β 0 1 :=
      mul_pos (mul_pos (div_pos hβ2 hM_n)
        (add_pos_of_nonneg_of_pos (by positivity) (by positivity))) hB1_n
    have hs2 : 0 < (β ^ 2 / constM 1 β 0 1) *
        (constM2 1 β 0 1 * (2 * constG 1 β 0 1 - constI3 1 β 0 1) +
          β ^ 2 * constE 1 β 0 1 * (constE 1 β 0 1 - constK3 1 β 0 1)) * covC1 1 β 0 1 :=
      mul_pos (mul_pos (div_pos hβ2 hM_n) hmid_n) hC1_n
    have hs3 : 0 < (1 / constM 1 β 0 1) *
        (constM2 1 β 0 1 * constI5 1 β 0 1 + β ^ 2 * constE 1 β 0 1 * constK4 1 β 0 1) :=
      mul_pos (div_pos one_pos hM_n) (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
    linarith
  exact ⟨β, hβ_mem, hE_n, hK4_n, hB1_n, hC0_pos, hC0_n⟩

/-- Counterexample for the omitted `1 / 2` prefactor on `β^2 E K_4 B_1^2` in Theorem 4.17
(`\label{thm: var ST}`, `main.tex:1959`): at `S = 1`, `N = 1`, `D = 0`, `h = 1`, there exists
`β ∈ (0, betaPrime 1)` such that `literalScaledCovC0 1 1 β 0 1 ≠ scaledCovC0 1 1 β 0 1`,
deviating from the coupled-recursion consistency value `(α_1 + α_0 β_2) / (1 - α_0 β_0)`. -/
theorem counterexample_covC0_missing_half :
    ∃ β ∈ Set.Ioo (0 : ℝ) (betaPrime 1),
      literalScaledCovC0 1 1 β 0 1 ≠ scaledCovC0 1 1 β 0 1 ∧
        (let M1 := constM1 1 β 0 1
         let M2 := constM2 1 β 0 1
         let B1sq := scaledVarB1 1 1 β 0 1
         let C1sq := scaledCovC1 1 1 β 0 1
         let α1 := (β ^ 2 / M1) * (1 / 2 * constI5 1 β 0 1 * B1sq +
           (2 * constG 1 β 0 1 - constI3 1 β 0 1) * C1sq +
           1 / (β ^ 2 * (1 : ℕ)) * constI5 1 β 0 1)
         let α0 := β ^ 2 * constE 1 β 0 1 / M1
         let β2 := (β ^ 2 / M2) * (1 / 2 * constK4 1 β 0 1 * B1sq +
           (constE 1 β 0 1 - constK3 1 β 0 1) * C1sq +
           1 / (β ^ 2 * (1 : ℕ)) * constK4 1 β 0 1)
         let β0 := -(β ^ 2 * constE 1 β 0 1 / M2)
         (α1 + α0 * β2) / (1 - α0 * β0) ≠ literalScaledCovC0 1 1 β 0 1) := by
  obtain ⟨β, hβ, hE, hK4, hB1, _, _⟩ := exists_beta_pos_covC0_lt_one
  have hβ_lt : β < betaTilde 1 := by rw [← betaPrime_def]; exact hβ.2
  have hM : 0 < constM 1 β 0 1 := constM_pos 1 0 1 hβ.1.le hβ_lt
  have hsB1 : 0 < scaledVarB1 1 1 β 0 1 := by rw [scaledVarB1_def]; positivity
  have hdiff : 0 < literalScaledCovC0 1 1 β 0 1 - scaledCovC0 1 1 β 0 1 := by
    rw [literalScaledCovC0_sub_scaledCovC0]
    have hβ4 : 0 < β ^ 4 := pow_pos hβ.1 4
    positivity
  have hne : literalScaledCovC0 1 1 β 0 1 ≠ scaledCovC0 1 1 β 0 1 := by linarith
  have hcons := (st_consistency 1 1 0 1 le_rfl hβ.1 hβ_lt).2.2.2
  refine ⟨β, hβ, hne, ?_⟩
  dsimp only at hcons ⊢
  rw [hcons]
  exact hne.symm

/-- Counterexample for writing `C_0^2` in Theorem 1.3 (`\label{thm:main}`), Lemma 4.1, and
Theorem 4.11 while defining `C_0` unsquared in Theorem 4.17 (`\label{thm: var ST}`,
`main.tex:1959`): at `S = 1`, `D = 0`, `h = 1`, there exists `β ∈ (0, betaPrime 1)` with
`0 < covC0 1 β 0 1 < 1`, so `(covC0 1 β 0 1)^2 ≠ covC0 1 β 0 1` and
`(scaledCovC0 N 1 β 0 1)^2 ≠ scaledCovC0 N 1 β 0 1` for every `N ≥ 1`. -/
theorem counterexample_covC0_sq_mismatch :
    ∃ β ∈ Set.Ioo (0 : ℝ) (betaPrime 1),
      (covC0 1 β 0 1) ^ 2 ≠ covC0 1 β 0 1 ∧
        ∀ N : ℕ, 1 ≤ N → (scaledCovC0 N 1 β 0 1) ^ 2 ≠ scaledCovC0 N 1 β 0 1 := by
  obtain ⟨β, hβ, _, _, _, hC0_pos, hC0_lt⟩ := exists_beta_pos_covC0_lt_one
  refine ⟨β, hβ, ?_, fun N hN ↦ ?_⟩
  · have hlt : (covC0 1 β 0 1) ^ 2 < covC0 1 β 0 1 := by nlinarith
    exact hlt.ne
  · rw [scaledCovC0_def]
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hN_pos : (0 : ℝ) < N := by positivity
    have hs_pos : 0 < covC0 1 β 0 1 / (N : ℝ) := div_pos hC0_pos hN_pos
    have hs_lt : covC0 1 β 0 1 / (N : ℝ) < 1 :=
      (div_le_self hC0_pos.le hN1).trans_lt hC0_lt
    have hlt : (covC0 1 β 0 1 / (N : ℝ)) ^ 2 < covC0 1 β 0 1 / (N : ℝ) := by nlinarith
    exact hlt.ne

end Papers.arxiv_2312_15774
