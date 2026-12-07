module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v3), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07466.ExplicitPosterior

/-!
# Leave-$p$-Out Cross-Validation Equivalence with Maximum Likelihood and Explicit Brownian Form

This module formalizes Remark 1, Remark 17 (`main.tex:1153-1155`),
Appendix A (`\label{sec:proofs-ml-cv-relation}`, `main.tex:1534-1613`), and Appendix C
(`\label{sec:explicit_expression_for_leave_p_out}`, `main.tex:1632-1666`) of `arXiv:2307.07466v3`:
the general leave-$p$-out cross-validation (LPO-CV) scale parameter estimator
$\hat{\sigma}_{\mathrm{CV}(p)}^2$, its exact identity with $\hat{\sigma}_{\mathrm{CV}}^2$ at
$p = 1$, the general kernel identity
$\hat{\sigma}_{\mathrm{ML}}^2 = \frac{1}{N} \sum_{p=1}^N \hat{\sigma}_{\mathrm{CV}(p)}^2$,
and the explicit neighbor-difference formula for $\hat{\sigma}_{\mathrm{CV}(p)}^2$ under the
Brownian motion kernel.

## Main declarations

* `Papers.arxiv_2307_07466.sigmaSqLPO`: leave-$p$-out cross-validation scale parameter estimator
  for an arbitrary covariance kernel.
* `Papers.arxiv_2307_07466.sigmaSqLPO_one_eq_sigmaSqCVGeneral`: specialization of LPO-CV at
  $p = 1$ to LOO-CV.
* `Papers.arxiv_2307_07466.sigmaSqMLGeneral_eq_avg_sigmaSqLPO`: exact identity
  $\hat{\sigma}_{\mathrm{ML}}^2 = \frac{1}{N} \sum_{p=1}^N \hat{\sigma}_{\mathrm{CV}(p)}^2$
  (`\label{eq:ml-lpo-cv-connection}`, Remark 1).
* `Papers.arxiv_2307_07466.bmLPOResidualTerm`,
  `Papers.arxiv_2307_07466.lpoResidual_bmKernel_eq_bmLPOResidualTerm`,
  `Papers.arxiv_2307_07466.sigmaSqLPO_bmKernel_eq_explicit`: explicit closed-form Brownian
  leave-$p$-out residual and estimator formulas (Appendix C, Remark 17).

## Source correspondence

* `main.tex` (`arXiv:2307.07466v3`):
  * Remark `\label{remark:ml-cv}` (`main.tex:358-361`) and Appendix A
    `\label{eq:leave-p-out-general}` (`main.tex:1546`), `\label{eq:ml-lpo-cv-connection}`
    (`main.tex:1556`).
  * Remark (`main.tex:1153-1155`) and Appendix C
    `\label{sec:explicit_expression_for_leave_p_out}` (`main.tex:1632-1666`).

## Formalization Notes

See `README.md#formalization-notes` for minor display-formula notes on the unnumbered prose
derivation in Appendix C
(`main.tex:1643-1662`).
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2307_07466

/-! ### 1. General leave-$p$-out cross-validation estimator and ML averaging theorem (Appendix A) -/

section GeneralLPO

variable {Ω : Type*}

/-- Leave-$p$-out cross-validation (LPO-CV) scale parameter estimator
$\hat{\sigma}_{\mathrm{CV}(p)}^2 = \frac{1}{\binom{N}{p}} \sum_{|S| = N - p} \frac{1}{p}
\sum_{a \notin S} \frac{[f(x_a) - m_S(x_a)]^2}{k_S(x_a)}$. -/
noncomputable def sigmaSqLPO {N : ℕ} (k : Ω → Ω → ℝ) (xs : Fin N → Ω) (f : Ω → ℝ) (p : ℕ) : ℝ :=
  (∑ S ∈ Finset.powersetCard (N - p) (Finset.univ : Finset (Fin N)),
    (∑ a ∈ Sᶜ,
      (f (xs a) - gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a)) ^ 2 /
        gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a)) / (p : ℝ)) /
    (Nat.choose N p : ℝ)

/-- At $p = 1$ (`N ≥ 1`), `sigmaSqLPO k xs f 1` coincides with the leave-one-out estimator
`sigmaSqCVGeneral k xs f`. -/
theorem sigmaSqLPO_one_eq_sigmaSqCVGeneral {N : ℕ} (hN : 1 ≤ N)
    (k : Ω → Ω → ℝ) (xs : Fin N → Ω) (f : Ω → ℝ) :
    sigmaSqLPO k xs f 1 = sigmaSqCVGeneral k xs f := by
  rw [sigmaSqLPO, sigmaSqCVGeneral_def, Fintype.card_fin, Nat.choose_one_right, Nat.cast_one]
  congr 1
  simp_rw [div_one]
  -- Bijection `n : Fin N ↦ Finset.univ.erase n ∈ powersetCard (N - 1) univ`
  refine (Finset.sum_bij (fun (n : Fin N) _ ↦ Finset.univ.erase n) ?_ ?_ ?_ ?_).symm
  · intro n _
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simp [Finset.card_erase_of_mem (Finset.mem_univ n)]⟩
  · intro a _ b _ hab
    by_contra hne
    have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
    rw [← hab] at ha_mem
    exact (Finset.mem_erase.mp ha_mem).1 rfl
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hcard_compl : Sᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hS.2]
      omega
    obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard_compl
    refine ⟨n, Finset.mem_univ n, ?_⟩
    ext j
    have hj_compl : j ∈ Sᶜ ↔ j = n := by rw [hn, Finset.mem_singleton]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hjn ↦ by
        by_contra hjS
        exact hjn (hj_compl.mp (Finset.mem_compl.mpr hjS)),
      fun hjS hjn ↦ (Finset.mem_compl.mp (hj_compl.mpr hjn)) hjS⟩
  · intro n _
    have hcompl : (Finset.univ.erase n)ᶜ = {n} := by
      ext j; simp
    rw [hcompl, Finset.sum_singleton]
    let e : (Finset.univ.erase n : Finset (Fin N)) ≃ {i : Fin N // i ≠ n} :=
      { toFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [looPostMean_def, looPostVar_def,
      ← gpZeroPostMean_comp_equiv e k (fun i : {i : Fin N // i ≠ n} ↦ xs i.1) f (xs n),
      ← gpZeroPostVar_comp_equiv e k (fun i : {i : Fin N // i ≠ n} ↦ xs i.1) (xs n)]
    rfl

/-- For any $N \ge 1$, any function $f : \Omega \to \mathbb{R}$, and any kernel $k$ whose Gram
matrix on `xs : Fin N → Ω` is positive definite,
$\hat{\sigma}_{\mathrm{ML}}^2 = \frac{1}{N} \sum_{p=1}^N \hat{\sigma}_{\mathrm{CV}(p)}^2$. -/
theorem sigmaSqMLGeneral_eq_avg_sigmaSqLPO {N : ℕ} (hN : 1 ≤ N)
    {k : Ω → Ω → ℝ} {xs : Fin N → Ω} (hPD : (gramMatrix k xs).PosDef) (f : Ω → ℝ) :
    sigmaSqMLGeneral k xs f =
      (∑ p ∈ Finset.Icc 1 N, sigmaSqLPO k xs f p) / (N : ℝ) := by
  classical
  let avgNu (m : ℕ) : ℝ :=
    (∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), rkhsNormSqOn k xs f S) /
      (Nat.choose N m : ℝ)
  have hstep (p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N) :
      sigmaSqLPO k xs f p = avgNu (N - p + 1) - avgNu (N - p) := by
    let m : ℕ := N - p
    have hm_lt : m < N := by omega
    have hmp : N - m = p := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    have hchoose_symm : Nat.choose N p = Nat.choose N m := by
      rw [← hmp, Nat.choose_symm hm_lt.le]
    have hchoose_pos : (0 : ℝ) < (Nat.choose N m : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hm_lt.le)
    have hchoose_m1_pos : (0 : ℝ) < (Nat.choose N (m + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.succ_le_of_lt hm_lt))
    -- Rewrite each inner residual via `rkhsNormSqOn_insert_sub`:
    have hres_eq (S : Finset (Fin N)) (a : Fin N) (ha : a ∈ Sᶜ) :
        (f (xs a) - gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a)) ^ 2 /
            gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a) =
          rkhsNormSqOn k xs f (insert a S) - rkhsNormSqOn k xs f S := by
      have ha_not : a ∉ S := Finset.mem_compl.mp ha
      have hG_sub : gramMatrix k (fun i : (insert a S : Finset (Fin N)) ↦ xs i.1) =
          (gramMatrix k xs).submatrix Subtype.val Subtype.val := by
        ext i j; simp
      have hPD_sub : (gramMatrix k (fun i : (insert a S : Finset (Fin N)) ↦ xs i.1)).PosDef := by
        rw [hG_sub]; exact hPD.submatrix Subtype.val_injective
      exact (rkhsNormSqOn_insert_sub ha_not hPD_sub f).2.symm
    -- Double-counting identity on pairs `(S, a)` with `|S| = m` and `a ∈ Sᶜ`:
    -- each `T` of size `m + 1` arises for the `m + 1` choices `a ∈ T` with `S = T.erase a`.
    have hdouble :
        ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
          ∑ a ∈ Sᶜ, rkhsNormSqOn k xs f (insert a S) =
        ((m + 1 : ℕ) : ℝ) *
          ∑ T ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N)),
            rkhsNormSqOn k xs f T := by
      rw [Finset.mul_sum]
      simp_rw [← nsmul_eq_mul]
      have hT_expand (T : Finset (Fin N))
          (hT : T ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N))) :
          (m + 1) • rkhsNormSqOn k xs f T = ∑ _a ∈ T, rkhsNormSqOn k xs f T := by
        rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2]
      rw [Finset.sum_congr rfl hT_expand, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun (sa : Σ S : Finset (Fin N), Fin N) _ ↦ ⟨insert sa.2 sa.1, sa.2⟩)
        ?_ ?_ ?_ ?_
      · rintro ⟨S, a⟩ hsa
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_compl] at hsa ⊢
        exact ⟨Finset.card_insert_of_notMem hsa.2 ▸ congrArg (· + 1) hsa.1,
          Finset.mem_insert_self a S⟩
      · rintro ⟨S₁, a₁⟩ h₁ ⟨S₂, a₂⟩ h₂ heq
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨hins_eq, ha_eq⟩
        have hia : a₁ = a₂ := eq_of_heq ha_eq
        subst hia
        simp only [Finset.mem_sigma, Finset.mem_compl] at h₁ h₂
        have hS_eq : S₁ = S₂ := by
          have he1 : (insert a₁ S₁).erase a₁ = S₁ := Finset.erase_insert h₁.2
          have he2 : (insert a₁ S₂).erase a₁ = S₂ := Finset.erase_insert h₂.2
          rw [← he1, hins_eq, he2]
        subst hS_eq; rfl
      · rintro ⟨T, a⟩ hta
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hta
        refine ⟨⟨T.erase a, a⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_compl]
          exact ⟨by rw [Finset.card_erase_of_mem hta.2, hta.1]; rfl, Finset.notMem_erase a T⟩
        · simp [Finset.insert_erase hta.2]
      · rintro ⟨S, a⟩ _; rfl
    have hsum_S :
        ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
          (∑ a ∈ Sᶜ, (f (xs a) - gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a)) ^ 2 /
            gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a)) / (p : ℝ) =
        (((m + 1 : ℕ) : ℝ) / (p : ℝ)) *
          (∑ T ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N)),
            rkhsNormSqOn k xs f T) -
        ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), rkhsNormSqOn k xs f S := by
      have hcongr (S : Finset (Fin N))
          (hS : S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N))) :
          (∑ a ∈ Sᶜ, (f (xs a) - gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a)) ^ 2 /
              gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a)) / (p : ℝ) =
            (∑ a ∈ Sᶜ, rkhsNormSqOn k xs f (insert a S)) / (p : ℝ) - rkhsNormSqOn k xs f S := by
        have hcard_c : Sᶜ.card = p := by
          rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, hmp]
        rw [Finset.sum_congr rfl (fun a ha ↦ hres_eq S a ha), Finset.sum_sub_distrib,
          Finset.sum_const, hcard_c, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hp_pos.ne']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_div, hdouble,
        mul_div_right_comm]
    -- Binomial identity: `(m + 1) * choose N (m + 1) = p * choose N m`
    have hbinom_nat : (m + 1) * Nat.choose N (m + 1) = p * Nat.choose N m := by
      rw [Nat.mul_comm (m + 1), Nat.choose_succ_right_eq N m, hmp, Nat.mul_comm]
    have hbinom : ((m + 1 : ℕ) : ℝ) * (Nat.choose N (m + 1) : ℝ) =
        (p : ℝ) * (Nat.choose N m : ℝ) := by exact_mod_cast hbinom_nat
    change ((∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        (∑ a ∈ Sᶜ, (f (xs a) - gpZeroPostMean k (fun i : S ↦ xs i.1) f (xs a)) ^ 2 /
          gpZeroPostVar k (fun i : S ↦ xs i.1) (xs a)) / (p : ℝ)) /
        (Nat.choose N p : ℝ)) = avgNu (m + 1) - avgNu m
    rw [hsum_S, hchoose_symm, sub_div]
    dsimp [avgNu]
    congr 1
    field_simp [hp_pos.ne', hchoose_pos.ne', hchoose_m1_pos.ne']
    linear_combination
      (∑ T ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N)), rkhsNormSqOn k xs f T) *
        hbinom
  -- Telescope `∑ p ∈ Icc 1 N, (avgNu (N - p + 1) - avgNu (N - p)) = avgNu N - avgNu 0`:
  have htel : ∑ p ∈ Finset.Icc 1 N, sigmaSqLPO k xs f p = avgNu N - avgNu 0 := by
    have hrew : ∑ p ∈ Finset.Icc 1 N, sigmaSqLPO k xs f p =
        ∑ q ∈ Finset.range N, (avgNu (q + 1) - avgNu q) := by
      refine Finset.sum_bij (fun p _ ↦ N - p) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_Icc] at hp
        rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_Icc] at hp₁ hp₂
        omega
      · intro q hq
        rw [Finset.mem_range] at hq
        refine ⟨N - q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        rw [Finset.mem_Icc] at hp
        rw [hstep p hp.1 hp.2]
    rw [hrew, Finset.sum_range_sub avgNu N]
  have h0 : avgNu 0 = 0 := by
    simp [avgNu, Finset.powersetCard_zero]
  have hN_val : avgNu N = (N : ℝ) * sigmaSqMLGeneral k xs f := by
    have hcard_univ : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
    have hpowN : Finset.powersetCard N (Finset.univ : Finset (Fin N)) = {Finset.univ} := by
      ext S
      rw [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨hsub, hc⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by rw [hcard_univ, hc]),
        fun h ↦ by subst h; exact ⟨Finset.subset_univ _, hcard_univ⟩⟩
    dsimp only [avgNu]
    rw [hpowN, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, div_one,
      sigmaSqMLGeneral_def, Fintype.card_fin]
    have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hNR_ne]
    let eUniv : (Finset.univ : Finset (Fin N)) ≃ Fin N :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [rkhsNormSqOn_def]
    have hG : gramMatrix k xs =
        (gramMatrix k (fun i : (Finset.univ : Finset (Fin N)) ↦ xs i.1)).reindex eUniv eUniv := by
      ext i j; simp [eUniv]
    have hG_inv : ((gramMatrix k (fun i : (Finset.univ : Finset (Fin N)) ↦ xs i.1)).reindex
        eUniv eUniv)⁻¹ =
        (gramMatrix k (fun i : (Finset.univ : Finset (Fin N)) ↦ xs i.1))⁻¹.reindex eUniv eUniv := by
      simp [Matrix.reindex_apply]
    rw [hG, hG_inv]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, dotProduct, Matrix.mulVec,
      Function.comp_apply]
    rw [← eUniv.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← eUniv.sum_comp]
    rfl
  have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htel, h0, sub_zero, hN_val, mul_div_cancel_left₀ _ hNR_ne]

end GeneralLPO

/-! ### 2. Explicit neighbor-difference expression for Brownian LPO-CV (Appendix C) -/

section BrownianLPO

/-- Explicit closed-form held-out residual term for a nonempty retained node set `S` and held-out
node `a ∉ S` under the Brownian motion kernel. -/
noncomputable def bmLPOResidualTerm {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ)
    (S : Finset (Fin N)) (hS : S.Nonempty) (a : Fin N) : ℝ :=
  let S_lo := S.filter (· < a)
  let S_hi := S.filter (a < ·)
  if hlo : S_lo.Nonempty then
    if hhi : S_hi.Nonempty then
      let xL := xs (S_lo.max' hlo)
      let xR := xs (S_hi.min' hhi)
      let dL := xs a - xL
      let dR := xR - xs a
      ((dL * (f xR - f (xs a)) - dR * (f (xs a) - f xL)) ^ 2) / ((dR + dL) * dR * dL)
    else
      let xL := xs (S.max' hS)
      ((f (xs a) - f xL) ^ 2) / (xs a - xL)
  else
    let xR := xs (S.min' hS)
    ((xR * f (xs a) - xs a * f xR) ^ 2) / (xs a * xR * (xR - xs a))

/-- **Explicit Brownian Held-Out Residual Formula**:
for ordered positive nodes $0 < x_1 < \dots < x_N$, any nonempty retained set `S`, and any
held-out index `a ∉ S`, `[f(x_a) - m_S(x_a)]^2 / k_S(x_a)` equals `bmLPOResidualTerm xs f S hS a`.
-/
theorem lpoResidual_bmKernel_eq_bmLPOResidualTerm {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (f : ℝ → ℝ)
    {S : Finset (Fin N)} (hS : S.Nonempty) {a : Fin N} (ha : a ∉ S) :
    (f (xs a) - gpZeroPostMean bmKernel (fun i : S ↦ xs i.1) f (xs a)) ^ 2 /
        gpZeroPostVar bmKernel (fun i : S ↦ xs i.1) (xs a) =
      bmLPOResidualTerm xs f S hS a := by
  let M : ℕ := S.card
  have hM : 1 ≤ M := Finset.card_pos.mpr hS
  let iso : Fin M ≃o S := S.orderIsoOfFin rfl
  let emb : Fin M ↪o Fin N := S.orderEmbOfFin rfl
  let ys : Fin M → ℝ := fun k ↦ xs (emb k)
  let e : Fin M ≃ S := iso.toEquiv
  have he_val (k : Fin M) : (e k).1 = emb k := by
    simp [e, iso, emb]
  have hm_eq := gpZeroPostMean_comp_equiv e bmKernel (fun i : S ↦ xs i.1) f (xs a)
  have hv_eq := gpZeroPostVar_comp_equiv e bmKernel (fun i : S ↦ xs i.1) (xs a)
  rw [← hm_eq, ← hv_eq]
  have hfn_eq : ((fun i : S ↦ xs i.1) ∘ e) = ys := funext fun k ↦ by
    simp [Function.comp_apply, he_val, ys]
  rw [hfn_eq]
  have hpos_y : ∀ k, 0 < ys k := fun k ↦ hpos (emb k)
  have hmono_y : StrictMono ys := fun u v huv ↦ hmono (emb.strictMono huv)
  dsimp [bmLPOResidualTerm]
  split_ifs with hlo hhi
  · -- `S_lo` and `S_hi` are both nonempty: `a` lies strictly between adjacent elements of `S`
    let iL : Fin N := (S.filter (· < a)).max' hlo
    let iR : Fin N := (S.filter (a < ·)).min' hhi
    have hiL_mem : iL ∈ S ∧ iL < a := Finset.mem_filter.mp (Finset.max'_mem _ hlo)
    have hiR_mem : iR ∈ S ∧ a < iR := Finset.mem_filter.mp (Finset.min'_mem _ hhi)
    let kL : Fin M := iso.symm ⟨iL, hiL_mem.1⟩
    let kR : Fin M := iso.symm ⟨iR, hiR_mem.1⟩
    have hemb_kL : emb kL = iL := by
      rw [← he_val kL]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨iL, hiL_mem.1⟩)
    have hemb_kR : emb kR = iR := by
      rw [← he_val kR]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨iR, hiR_mem.1⟩)
    have hkL_lt_kR : kL < kR :=
      emb.lt_iff_lt.mp (by rw [hemb_kL, hemb_kR]; exact hiL_mem.2.trans hiR_mem.2)
    -- No element of `S` lies strictly between `iL` and `iR`, so `kR.1 = kL.1 + 1`!
    have hkR_eq_succ : kR.1 = kL.1 + 1 := by
      have hkL_lt_val : kL.1 < kR.1 := Fin.lt_def.mp hkL_lt_kR
      by_contra hne
      have hmid_lt : kL.1 + 1 < kR.1 := by omega
      let kMid : Fin M := ⟨kL.1 + 1, hmid_lt.trans kR.2⟩
      let iMid : Fin N := emb kMid
      have hiMid_S : iMid ∈ S := S.orderEmbOfFin_mem rfl kMid
      have hL_lt_Mid : iL < iMid := by
        rw [← hemb_kL]; exact emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self kL.1))
      have hMid_lt_R : iMid < iR := by
        rw [← hemb_kR]; exact emb.strictMono (Fin.mk_lt_mk.mpr hmid_lt)
      rcases lt_trichotomy iMid a with hlt | heq | hgt
      · have hle := Finset.le_max' (S.filter (· < a)) iMid (Finset.mem_filter.mpr ⟨hiMid_S, hlt⟩)
        exact not_lt_of_ge hle hL_lt_Mid
      · exact ha (heq ▸ hiMid_S)
      · have hle := Finset.min'_le (S.filter (a < ·)) iMid (Finset.mem_filter.mpr ⟨hiMid_S, hgt⟩)
        exact not_lt_of_ge hle hMid_lt_R
    have hcast : extPt ys kR.castSucc = xs iL := by
      have hc : kR.castSucc = kL.succ := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_succ, hkR_eq_succ]
      rw [hc, extPt_succ]; simp [ys, hemb_kL]
    have hsucc : extPt ys kR.succ = xs iR := by simp [ys, hemb_kR]
    have hxL_le : extPt ys kR.castSucc ≤ xs a := by rw [hcast]; exact (hmono hiL_mem.2).le
    have hxR_ge : xs a ≤ extPt ys kR.succ := by rw [hsucc]; exact (hmono hiR_mem.2).le
    let g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else f x
    have hg0 : g 0 = 0 := by simp [g]
    have hfg : f ∘ ys = g ∘ ys := funext fun k ↦ by simp [g, (hpos_y k).ne']
    have hg_obs : gpZeroPostMean bmKernel ys f (xs a) = gpZeroPostMean bmKernel ys g (xs a) := by
      rw [gpZeroPostMean_def, gpZeroPostMean_def, hfg]
    rw [hg_obs, gpZeroPostMean_bmKernel_interval hpos_y hmono_y kR hxL_le hxR_ge hg0,
      gpZeroPostVar_bmKernel_interval hpos_y hmono_y kR hxL_le hxR_ge]
    simp only [extStep_apply, hcast, hsucc, g, (hpos iL).ne', (hpos iR).ne', ↓reduceIte]
    change (f (xs a) - ((xs iR - xs a) * f (xs iL) + (xs a - xs iL) * f (xs iR)) /
        (xs iR - xs iL)) ^ 2 / ((xs iR - xs a) * (xs a - xs iL) / (xs iR - xs iL)) =
      ((xs a - xs iL) * (f (xs iR) - f (xs a)) - (xs iR - xs a) * (f (xs a) - f (xs iL))) ^ 2 /
        (((xs iR - xs a) + (xs a - xs iL)) * (xs iR - xs a) * (xs a - xs iL))
    have hd1 : 0 < xs a - xs iL := sub_pos.mpr (hmono hiL_mem.2)
    have hd2 : 0 < xs iR - xs a := sub_pos.mpr (hmono hiR_mem.2)
    have hsum_eq : xs iR - xs iL = (xs iR - xs a) + (xs a - xs iL) := by ring
    rw [hsum_eq]
    field_simp [hd1.ne', hd2.ne', (add_pos hd2 hd1).ne']
    ring
  · -- `S_lo` nonempty, `S_hi` empty: `a` is strictly larger than all elements of `S`
    have hall_lt : ∀ s ∈ S, s < a := by
      intro s hs
      rcases lt_trichotomy s a with hlt | rfl | hgt
      · exact hlt
      · exact absurd hs ha
      · exact absurd ⟨s, Finset.mem_filter.mpr ⟨hs, hgt⟩⟩ hhi
    have hmax_eq : ys ⟨M - 1, by omega⟩ = xs (S.max' hS) := by
      dsimp [ys, emb]
      rw [Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr hS)]
    have hx_gt : ys ⟨M - 1, by omega⟩ < xs a := by
      rw [hmax_eq]; exact hmono (hall_lt _ (Finset.max'_mem S hS))
    rw [gpZeroPostMean_bmKernel_right hM hpos_y hmono_y hx_gt.le f,
      gpZeroPostVar_eq_gpZeroPostCov,
      gpZeroPostCov_bmKernel_right hM hpos_y hmono_y hx_gt.le le_rfl, hmax_eq]
  · -- `S_lo` empty: `a` is strictly smaller than all elements of `S`
    have hall_gt : ∀ s ∈ S, a < s := by
      intro s hs
      rcases lt_trichotomy s a with hlt | rfl | hgt
      · exact absurd ⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩⟩ hlo
      · exact absurd hs ha
      · exact hgt
    have hmin_eq : ys ⟨0, hM⟩ = xs (S.min' hS) := by
      dsimp [ys, emb]
      rw [Finset.orderEmbOfFin_zero rfl (Finset.card_pos.mpr hS)]
    have hx_lt : xs a < ys ⟨0, hM⟩ := by
      rw [hmin_eq]; exact hmono (hall_gt _ (Finset.min'_mem S hS))
    have hc0 : extPt ys (⟨0, hM⟩ : Fin M).castSucc = 0 := by
      have h0 : (⟨0, hM⟩ : Fin M).castSucc = 0 := rfl
      rw [h0, extPt_zero]
    have hs0 : extPt ys (⟨0, hM⟩ : Fin M).succ = ys ⟨0, hM⟩ := extPt_succ ys ⟨0, hM⟩
    have hxL0 : extPt ys (⟨0, hM⟩ : Fin M).castSucc ≤ xs a := by
      rw [hc0]; exact (hpos a).le
    have hxR0 : xs a ≤ extPt ys (⟨0, hM⟩ : Fin M).succ := by
      rw [hs0]; exact hx_lt.le
    rw [gpZeroPostMean_bmKernel_first hM hpos_y hmono_y (hpos a).le hx_lt.le f,
      gpZeroPostVar_bmKernel_interval hpos_y hmono_y ⟨0, hM⟩ hxL0 hxR0,
      extStep_apply, hc0, hs0, sub_zero, hmin_eq]
    have hxa : 0 < xs a := hpos a
    have hxR : 0 < xs (S.min' hS) := hpos (S.min' hS)
    have hdiff : 0 < xs (S.min' hS) - xs a :=
      sub_pos.mpr (hmono (hall_gt _ (Finset.min'_mem S hS)))
    field_simp [hxa.ne', hxR.ne', hdiff.ne']
    ring

/-- **Explicit Closed-Form Brownian Leave-$p$-Out Estimator**: for
`1 ≤ p < N` and ordered positive nodes $0 < x_1 < \dots < x_N$, `sigmaSqLPO bmKernel xs f p`
equals the average over all `(N - p)`-element retained subsets `S` of
`(1 / p) * ∑_{a ∈ Sᶜ} bmLPOResidualTerm xs f S _ a`. -/
theorem sigmaSqLPO_bmKernel_eq_explicit {N p : ℕ} (hp_lt : p < N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (f : ℝ → ℝ) :
    sigmaSqLPO bmKernel xs f p =
      (∑ S ∈ (Finset.powersetCard (N - p) (Finset.univ : Finset (Fin N))).attach,
        (∑ a ∈ S.1ᶜ, bmLPOResidualTerm xs f S.1
          (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.2).2]; omega)) a) /
          (p : ℝ)) / (Nat.choose N p : ℝ) := by
  rw [sigmaSqLPO, ← Finset.sum_attach]
  congr 1
  refine Finset.sum_congr rfl fun ⟨S, hS⟩ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  exact lpoResidual_bmKernel_eq_bmLPOResidualTerm hpos hmono f _ (Finset.mem_compl.mp ha)

end BrownianLPO

end Papers.arxiv_2307_07466
