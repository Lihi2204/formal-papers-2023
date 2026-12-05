module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keyi Chen, Francesco Orabona,
"Generalized Implicit Follow-The-Regularized-Leader", arXiv:2306.00201 (v1),
https://arxiv.org/abs/2306.00201. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2306.00201/README.md.
-/

public import Papers.arxiv_2306_00201.GeneralizedImplicitFTRL
public import Papers.arxiv_2306_00201.ProximalEquivalence

import Papers.arxiv_2306_00201.ConvexDuality

/-!
# Truncated Linear Surrogates (`aProx`) and Closed-Form Proximal Updates

Formalization of Section 6 (`aprox.tex`), the `Trunc` rule of Section 7 (`exp.tex:42`), and
Appendix C (`appendix.tex:59-79`) of Keyi Chen and Francesco Orabona, *Generalized Implicit
Follow-The-Regularized-Leader* (`arXiv:2306.00201v1`). Appendix A common-loss proximal updates live
in `Papers.«arxiv-2306.00201».CommonLossProx`.

## Main declarations

- **Truncated linear model** (`aprox.tex:13-16`): `truncatedLinearLoss`,
  `truncatedLinearLoss_def`, `truncatedLinearLoss_apply`, `truncatedLinearLoss_nonneg`,
  `truncatedLinearLoss_self_eq`, `truncatedLinearLoss_le`,
  `mem_subdifferential_truncatedLinearLoss_self`, `fenchelConjugate_truncatedLinearLoss_self_eq`,
  `convexOn_truncatedLinearLoss`, `continuous_truncatedLinearLoss`,
  `fenchelConjugate_loss_le_fenchelConjugate_truncatedLinearLoss`, and
  `lossConj_le_lossConj_truncatedLinearLoss`.
- **Theorem 6.1 (`aprox.tex:31-34`)**: `giftrlHEReal_aProx_le`, `giftrlHPrimeEReal_aProx_le`,
  `giftrlH_aProx_le`, `giftrlH_aProx_le_of_isMinOn_ereal`, `giftrlDelta_nonneg_of_aProx`,
  `giftrlHPrime_aProx_le`, `giftrlHPrime_aProx_le_of_isMinOn_ereal`, and
  `giftrlDeltaPrime_nonneg_of_aProx`.
- **Corollary 6.2 (`\label{cor:aprox}`, `aprox.tex:56-69`, `appendix.tex:59-79`, `exp.tex:42`)**:
  `mem_euclideanProxSet_max_affine`, `mem_euclideanProxSet_truncatedLinearLoss`,
  `eq_of_mem_euclideanProxSet_truncatedLinearLoss`, `mem_euclideanProxSet_truncatedLinearLoss_self`,
  `proximalMap_truncatedLinearLoss`, `cor_aprox_inexact`, `cor_aprox_inexact_of_isMinOn`,
  `cor_aprox_inexact_of_isMinOn_ereal`, `cor_aprox_exact_repaired`,
  `cor_aprox_exact_repaired_of_isMinOn`, `cor_aprox_exact_eq_lambda`,
  `cor_aprox_exact_eq_lambda_of_isMinOn`, `aprox_trunc_subgradient_eq`,
  `counterexample_cor_aprox_exact_varying_lambda`, and `aprox_concrete_witness`.

## Source correspondence notes

- `aprox.tex`, Eqs. `(11)`–`(12)` (`\label{eq:aprox_h}`, `\label{eq:aprox_hprime}`): `\argmin_{\bz}`
  writes `\bz_t` instead of dummy `\bz`.
- `aprox.tex`, Corollary 6.2 (`\label{cor:aprox}`, exact-update display `aprox.tex:59-63`) &
  Appendix C (`appendix.tex:63-78`): evaluating `\hat{\ell}_t` at
  `(\lambda_t / \lambda_{t+1})\bx_t` rather than `\bx_t` produces
  `\max(\ell_t(\bx_t) + (\lambda_t/\lambda_{t+1} - 1)\langle \bg_t, \bx_t\rangle, 0)` when
  `\lambda_{t+1} \ne \lambda_t` (`cor_aprox_exact_repaired`, `cor_aprox_exact_repaired_of_isMinOn`),
  matching the unnumbered exact-update display (`aprox.tex:60-63`) for `\lambda_{t+1} = \lambda_t`
  (`cor_aprox_exact_eq_lambda`) and refuted otherwise
  (`counterexample_cor_aprox_exact_varying_lambda`).
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_00201

section TruncatedLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Truncated linear lower-bound model
`\hat{\ell}_t(x) = \max(\ell(x_t) + \langle g_t, x - x_t \rangle, 0)` around `x_t` with
subgradient `g_t`. -/
@[expose] def truncatedLinearLoss (ℓ : E → ℝ) (x_t g_t x : E) : ℝ :=
  max (ℓ x_t + ⟪g_t, x - x_t⟫_ℝ) 0

/-- Defining formula of `Papers.«arxiv-2306.00201».truncatedLinearLoss`. -/
theorem truncatedLinearLoss_def (ℓ : E → ℝ) (x_t g_t x : E) :
    truncatedLinearLoss ℓ x_t g_t x = max (ℓ x_t + ⟪g_t, x - x_t⟫_ℝ) 0 := rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».truncatedLinearLoss`. -/
@[simp, grind =]
theorem truncatedLinearLoss_apply (ℓ : E → ℝ) (x_t g_t x : E) :
    truncatedLinearLoss ℓ x_t g_t x = max (ℓ x_t + ⟪g_t, x - x_t⟫_ℝ) 0 := rfl

/-- The truncated linear model is everywhere nonnegative. -/
theorem truncatedLinearLoss_nonneg (ℓ : E → ℝ) (x_t g_t x : E) :
    0 ≤ truncatedLinearLoss ℓ x_t g_t x := le_max_right _ _

/-- When `0 ≤ ℓ x_t`, the truncated linear model agrees with `ℓ` at `x_t`. -/
theorem truncatedLinearLoss_self_eq {ℓ : E → ℝ} {x_t g_t : E} (hℓ : 0 ≤ ℓ x_t) :
    truncatedLinearLoss ℓ x_t g_t x_t = ℓ x_t := by simp [hℓ]

/-- When `0 ≤ ℓ x` and `g_t ∈ ∂ℓ(x_t)`, the truncated linear model lower-bounds `ℓ x`. -/
theorem truncatedLinearLoss_le {ℓ : E → ℝ} {x_t g_t x : E} (hℓ : 0 ≤ ℓ x)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_t) :
    truncatedLinearLoss ℓ x_t g_t x ≤ ℓ x := by
  refine max_le ?_ hℓ
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) ℓ).1 hg x
  rwa [innerₗ_apply_apply, real_inner_comm] at hsub

/-- When `0 ≤ ℓ x_t`, `g_t` is also a subgradient of `truncatedLinearLoss ℓ x_t g_t` at `x_t`. -/
theorem mem_subdifferential_truncatedLinearLoss_self {ℓ : E → ℝ} {x_t g_t : E} (hℓ : 0 ≤ ℓ x_t) :
    g_t ∈ TauCeti.subdifferential (innerₗ E)
      (fun w ↦ (truncatedLinearLoss ℓ x_t g_t w : EReal)) x_t := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro y
  rw [innerₗ_apply_apply, real_inner_comm, truncatedLinearLoss_self_eq hℓ, truncatedLinearLoss_def]
  exact le_max_left _ _

/-- When `0 ≤ ℓ` and `g_t ∈ ∂ℓ(x_t)`, the extended-real Fenchel conjugate of the truncated linear
model at `g_t` equals `ℓ^\star(g_t)`. -/
theorem fenchelConjugate_truncatedLinearLoss_self_eq {ℓ : E → ℝ} {x_t g_t : E}
    (hℓ : ∀ u, 0 ≤ ℓ u)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_t) :
    TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss ℓ x_t g_t u : EReal)) g_t =
      TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ u : EReal)) g_t := by
  rw [mem_subdifferential_coe_iff_fenchelConjugate_eq.1
        (mem_subdifferential_truncatedLinearLoss_self (hℓ x_t)),
      mem_subdifferential_coe_iff_fenchelConjugate_eq.1 hg, truncatedLinearLoss_self_eq (hℓ x_t)]

private lemma convexOn_const_add_inner_sub (c : ℝ) (g x₀ : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ c + ⟪g, x - x₀⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  dsimp only
  rw [show (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) by
    calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by module,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [smul_eq_mul]; linarith [show (a + b) * c = c by rw [hab, one_mul]]

/-- The truncated linear model is convex on `Set.univ`. -/
theorem convexOn_truncatedLinearLoss (ℓ : E → ℝ) (x_t g_t : E) :
    ConvexOn ℝ Set.univ (truncatedLinearLoss ℓ x_t g_t) :=
  (convexOn_const_add_inner_sub (ℓ x_t) g_t x_t).sup (convexOn_const 0 convex_univ)

/-- The truncated linear model is continuous on `E`. -/
theorem continuous_truncatedLinearLoss (ℓ : E → ℝ) (x_t g_t : E) :
    Continuous (truncatedLinearLoss ℓ x_t g_t) := by unfold truncatedLinearLoss; fun_prop

/-- Extended-real Fenchel conjugate domination `\ell_t^\star(z) \le \hat{\ell}_t^\star(z)`. -/
theorem fenchelConjugate_loss_le_fenchelConjugate_truncatedLinearLoss {ℓ : E → ℝ} {x_t g_t : E}
    (hℓ : ∀ x, 0 ≤ ℓ x)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_t) (z : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ℓ x : EReal)) z ≤
      TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ (truncatedLinearLoss ℓ x_t g_t x : EReal)) z :=
  TauCeti.fenchelConjugate_antitone (innerₗ E)
    (fun x ↦ EReal.coe_le_coe_iff.2 (truncatedLinearLoss_le (hℓ x) hg)) z

/-- Real-valued conjugate domination `lossConj ℓ z ≤ lossConj (truncatedLinearLoss ℓ x_t g_t) z`
whenever the conjugate of the truncated linear model is not `⊤`. -/
theorem lossConj_le_lossConj_truncatedLinearLoss {ℓ : E → ℝ} {x_t g_t z : E}
    (hℓ : ∀ x, 0 ≤ ℓ x)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_t)
    (hhat_fin :
      TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ (truncatedLinearLoss ℓ x_t g_t x : EReal)) z ≠ ⊤) :
    lossConj ℓ z ≤ lossConj (truncatedLinearLoss ℓ x_t g_t) z :=
  EReal.toReal_le_toReal (fenchelConjugate_loss_le_fenchelConjugate_truncatedLinearLoss hℓ hg z)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := x_t) (EReal.coe_ne_top _) z) hhat_fin

end TruncatedLinear

/-! ### Theorem 6.1: Worst-case surrogate optimality of `aProx` updates -/

section Theorem61

private lemma real_add_toReal_le_of_isMinOn_ereal {E : Type*} {h : E → ℝ} {f g : E → EReal}
    {z₀ z₁ : E} (hmin : IsMinOn (fun w ↦ (h w : EReal) + f w) Set.univ z₀)
    (hf_bot : f z₀ ≠ ⊥) (hg_bot : g z₀ ≠ ⊥) (hg_le : g z₀ ≤ f z₀)
    (hf_fin₁ : f z₁ ≠ ⊤) (hf_bot₁ : f z₁ ≠ ⊥) :
    h z₀ + (g z₀).toReal ≤ h z₁ + (f z₁).toReal := by
  have hle : (h z₀ : EReal) + f z₀ ≤ (h z₁ : EReal) + f z₁ := hmin (Set.mem_univ z₁)
  have hf_fin₀ : f z₀ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_add_top, ← EReal.coe_toReal hf_fin₁ hf_bot₁, ← EReal.coe_add,
      top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  rw [← EReal.coe_toReal hf_fin₀ hf_bot, ← EReal.coe_toReal hf_fin₁ hf_bot₁,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hreal : (g z₀).toReal ≤ (f z₀).toReal := EReal.toReal_le_toReal hg_le hg_bot hf_fin₀
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma aProx_ereal_obj_le {reg : E → ℝ} {V : Set E} {ℓ : E → ℝ} {θ z_t g_t x_t : E}
    (hℓ : ∀ u, 0 ≤ ℓ u)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_t)
    (hz_min : IsMinOn (fun w ↦ TauCeti.fenchelConjugate (innerₗ E) (restrictToSet reg V) (θ - w) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss ℓ x_t g_t u : EReal)) w) Set.univ z_t) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet reg V) (θ - z_t) +
        TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ u : EReal)) z_t ≤
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet reg V) (θ - g_t) +
        TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ u : EReal)) g_t := by
  calc
    _ ≤ TauCeti.fenchelConjugate (innerₗ E) (restrictToSet reg V) (θ - z_t) +
          TauCeti.fenchelConjugate (innerₗ E)
            (fun u ↦ (truncatedLinearLoss ℓ x_t g_t u : EReal)) z_t :=
        add_le_add_right
          (fenchelConjugate_loss_le_fenchelConjugate_truncatedLinearLoss hℓ hg z_t) _
    _ ≤ TauCeti.fenchelConjugate (innerₗ E) (restrictToSet reg V) (θ - g_t) +
          TauCeti.fenchelConjugate (innerₗ E)
            (fun u ↦ (truncatedLinearLoss ℓ x_t g_t u : EReal)) g_t := hz_min (Set.mem_univ g_t)
    _ = _ := by rw [fenchelConjugate_truncatedLinearLoss_self_eq hℓ hg]

/-- **Theorem 6.1 (`aprox.tex:31-34`, extended-real exact update Eq. `(11)`)**: if `z_t` minimizes
`w ↦ \psi^\star_{t+1,V}(\theta_t - w) + \hat{\ell}^\star_t(w)` in `EReal`, then
`giftrlHEReal \psi V \ell zSeq t (z_t) \le giftrlHEReal \psi V \ell zSeq t (g_t)`. -/
theorem giftrlHEReal_aProx_le {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ} (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_min : IsMinOn (fun w ↦
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V) (giftrlTheta zSeq t - w) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    giftrlHEReal ψ V ℓ zSeq t (zSeq t) ≤ giftrlHEReal ψ V ℓ zSeq t (gSeq t) :=
  aProx_ereal_obj_le hℓ hg hz_min

/-- **Theorem 6.1 (`aprox.tex:31-34`, extended-real inexact update Eq. `(12)`)**: if `z_t` minimizes
`w ↦ \psi^\star_{t,V}(\theta_t - w) + \hat{\ell}^\star_t(w)` in `EReal`, then
`giftrlHPrimeEReal \psi V \ell zSeq t (z_t) \le giftrlHPrimeEReal \psi V \ell zSeq t (g_t)`. -/
theorem giftrlHPrimeEReal_aProx_le {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ} (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_min : IsMinOn (fun w ↦
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta zSeq t - w) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    giftrlHPrimeEReal ψ V ℓ zSeq t (zSeq t) ≤ giftrlHPrimeEReal ψ V ℓ zSeq t (gSeq t) :=
  aProx_ereal_obj_le hℓ hg hz_min

private lemma aProx_dual_obj_le {reg : E → ℝ} {V : Set E} {ℓ : E → ℝ} {θ z_t g_t x_t : E}
    (hℓ : ∀ u, 0 ≤ ℓ u)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x_t)
    (hz_min : IsMinOn (fun w ↦ (restrictedConj reg V (θ - w) : EReal) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss ℓ x_t g_t u : EReal)) w) Set.univ z_t) :
    restrictedConj reg V (θ - z_t) + lossConj ℓ z_t ≤
      restrictedConj reg V (θ - g_t) + lossConj ℓ g_t := by
  have hg_hat := mem_subdifferential_truncatedLinearLoss_self (ℓ := ℓ) (g_t := g_t) (hℓ x_t)
  have hstep := real_add_toReal_le_of_isMinOn_ereal hz_min
    (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := x_t) (EReal.coe_ne_top _) z_t)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := x_t) (EReal.coe_ne_top _) z_t)
    (fenchelConjugate_loss_le_fenchelConjugate_truncatedLinearLoss hℓ hg z_t)
    (fenchelConjugate_loss_ne_top_of_mem_subdifferential hg_hat)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := x_t) (EReal.coe_ne_top _) g_t)
  rw [lossConj_eq_inner_sub_of_mem_subdifferential hg,
    ← (by rw [lossConj_eq_inner_sub_of_mem_subdifferential hg_hat,
      truncatedLinearLoss_self_eq (hℓ x_t)] :
      lossConj (truncatedLinearLoss ℓ x_t g_t) g_t = ⟪x_t, g_t⟫_ℝ - ℓ x_t)]
  exact hstep

/-- **Theorem 6.1 (`aprox.tex:31-34`, exact update Eq. `(11)`)**: if `z_t` minimizes
`w ↦ \psi^\star_{t+1,V}(\theta_t - w) + \hat{\ell}^\star_t(w)`, then `H_t(z_t) \le H_t(g_t)`. -/
theorem giftrlH_aProx_le {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E}
    {t : ℕ} (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_min : IsMinOn (fun w ↦ (restrictedConj (ψ (t + 1)) V (giftrlTheta zSeq t - w) : EReal) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    giftrlH ψ V ℓ zSeq t (zSeq t) ≤ giftrlH ψ V ℓ zSeq t (gSeq t) :=
  aProx_dual_obj_le hℓ hg hz_min

private lemma giftrlHEReal_le_imp_giftrlH_le {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ} (hV : V.Nonempty)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hψ_fin : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V)
      (giftrlTheta zSeq t - gSeq t) ≠ ⊤)
    (hle : giftrlHEReal ψ V ℓ zSeq t (zSeq t) ≤ giftrlHEReal ψ V ℓ zSeq t (gSeq t)) :
    giftrlH ψ V ℓ zSeq t (zSeq t) ≤ giftrlH ψ V ℓ zSeq t (gSeq t) := by
  obtain ⟨x₀, hx₀⟩ := hV
  have hψ_bot_z : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V)
      (giftrlTheta zSeq t - zSeq t) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E)
      (by rw [restrictToSet_of_mem _ hx₀]; exact EReal.coe_ne_top _) _
  have hℓ_bot_z : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (zSeq t) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := x t) (EReal.coe_ne_top _) (zSeq t)
  rw [giftrlHEReal_eq_coe_giftrlH ⟨x₀, hx₀⟩ hψ_fin
    (fenchelConjugate_loss_ne_top_of_mem_subdifferential hg)] at hle
  have hψ_fin_z : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V)
      (giftrlTheta zSeq t - zSeq t) ≠ ⊤ := fun htop ↦ by
    rw [giftrlHEReal_def, htop, EReal.top_add_of_ne_bot hℓ_bot_z, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hℓ_fin_z : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (zSeq t) ≠ ⊤ :=
    fun htop ↦ by
      rw [giftrlHEReal_def, htop, EReal.add_top_of_ne_bot hψ_bot_z, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
  rwa [giftrlHEReal_eq_coe_giftrlH ⟨x₀, hx₀⟩ hψ_fin_z hℓ_fin_z, EReal.coe_le_coe_iff] at hle

/-- Real-valued `giftrlH` bound deduced directly from extended-real minimization Eq. `(11)` when `V`
is nonempty and `\psi^\star_{t+1,V}(\theta_t - g_t) \ne \top`. -/
theorem giftrlH_aProx_le_of_isMinOn_ereal {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ} (hV : V.Nonempty) (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hψ_fin : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V)
      (giftrlTheta zSeq t - gSeq t) ≠ ⊤)
    (hz_min : IsMinOn (fun w ↦
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V) (giftrlTheta zSeq t - w) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    giftrlH ψ V ℓ zSeq t (zSeq t) ≤ giftrlH ψ V ℓ zSeq t (gSeq t) :=
  giftrlHEReal_le_imp_giftrlH_le hV hg hψ_fin (giftrlHEReal_aProx_le hℓ hg hz_min)

/-- Corollary of Theorem 6.1: under the `aProx` update Eq. `(11)`, the single-round surrogate
improvement `giftrlDelta ψ V ℓ zSeq gSeq t = H_t(g_t) - H_t(z_t)` is nonnegative. -/
theorem giftrlDelta_nonneg_of_aProx {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ} (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_min : IsMinOn (fun w ↦ (restrictedConj (ψ (t + 1)) V (giftrlTheta zSeq t - w) : EReal) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    0 ≤ giftrlDelta ψ V ℓ zSeq gSeq t :=
  sub_nonneg.2 (giftrlH_aProx_le hℓ hg hz_min)

/-- **Theorem 6.1 (`aprox.tex:31-34`, inexact update Eq. `(12)`)**: if `z_t` minimizes
`w ↦ \psi^\star_{t,V}(\theta_t - w) + \hat{\ell}^\star_t(w)`, then `H'_t(z_t) \le H'_t(g_t)`. -/
theorem giftrlHPrime_aProx_le {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E}
    {t : ℕ} (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_min : IsMinOn (fun w ↦ (restrictedConj (ψ t) V (giftrlTheta zSeq t - w) : EReal) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    giftrlHPrime ψ V ℓ zSeq t (zSeq t) ≤ giftrlHPrime ψ V ℓ zSeq t (gSeq t) :=
  aProx_dual_obj_le hℓ hg hz_min

/-- Real-valued `giftrlHPrime` bound deduced directly from extended-real minimization Eq. `(12)`
when `V` is nonempty and `\psi^\star_{t,V}(\theta_t - g_t) \ne \top`. -/
theorem giftrlHPrime_aProx_le_of_isMinOn_ereal {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ} (hV : V.Nonempty) (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hψ_fin : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V)
      (giftrlTheta zSeq t - gSeq t) ≠ ⊤)
    (hz_min : IsMinOn (fun w ↦
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta zSeq t - w) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    giftrlHPrime ψ V ℓ zSeq t (zSeq t) ≤ giftrlHPrime ψ V ℓ zSeq t (gSeq t) :=
  giftrlHEReal_le_imp_giftrlH_le (ψ := fun k ↦ ψ (k - 1)) hV hg hψ_fin
    (giftrlHEReal_aProx_le (ψ := fun k ↦ ψ (k - 1)) hℓ hg hz_min)

/-- Corollary of Theorem 6.1: under the `aProx` update Eq. `(12)`, the single-round surrogate
improvement `giftrlDeltaPrime ψ V ℓ zSeq gSeq t = H'_t(g_t) - H'_t(z_t)` is nonnegative. -/
theorem giftrlDeltaPrime_nonneg_of_aProx {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ} (hℓ : ∀ u, 0 ≤ ℓ t u)
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_min : IsMinOn (fun w ↦ (restrictedConj (ψ t) V (giftrlTheta zSeq t - w) : EReal) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    0 ≤ giftrlDeltaPrime ψ V ℓ zSeq gSeq t :=
  sub_nonneg.2 (giftrlHPrime_aProx_le hℓ hg hz_min)

end Theorem61

/-! ### Closed-form proximal operator of truncated linear models and Corollary 6.2 -/

section Corollary62

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form Euclidean proximal point of `x ↦ max (a + ⟪g, x - x₀⟫_ℝ) 0` for `η > 0` and
`g ≠ 0`: `y - min η (max (a + ⟪g, y - x₀⟫_ℝ) 0 / ‖g‖ ^ 2) • g`. -/
theorem mem_euclideanProxSet_max_affine {η a : ℝ} {g x₀ y : E}
    (hη : 0 < η) (hg : g ≠ 0) :
    y - min η (max (a + ⟪g, y - x₀⟫_ℝ) 0 / ‖g‖ ^ 2) • g ∈
      euclideanProxSet η (fun x ↦ max (a + ⟪g, x - x₀⟫_ℝ) 0) y := by
  have hconv : ConvexOn ℝ Set.univ (fun x : E ↦ max (a + ⟪g, x - x₀⟫_ℝ) 0) :=
    (convexOn_const_add_inner_sub a g x₀).sup (convexOn_const 0 convex_univ)
  rw [mem_euclideanProxSet_iff_mem_subdifferential hconv hη, TauCeti.mem_subdifferential_coe_iff]
  set s : ℝ := a + ⟪g, y - x₀⟫_ℝ
  set α : ℝ := min η (max s 0 / ‖g‖ ^ 2)
  set p : E := y - α • g
  have hgnorm : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
  have hp_in : a + ⟪g, p - x₀⟫_ℝ = s - α * ‖g‖ ^ 2 := by
    rw [show p - x₀ = (y - x₀) - α • g by simp only [p]; abel, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [s]; ring
  intro w
  rw [innerₗ_apply_apply, show η⁻¹ • (y - p) = (η⁻¹ * α) • g by
    simp only [p, sub_sub_cancel, smul_smul], real_inner_smul_right, real_inner_comm (y := w - p)]
  have hw_split : a + ⟪g, w - x₀⟫_ℝ = (a + ⟪g, p - x₀⟫_ℝ) + ⟪g, w - p⟫_ℝ := by
    rw [show w - x₀ = (p - x₀) + (w - p) by abel, inner_add_right]; ring
  rcases le_or_gt s 0 with hs_le | hs_pos
  · have hα0 : α = 0 := by simp only [α, max_eq_right hs_le, zero_div]; exact min_eq_right hη.le
    rw [hα0, mul_zero, zero_mul, add_zero, hp_in, hα0, zero_mul, sub_zero, max_eq_right hs_le]
    exact le_max_right _ _
  · rcases lt_or_ge s (η * ‖g‖ ^ 2) with hs_lt | hs_ge
    · have hα_eq : α = s / ‖g‖ ^ 2 := by
        dsimp only [α]
        rw [min_eq_right (by rw [max_eq_left hs_pos.le, div_le_iff₀ hgnorm]; exact hs_lt.le :
          max s 0 / ‖g‖ ^ 2 ≤ η), max_eq_left hs_pos.le]
      have hp_zero : a + ⟪g, p - x₀⟫_ℝ = 0 := by
        rw [hp_in, hα_eq, div_mul_cancel₀ _ hgnorm.ne', sub_self]
      have hc_nn : 0 ≤ η⁻¹ * α := mul_nonneg (inv_nonneg.2 hη.le) (by rw [hα_eq]; positivity)
      have hc_le : η⁻¹ * α ≤ 1 := by rw [inv_mul_le_iff₀ hη, mul_one]; exact min_le_left _ _
      rw [show max (a + ⟪g, p - x₀⟫_ℝ) 0 = 0 by simp [hp_zero], zero_add]
      rcases le_or_gt ⟪g, w - p⟫_ℝ 0 with hgw_le | hgw_pos
      · exact (mul_nonpos_of_nonneg_of_nonpos hc_nn hgw_le).trans (le_max_right _ _)
      · calc η⁻¹ * α * ⟪g, w - p⟫_ℝ ≤ 1 * ⟪g, w - p⟫_ℝ :=
        mul_le_mul_of_nonneg_right hc_le hgw_pos.le
          _ = a + ⟪g, w - x₀⟫_ℝ := by rw [one_mul, hw_split, hp_zero, zero_add]
          _ ≤ max (a + ⟪g, w - x₀⟫_ℝ) 0 := le_max_left _ _
    · have hα_eq : α = η := min_eq_left (by
        rw [max_eq_left hs_pos.le, le_div_iff₀ hgnorm]; exact hs_ge)
      rw [max_eq_left (by rw [hp_in, hα_eq]; linarith : 0 ≤ a + ⟪g, p - x₀⟫_ℝ),
        show η⁻¹ * α = 1 by rw [hα_eq, inv_mul_cancel₀ hη.ne'], one_mul, ← hw_split]
      exact le_max_left _ _

/-- Closed-form Euclidean proximal point of `truncatedLinearLoss ℓ x₀ g` at `y` (`appendix.tex:65`,
generalized to arbitrary query point `y`). -/
theorem mem_euclideanProxSet_truncatedLinearLoss {η : ℝ} {ℓ : E → ℝ} {x₀ g y : E}
    (hη : 0 < η) (hg : g ≠ 0) :
    y - min η (max (ℓ x₀ + ⟪g, y - x₀⟫_ℝ) 0 / ‖g‖ ^ 2) • g ∈
      euclideanProxSet η (truncatedLinearLoss ℓ x₀ g) y :=
  mem_euclideanProxSet_max_affine hη hg

/-- Uniqueness characterization of the Euclidean proximal point of `truncatedLinearLoss ℓ x₀ g`. -/
theorem eq_of_mem_euclideanProxSet_truncatedLinearLoss {η : ℝ} {ℓ : E → ℝ} {x₀ g y p : E}
    (hη : 0 < η) (hg : g ≠ 0) (hp : p ∈ euclideanProxSet η (truncatedLinearLoss ℓ x₀ g) y) :
    p = y - min η (max (ℓ x₀ + ⟪g, y - x₀⟫_ℝ) 0 / ‖g‖ ^ 2) • g :=
  subsingleton_euclideanProxSet (convexOn_truncatedLinearLoss ℓ x₀ g) hη.le hp
    (mem_euclideanProxSet_truncatedLinearLoss hη hg)

/-- At `y = x₀` with `0 ≤ ℓ x₀`, the proximal point of `truncatedLinearLoss ℓ x₀ g` simplifies to
`x₀ - min η (ℓ x₀ / ‖g‖ ^ 2) • g` (`appendix.tex:65-66`). -/
theorem mem_euclideanProxSet_truncatedLinearLoss_self {η : ℝ} {ℓ : E → ℝ} {x₀ g : E}
    (hη : 0 < η) (hℓ : 0 ≤ ℓ x₀) (hg : g ≠ 0) :
    x₀ - min η (ℓ x₀ / ‖g‖ ^ 2) • g ∈
      euclideanProxSet η (truncatedLinearLoss ℓ x₀ g) x₀ := by
  simpa only [sub_self, inner_zero_right, add_zero, max_eq_left hℓ] using
    mem_euclideanProxSet_truncatedLinearLoss (ℓ := ℓ) (x₀ := x₀) (y := x₀) hη hg

/-- Direct `TauCeti.proximalMap` closed form for `truncatedLinearLoss ℓ x₀ g` on a Hilbert space
(`appendix.tex:65`, generalized to arbitrary query point `y`). -/
theorem proximalMap_truncatedLinearLoss [CompleteSpace E] {lam : ℝ} {ℓ : E → ℝ} {x₀ g y : E}
    (hlam : 0 < lam) (hg : g ≠ 0) :
    TauCeti.proximalMap
        (fun w ↦ (truncatedLinearLoss ℓ x₀ g w : EReal)) ⟨1 / lam, by positivity⟩ y =
      y - min (1 / lam) (max (ℓ x₀ + ⟪g, y - x₀⟫_ℝ) 0 / ‖g‖ ^ 2) • g :=
  ((mem_euclideanProxSet_iff_eq_proximalMap (η := ⟨1 / lam, by positivity⟩)
      (one_div_pos.2 hlam) (convexOn_truncatedLinearLoss ℓ x₀ g)
      (continuous_truncatedLinearLoss ℓ x₀ g).lowerSemicontinuous).1
    (mem_euclideanProxSet_truncatedLinearLoss (one_div_pos.2 hlam) hg)).symm

private lemma fenchelConjugate_restrictToSet_quadRegularizer_univ_ne_top {l : ℝ} (hl : 0 < l)
    (θ : E) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (quadRegularizer l) Set.univ) θ ≠ ⊤ := by
  have hr :
      restrictToSet (quadRegularizer l) Set.univ = fun w : E ↦ (quadRegularizer l w : EReal) := by
    ext w; rw [restrictToSet_of_mem _ (Set.mem_univ w)]
  rw [hr, fenchelConjugate_quadRegularizer hl]; exact EReal.coe_ne_top _

private lemma hasGradientAt_restrictedConj_quadRegularizer_univ [CompleteSpace E] {l : ℝ}
    (hl : 0 < l) (θ : E) :
    HasGradientAt (restrictedConj (quadRegularizer l) Set.univ) (l⁻¹ • θ) θ := by
  have hr : restrictedConj (quadRegularizer l) Set.univ =
      fun θ' : E ↦ l⁻¹ * ((1 / 2 : ℝ) * ‖θ'‖ ^ 2) := by
    ext θ'; rw [restrictedConj_quadRegularizer_univ hl]; ring
  rw [hr, hasGradientAt_iff_hasFDerivAt]
  convert (hasFDerivAt_half_norm_sq θ).const_mul l⁻¹ using 1
  ext v; simp only [smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

/-- **Corollary 6.2 (`\label{cor:aprox}`, inexact update `aprox.tex:64-68`)**: with quadratic
regularizers `\psi_t(x) = (\lambda_t / 2)\|x\|^2` and
`z_t \in \partial\hat{\ell}_t(\lambda_t^{-1}\theta_{t+1})`, the generalized implicit FTRL update
has closed form `x_{t+1} = (\lambda_t/\lambda_{t+1}) x_t - \min(1/\lambda_{t+1},
(\lambda_t/\lambda_{t+1})(\ell_t(x_t)/\|g_t\|^2)) g_t`. -/
theorem cor_aprox_inexact {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1)) (hℓ : 0 ≤ ℓ t (x t)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz : zSeq t ∈ TauCeti.subdifferential (innerₗ E)
      (fun w ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) w : EReal))
      ((lam t)⁻¹ • giftrlTheta zSeq (t + 1))) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
      min (1 / lam (t + 1)) ((lam t / lam (t + 1)) * (ℓ t (x t) / ‖gSeq t‖ ^ 2)) • gSeq t := by
  have hp_eq := eq_of_mem_euclideanProxSet_truncatedLinearLoss (one_div_pos.2 hlam_t) hg
    ((quadRegularizer_inexact_update_iff_mem_euclideanProxSet
      (ℓ := fun _ ↦ truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hlam_t
      (convexOn_truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hx_cur).1 hz)
  simp only [sub_self, inner_zero_right, add_zero, max_eq_left hℓ] at hp_eq
  rw [quadRegularizer_inexact_update_eq_smul hlam_t hx_next, hp_eq, smul_sub, smul_smul,
    mul_min_of_nonneg _ _ (div_nonneg hlam_t.le hlam_next.le),
    show (lam t / lam (t + 1)) * (1 / lam t) = 1 / lam (t + 1) by
      field_simp [hlam_t.ne', hlam_next.ne']]

/-- **Corollary 6.2 (`\label{cor:aprox}`, inexact update `aprox.tex:64-68`)** derived directly from
the `aProx` minimization Eq. `(12)` with `V = Set.univ` and
`\psi_t(x) = (\lambda_t / 2)\|x\|^2`. -/
theorem cor_aprox_inexact_of_isMinOn [CompleteSpace E] {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1)) (hℓ : 0 ≤ ℓ t (x t)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz_min : IsMinOn (fun w ↦
      (restrictedConj (quadRegularizer (lam t)) Set.univ (giftrlTheta zSeq t - w) : EReal) +
      TauCeti.fenchelConjugate (innerₗ E)
        (fun u ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) u : EReal)) w) Set.univ (zSeq t)) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
      min (1 / lam (t + 1)) ((lam t / lam (t + 1)) * (ℓ t (x t) / ‖gSeq t‖ ^ 2)) • gSeq t := by
  have hgrad := hasGradientAt_restrictedConj_quadRegularizer_univ hlam_t (giftrlTheta zSeq t -
    zSeq t)
  have hz_sub := (isMin_restrictedConj_HPrime_iff_mem_subdifferential
    (ψ := fun k ↦ quadRegularizer (lam k)) (V := Set.univ)
    (ℓ := fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k))
    Set.univ_nonempty (fenchelConjugate_restrictToSet_quadRegularizer_univ_ne_top hlam_t)
    hgrad.differentiableAt (convexOn_truncatedLinearLoss (ℓ t) (x t) (gSeq t))
    (continuous_truncatedLinearLoss (ℓ t) (x t) (gSeq t)).lowerSemicontinuous).1 hz_min
  rw [giftrlTheta_succ, hgrad.gradient, ← giftrlTheta_succ] at hz_sub
  exact cor_aprox_inexact hlam_t hlam_next hℓ hg hx_cur hx_next hz_sub

/-- Extended-real `giftrlHPrimeEReal` version of `cor_aprox_inexact_of_isMinOn`. -/
theorem cor_aprox_inexact_of_isMinOn_ereal [CompleteSpace E] {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1)) (hℓ : 0 ≤ ℓ t (x t)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz_min : IsMinOn (giftrlHPrimeEReal (fun k ↦ quadRegularizer (lam k)) Set.univ
      (fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k)) zSeq t) Set.univ (zSeq t)) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
      min (1 / lam (t + 1)) ((lam t / lam (t + 1)) * (ℓ t (x t) / ‖gSeq t‖ ^ 2)) • gSeq t := by
  have hgrad := hasGradientAt_restrictedConj_quadRegularizer_univ hlam_t (giftrlTheta zSeq t -
    zSeq t)
  have hz_sub := (isMin_giftrlHPrimeEReal_iff_mem_subdifferential
    (ψ := fun k ↦ quadRegularizer (lam k)) (V := Set.univ)
    (ℓ := fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k))
    Set.univ_nonempty (fenchelConjugate_restrictToSet_quadRegularizer_univ_ne_top hlam_t)
    hgrad.differentiableAt (convexOn_truncatedLinearLoss (ℓ t) (x t) (gSeq t))
    (continuous_truncatedLinearLoss (ℓ t) (x t) (gSeq t)).lowerSemicontinuous).1 hz_min
  rw [giftrlTheta_succ, hgrad.gradient, ← giftrlTheta_succ] at hz_sub
  exact cor_aprox_inexact hlam_t hlam_next hℓ hg hx_cur hx_next hz_sub

/-- **Corollary 6.2 (`\label{cor:aprox}`, repaired exact update `aprox.tex:59-63`)**: with quadratic
regularizers `\psi_t(x) = (\lambda_t / 2)\|x\|^2` and `z_t \in \partial\hat{\ell}_t(x_{t+1})`,
the exact update evaluates the truncated linear model at `(\lambda_t / \lambda_{t+1}) x_t`,
giving `x_{t+1} = (\lambda_t/\lambda_{t+1}) x_t - \min(1/\lambda_{t+1},
\max(\ell_t(x_t) + (\lambda_t/\lambda_{t+1} - 1)\langle g_t, x_t\rangle, 0)/\|g_t\|^2) g_t`. -/
theorem cor_aprox_exact_repaired {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz : zSeq t ∈ TauCeti.subdifferential (innerₗ E)
      (fun w ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) w : EReal)) (x (t + 1))) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
      min (1 / lam (t + 1))
        (max (ℓ t (x t) + (lam t / lam (t + 1) - 1) * ⟪gSeq t, x t⟫_ℝ) 0 /
          ‖gSeq t‖ ^ 2) • gSeq t := by
  have hp_eq := eq_of_mem_euclideanProxSet_truncatedLinearLoss (one_div_pos.2 hlam_next) hg
    ((quadRegularizer_exact_update_iff_mem_euclideanProxSet
      (ℓ := fun _ ↦ truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hlam_t hlam_next
      (convexOn_truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hx_cur hx_next).1 hz)
  rw [show (lam t / lam (t + 1)) • x t - x t = (lam t / lam (t + 1) - 1) • x t by
    rw [sub_smul, one_smul], real_inner_smul_right] at hp_eq
  exact hp_eq

/-- **Corollary 6.2 (`\label{cor:aprox}`, repaired exact update `aprox.tex:59-63`)** derived
directly from the extended-real `aProx` minimization Eq. `(11)` with `V = Set.univ` and
`\psi_t(x) = (\lambda_t / 2)\|x\|^2`. -/
theorem cor_aprox_exact_repaired_of_isMinOn [CompleteSpace E] {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz_min : IsMinOn (giftrlHEReal (fun k ↦ quadRegularizer (lam k)) Set.univ
      (fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k)) zSeq t) Set.univ (zSeq t)) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
      min (1 / lam (t + 1))
        (max (ℓ t (x t) + (lam t / lam (t + 1) - 1) * ⟪gSeq t, x t⟫_ℝ) 0 /
          ‖gSeq t‖ ^ 2) • gSeq t := by
  have hgrad :=
    hasGradientAt_restrictedConj_quadRegularizer_univ hlam_next (giftrlTheta zSeq t - zSeq t)
  have hz_sub := (isMin_giftrlHEReal_iff_mem_subdifferential_next
    (ψ := fun k ↦ quadRegularizer (lam k)) (V := Set.univ)
    (ℓ := fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k))
    Set.univ_nonempty (fenchelConjugate_restrictToSet_quadRegularizer_univ_ne_top hlam_next)
    (Set.mem_univ _) ((isMinOn_giftrlObj_quadRegularizer_iff hlam_next (x (t + 1))).2 hx_next)
    hgrad.differentiableAt (convexOn_truncatedLinearLoss (ℓ t) (x t) (gSeq t))
    (continuous_truncatedLinearLoss (ℓ t) (x t) (gSeq t)).lowerSemicontinuous).1 hz_min
  exact cor_aprox_exact_repaired hlam_t hlam_next hg hx_cur hx_next hz_sub

/-- Constant-stepsize specialization of `cor_aprox_exact_repaired`: when `\lambda_{t+1} = \lambda_t`
and `0 \le \ell_t(x_t)`, the exact `aProx` update matches `aprox.tex:61-62`. -/
theorem cor_aprox_exact_eq_lambda {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_eq : lam (t + 1) = lam t) (hℓ : 0 ≤ ℓ t (x t)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz : zSeq t ∈ TauCeti.subdifferential (innerₗ E)
      (fun w ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) w : EReal)) (x (t + 1))) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
      min (1 / lam (t + 1)) (ℓ t (x t) / ‖gSeq t‖ ^ 2) • gSeq t := by
  have hrep := cor_aprox_exact_repaired hlam_t (hlam_eq ▸ hlam_t) hg hx_cur hx_next hz
  rwa [show lam t / lam (t + 1) - 1 = 0 by rw [hlam_eq, div_self hlam_t.ne', sub_self],
    zero_mul, add_zero, max_eq_left hℓ] at hrep

/-- Constant-stepsize specialization of `cor_aprox_exact_repaired_of_isMinOn` derived directly
from the extended-real `aProx` minimization Eq. `(11)`. -/
theorem cor_aprox_exact_eq_lambda_of_isMinOn [CompleteSpace E] {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_eq : lam (t + 1) = lam t) (hℓ : 0 ≤ ℓ t (x t)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz_min : IsMinOn (giftrlHEReal (fun k ↦ quadRegularizer (lam k)) Set.univ
      (fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k)) zSeq t) Set.univ (zSeq t)) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
      min (1 / lam (t + 1)) (ℓ t (x t) / ‖gSeq t‖ ^ 2) • gSeq t := by
  have hrep := cor_aprox_exact_repaired_of_isMinOn
    hlam_t (hlam_eq ▸ hlam_t) hg hx_cur hx_next hz_min
  rwa [show lam t / lam (t + 1) - 1 = 0 by rw [hlam_eq, div_self hlam_t.ne', sub_self],
    zero_mul, add_zero, max_eq_left hℓ] at hrep

/-- **`Trunc` subgradient formula (`exp.tex:42`)**: when `\lambda_{t+1} = \lambda_t` and
`0 \le \ell_t(x_t)`, setting `z_t = \min\{1, \lambda_t \ell_t(x_t) / \|g_t\|^2\} g_t` yields the
exact proximal step `x_{t+1} = x_t - \min(1 / \lambda_t, \ell_t(x_t) / \|g_t\|^2) g_t` and
satisfies `z_t \in \partial\hat{\ell}_t(x_{t+1})`. -/
theorem aprox_trunc_subgradient_eq {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hlam_t : 0 < lam t) (hlam_eq : lam (t + 1) = lam t) (hℓ : 0 ≤ ℓ t (x t)) (hg : gSeq t ≠ 0)
    (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz_eq : zSeq t = min 1 (lam t * ℓ t (x t) / ‖gSeq t‖ ^ 2) • gSeq t) :
    x (t + 1) = x t - min (1 / lam t) (ℓ t (x t) / ‖gSeq t‖ ^ 2) • gSeq t ∧
      zSeq t ∈ TauCeti.subdifferential (innerₗ E)
        (fun w ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) w : EReal)) (x (t + 1)) := by
  have hx_step : x (t + 1) = x t - min (1 / lam t) (ℓ t (x t) / ‖gSeq t‖ ^ 2) • gSeq t := by
    rw [hx_next, hlam_eq, giftrlTheta_succ, smul_sub, ← hx_cur, hz_eq, smul_smul,
      mul_min_of_nonneg _ _ (inv_nonneg.2 hlam_t.le),
      show (lam t)⁻¹ * 1 = 1 / lam t by rw [mul_one, one_div],
      show (lam t)⁻¹ * (lam t * ℓ t (x t) / ‖gSeq t‖ ^ 2) = ℓ t (x t) / ‖gSeq t‖ ^ 2 by
        field_simp [hlam_t.ne']]
  refine ⟨hx_step, ?_⟩
  rw [quadRegularizer_exact_update_iff_mem_euclideanProxSet
    (ℓ := fun _ ↦ truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hlam_t (hlam_eq ▸ hlam_t)
    (convexOn_truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hx_cur hx_next,
    hlam_eq, div_self hlam_t.ne', one_smul, hx_step]
  exact mem_euclideanProxSet_truncatedLinearLoss_self (one_div_pos.2 hlam_t) hℓ hg

/-- **`Trunc` subgradient formula (`exp.tex:42`, varying-`λ` inexact form)**: for arbitrary
`0 < lam t` and `0 < lam (t + 1)` with `0 ≤ ℓ_t(x_t)`, setting
`z_t = min 1 (λ_t ℓ_t(x_t) / ‖g_t‖^2) • g_t` yields the inexact `aProx` update
`x_{t+1} = (λ_t / λ_{t+1}) x_t - min (1 / λ_{t+1}) ((λ_t / λ_{t+1}) (ℓ_t(x_t) / ‖g_t‖^2)) g_t`
and satisfies `z_t ∈ ∂\hat{\ell}_t(λ_t⁻¹ θ_{t+1})`. -/
theorem aprox_trunc_inexact_subgradient_eq {lam : ℕ → ℝ} {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E}
    {t : ℕ} (hlam_t : 0 < lam t) (hlam_next : 0 < lam (t + 1)) (hℓ : 0 ≤ ℓ t (x t))
    (hg : gSeq t ≠ 0) (hx_cur : x t = (lam t)⁻¹ • giftrlTheta zSeq t)
    (hx_next : x (t + 1) = (lam (t + 1))⁻¹ • giftrlTheta zSeq (t + 1))
    (hz_eq : zSeq t = min 1 (lam t * ℓ t (x t) / ‖gSeq t‖ ^ 2) • gSeq t) :
    x (t + 1) = (lam t / lam (t + 1)) • x t -
        min (1 / lam (t + 1)) ((lam t / lam (t + 1)) * (ℓ t (x t) / ‖gSeq t‖ ^ 2)) • gSeq t ∧
      zSeq t ∈ TauCeti.subdifferential (innerₗ E)
        (fun w ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) w : EReal))
        ((lam t)⁻¹ • giftrlTheta zSeq (t + 1)) := by
  have hθ_step : (lam t)⁻¹ • giftrlTheta zSeq (t + 1) =
      x t - min (1 / lam t) (ℓ t (x t) / ‖gSeq t‖ ^ 2) • gSeq t := by
    rw [giftrlTheta_succ, smul_sub, ← hx_cur, hz_eq, smul_smul,
      mul_min_of_nonneg _ _ (inv_nonneg.2 hlam_t.le),
      show (lam t)⁻¹ * 1 = 1 / lam t by rw [mul_one, one_div],
      show (lam t)⁻¹ * (lam t * ℓ t (x t) / ‖gSeq t‖ ^ 2) = ℓ t (x t) / ‖gSeq t‖ ^ 2 by
        field_simp [hlam_t.ne']]
  have hz_sub : zSeq t ∈ TauCeti.subdifferential (innerₗ E)
      (fun w ↦ (truncatedLinearLoss (ℓ t) (x t) (gSeq t) w : EReal))
      ((lam t)⁻¹ • giftrlTheta zSeq (t + 1)) := by
    rw [quadRegularizer_inexact_update_iff_mem_euclideanProxSet
      (ℓ := fun _ ↦ truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hlam_t
      (convexOn_truncatedLinearLoss (ℓ t) (x t) (gSeq t)) hx_cur, hθ_step]
    exact mem_euclideanProxSet_truncatedLinearLoss_self (one_div_pos.2 hlam_t) hℓ hg
  exact ⟨cor_aprox_inexact hlam_t hlam_next hℓ hg hx_cur hx_next hz_sub, hz_sub⟩

/-- Counterexample showing that for varying regularization `\lambda_t \ne \lambda_{t+1}`, the exact
update in `aprox.tex:61-62` does not equal `x_{t+1}` without the inner-product shift in
`cor_aprox_exact_repaired`: on `E = \mathbb{R}` at `t = 1` with `\lambda_1 = 1`, `\lambda_2 = 2`,
`x_1 = 1`, `\ell_1(u) = \max(u - 3/4, 0)`, and `g_1 = 1`, we have `x_2 = 1/2` whereas
`(1/2)\cdot 1 - \min(1/2, (1/4)/1^2)\cdot 1 = 1/4 \ne 1/2`. -/
theorem counterexample_cor_aprox_exact_varying_lambda :
    ∃ (lam : ℕ → ℝ) (ℓ : ℕ → ℝ → ℝ) (zSeq gSeq x : ℕ → ℝ),
      (∀ k, 0 < lam k) ∧ (∀ k, lam k ≤ lam (k + 1)) ∧ (∀ k u, 0 ≤ ℓ k u) ∧
      (∀ k, ConvexOn ℝ Set.univ (ℓ k)) ∧
      (gSeq 1 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 1 w : EReal)) (x 1)) ∧
      gSeq 1 ≠ 0 ∧ x 1 = (lam 1)⁻¹ • giftrlTheta zSeq 1 ∧
      x 2 = (lam 2)⁻¹ • giftrlTheta zSeq 2 ∧
      (zSeq 1 ∈ TauCeti.subdifferential (innerₗ ℝ)
        (fun w ↦ (truncatedLinearLoss (ℓ 1) (x 1) (gSeq 1) w : EReal)) (x 2)) ∧
      x 2 ≠ (lam 1 / lam 2) • x 1 -
        min (1 / lam 2) (ℓ 1 (x 1) / ‖gSeq 1‖ ^ 2) • gSeq 1 := by
  let lam : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 2
  let ℓ : ℕ → ℝ → ℝ := fun _ u ↦ max (u - 3 / 4) 0
  let zSeq : ℕ → ℝ := fun k ↦ if k = 0 then -1 else 0
  let gSeq : ℕ → ℝ := fun _ ↦ 1
  let x : ℕ → ℝ := fun k ↦ (lam k)⁻¹ • giftrlTheta zSeq k
  have hθ1 : giftrlTheta zSeq 1 = 1 := by
    rw [giftrlTheta_succ, giftrlTheta_zero]; dsimp only [zSeq]; norm_num
  have hθ2 : giftrlTheta zSeq 2 = 1 := by
    rw [giftrlTheta_succ, hθ1]; dsimp only [zSeq]; norm_num
  have hx1 : x 1 = 1 := by
    change (lam 1)⁻¹ • giftrlTheta zSeq 1 = 1; rw [hθ1]; dsimp only [lam]; norm_num
  have hx2 : x 2 = 1 / 2 := by
    change (lam 2)⁻¹ • giftrlTheta zSeq 2 = 1 / 2; rw [hθ2]; dsimp only [lam]; norm_num
  refine ⟨lam, ℓ, zSeq, gSeq, x,
    fun k ↦ by dsimp only [lam]; split_ifs <;> norm_num,
    fun k ↦ by dsimp only [lam]; split_ifs <;> norm_num; omega,
    fun _ _ ↦ le_max_right _ _, fun _ ↦ ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, ?_,
    by dsimp only [gSeq]; norm_num, rfl, rfl, ?_, ?_⟩
  · dsimp only [ℓ, smul_eq_mul]
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have h1 : a * (u - 3 / 4) ≤ a * max (u - 3 / 4) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * (v - 3 / 4) ≤ b * max (v - 3 / 4) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hb
    have hlin : a * u + b * v - 3 / 4 = a * (u - 3 / 4) + b * (v - 3 / 4) := by
      calc a * u + b * v - 3 / 4 = a * u + b * v - (a + b) * (3 / 4) := by rw [hab, one_mul]
        _ = a * (u - 3 / 4) + b * (v - 3 / 4) := by ring
    linarith
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    rw [innerₗ_apply_apply, real_inner_comm, hx1]; dsimp only [ℓ, gSeq]
    rw [show max ((1 : ℝ) - 3 / 4) 0 = 1 / 4 by norm_num, RCLike.inner_apply, conj_trivial]
    exact (by linarith : (1 / 4 : ℝ) + (y - 1) * 1 ≤ y - 3 / 4).trans (le_max_left _ _)
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    rw [innerₗ_apply_apply, real_inner_comm, hx1, hx2]; dsimp only [ℓ, gSeq, zSeq,
      truncatedLinearLoss]
    rw [show max ((1 : ℝ) - 3 / 4) 0 = 1 / 4 by norm_num, RCLike.inner_apply, conj_trivial,
      RCLike.inner_apply, conj_trivial,
      show max ((1 / 4 : ℝ) + (1 / 2 - 1) * 1) 0 = 0 by norm_num]
    simp only [one_ne_zero, ↓reduceIte, mul_zero, add_zero]; exact le_max_right _ _
  · rw [hx1, hx2]; dsimp only [lam, ℓ, gSeq]; norm_num

private lemma quad1d_half_sq_mem_subdifferential {x g : ℝ} (hg : g = x - 1) :
    g ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun w : ℝ ↦ (((1 / 2 : ℝ) * (w - 1) ^ 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro w
  rw [innerₗ_apply_apply, real_inner_comm]; simp only [RCLike.inner_apply, conj_trivial]
  have hsq : 0 ≤ (w - x) ^ 2 := sq_nonneg _
  have hid : (1 / 2 : ℝ) * (w - 1) ^ 2 - ((1 / 2 : ℝ) * (x - 1) ^ 2 + (w - x) * g) =
      (1 / 2 : ℝ) * (w - x) ^ 2 := by rw [hg]; ring
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness on `E = ℝ`, `V = Set.univ`, unit
quadratic regularizers `\psi_t(x) = (1 / 2) x^2`, and quadratic loss `\ell_t(x) = (1 / 2)(x - 1)^2`
at `t = 0`, verifying all hypotheses of `giftrlHEReal_aProx_le` and
`cor_aprox_exact_repaired_of_isMinOn` together with strict surrogate improvement
`0 < giftrlDelta \psi Set.univ \ell zSeq gSeq 0`. -/
theorem aprox_concrete_witness :
    let lam : ℕ → ℝ := fun _ ↦ 1
    let ψ : ℕ → ℝ → ℝ := fun k ↦ quadRegularizer (lam k)
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 2 : ℝ) * (w - 1) ^ 2
    let x : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 2
    let zSeq : ℕ → ℝ := fun _ ↦ -1 / 2
    let gSeq : ℕ → ℝ := fun _ ↦ -1
    (∀ u, 0 ≤ ℓ 0 u) ∧
      (gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0)) ∧
      gSeq 0 ≠ 0 ∧
      IsMinOn (giftrlHEReal ψ Set.univ (fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k)) zSeq 0)
        Set.univ (zSeq 0) ∧
      giftrlHEReal ψ Set.univ ℓ zSeq 0 (zSeq 0) ≤ giftrlHEReal ψ Set.univ ℓ zSeq 0 (gSeq 0) ∧
      0 < giftrlDelta ψ Set.univ ℓ zSeq gSeq 0 ∧
      x 1 = (lam 0 / lam 1) • x 0 -
        min (1 / lam 1)
          (max (ℓ 0 (x 0) + (lam 0 / lam 1 - 1) * ⟪gSeq 0, x 0⟫_ℝ) 0 /
            ‖gSeq 0‖ ^ 2) • gSeq 0 := by
  intro lam ψ ℓ x zSeq gSeq
  have hℓ : ∀ u, 0 ≤ ℓ 0 u := fun u ↦ by dsimp only [ℓ]; positivity
  have hg : gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) :=
    quad1d_half_sq_mem_subdifferential (by norm_num [gSeq, x])
  have hg_ne : gSeq 0 ≠ 0 := by norm_num [gSeq]
  have hx0 : x 0 = (lam 0)⁻¹ • giftrlTheta zSeq 0 := by norm_num [lam, x]
  have hx1 : x 1 = (lam 1)⁻¹ • giftrlTheta zSeq 1 := by
    norm_num [giftrlTheta_succ, lam, x, zSeq]
  have hz_sub : zSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun w ↦ (truncatedLinearLoss (ℓ 0) (x 0) (gSeq 0) w : EReal)) (x 1) :=
    (aprox_trunc_subgradient_eq (by norm_num [lam]) rfl (hℓ (x 0)) hg_ne hx0 hx1
      (by norm_num [lam, ℓ, x, zSeq, gSeq])).2
  have hz_min : IsMinOn (giftrlHEReal ψ Set.univ
      (fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k)) zSeq 0) Set.univ (zSeq 0) :=
    (isMin_giftrlHEReal_iff_mem_subdifferential_next
      (ψ := ψ) (V := Set.univ) (ℓ := fun k ↦ truncatedLinearLoss (ℓ k) (x k) (gSeq k))
      Set.univ_nonempty
      (fenchelConjugate_restrictToSet_quadRegularizer_univ_ne_top (by norm_num [lam]))
      (Set.mem_univ _)
      ((isMinOn_giftrlObj_quadRegularizer_iff (by norm_num [lam] : 0 < lam 1) (x 1)).2 hx1)
      (hasGradientAt_restrictedConj_quadRegularizer_univ (by norm_num [lam] : 0 < lam 1)
        (giftrlTheta zSeq 0 - zSeq 0)).differentiableAt
      (convexOn_truncatedLinearLoss (ℓ 0) (x 0) (gSeq 0))
      (continuous_truncatedLinearLoss (ℓ 0) (x 0) (gSeq 0)).lowerSemicontinuous).2 hz_sub
  have hdelta : 0 < giftrlDelta ψ Set.univ ℓ zSeq gSeq 0 := by
    have h1 : restrictedConj (ψ 1) Set.univ (giftrlTheta zSeq 0 - gSeq 0) = 1 / 2 := by
      rw [restrictedConj_quadRegularizer_univ (by norm_num [lam])]; norm_num [giftrlTheta_zero, lam,
        gSeq]
    have h2 : restrictedConj (ψ 1) Set.univ (giftrlTheta zSeq 0 - zSeq 0) = 1 / 8 := by
      rw [restrictedConj_quadRegularizer_univ (by norm_num [lam])]; norm_num [giftrlTheta_zero, lam,
        zSeq]
    have h3 : lossConj (ℓ 0) (gSeq 0) = -1 / 2 := by
      rw [lossConj_eq_inner_sub_of_mem_subdifferential hg]
      simp only [RCLike.inner_apply, conj_trivial]; norm_num [ℓ, x, gSeq]
    have h4 : lossConj (ℓ 0) (zSeq 0) = -3 / 8 := by
      rw [lossConj_eq_inner_sub_of_mem_subdifferential
        (quad1d_half_sq_mem_subdifferential (by norm_num [zSeq, x] : zSeq 0 = x 1 - 1))]
      simp only [RCLike.inner_apply, conj_trivial]; norm_num [ℓ, x, zSeq]
    rw [giftrlDelta_def, giftrlH_def, giftrlH_def, h1, h2, h3, h4]; norm_num
  exact ⟨hℓ, hg, hg_ne, hz_min, giftrlHEReal_aProx_le hℓ hg hz_min, hdelta,
    cor_aprox_exact_repaired_of_isMinOn (by norm_num [lam]) (by norm_num [lam]) hg_ne hx0 hx1
      hz_min⟩

end Corollary62

end Papers.arxiv_2306_00201
end
