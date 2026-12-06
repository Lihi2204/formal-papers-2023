module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2309_11666.ErrorEstimate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Affine Normalization and Equivalence of Bregman Generators

This module formalizes under standard Lean axioms the affine normalization of scalar Bregman
generators, the five-way equivalence between affine equivalence, derivative affinity, second-
derivative proportionality, concavity-index equality, and vector Bregman divergence proportionality
for $K \ge 3$, together with the cost-scaling counterexample for Remark 4.3 of Morikuni,
Sakakibara, and Takatsu (`arXiv:2309.11666`).

## Main declarations

* `Papers.arxiv_2309_11666.existsUnique_normalized_affineGen`: existence and uniqueness of the
  normalized affine transformation $U_{l, \mu_0, \mu_1}$ with $U_{l, \mu_0, \mu_1}(0) =
  U_{l, \mu_0, \mu_1}(1) = 0$ and $U_{l, \mu_0, \mu_1}'(1) = 1$.
* `Papers.arxiv_2309_11666.IsC2PosGen`,
  `Papers.arxiv_2309_11666.tfae_affineGen_vecBregman`,
  `Papers.arxiv_2309_11666.eqOn_concavityIndex_iff_iteratedDeriv_two`, and
  `Papers.arxiv_2309_11666.tfae_affineGen_vecBregman_concavityIndex`: equivalence among `(C0)`,
  `(C1)`, `(C2)`, `(D)` ($K \ge 3$), and `(C)` for $C^2$ strictly convex generators whose
  concavity indices are finite outside a countable set (plus the $C^3$ corollary).
* `Papers.arxiv_2309_11666.regPlan_smul_cost_inv_ne`: counterexample satisfying all standing
  assumptions showing $\Pi^U(C, x, y, \varepsilon) \neq \Pi^U(\lambda C, x, y,
  \lambda^{-1} \varepsilon)$.

## Source correspondence

* Section 4, Subsection 4.1 (Normalization, `main.tex` lines 908–1014): normalization, equivalence
  of `(C0)`–`(D)` and `(C)` (see also `ConcavityIndexCounterexample.lean` for the Subsection 4.1
  `a.e.` finiteness counterexample).
* Section 4, Remark 4.3 (`main.tex` lines 1091–1098): cost-scaling trade-off counterexample.

## Formalization notes

* Subsection 4.1 (`arXiv:2309.11666`, `main.tex` lines 1011–1013) asserts that for
  $U, W \in C([0, 1]) \cap C^1((0, 1]) \cap C^2((0, 1))$ with $U'', W'' > 0$ on $(0, 1)$, if
  $q_U, q_W$ are finite almost everywhere on $(0, 1)$, then $q_U = q_W$ on $(0, 1)$ implies
  $W'' = \lambda U''$ for some $\lambda > 0$. This `a.e.` finiteness hypothesis is insufficient
  for $C^2$ generators (see `exists_isC2PosGen_eqOn_concavityIndex_ae_finite_not_iteratedDeriv_two`
  in `ConcavityIndexCounterexample.lean`). When $q_U, q_W$ are finite outside a countable set on
  $(0, 1)$, `(C)` implies `(C2)` for $C^2$ generators (`eqOn_concavityIndex_iff_iteratedDeriv_two`).
* Section 4, Remark 4.3 (`arXiv:2309.11666`, `main.tex` lines 1091–1098) writes
  $\Pi^U(C, x, y, \varepsilon) = \Pi^U(\lambda C, x, y, \lambda^{-1} \varepsilon)$ for
  $\lambda > 0$. The actual covariance identity is
  $\Pi^U(\lambda C, x, y, \lambda \varepsilon) = \Pi^U(C, x, y, \varepsilon)$
  (`regPlan_smul_cost`), whereas the inverse-scaled parameter $\lambda^{-1} \varepsilon$ fails on
  the 2-by-2 uniform marginal problem with cost matrix $C = I_2$ for every regular generator
  (`regPlan_smul_cost_inv_ne`).
-/

public section

open Filter Function Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2309_11666

/-! ### 1. Affine Normalization -/

/-- For any scalar Bregman generator $U$ on $[0, 1]$, we have $U'(1) - (U(1) - U(0)) > 0$, and
there exists a unique triple $(l, \mu_0, \mu_1)$ with $l > 0$ such that `affineGen U l μ₀ μ₁`
vanishes at $0$ and $1$ and has unit derivative at $1$. -/
theorem existsUnique_normalized_affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    0 < unitDeriv U 1 - (U 1 - U 0) ∧
      ∃! p : ℝ × ℝ × ℝ, 0 < p.1 ∧
        affineGen U p.1 p.2.1 p.2.2 0 = 0 ∧
        affineGen U p.1 p.2.1 p.2.2 1 = 0 ∧
        unitDeriv (affineGen U p.1 p.2.1 p.2.2) 1 = 1 := by
  have hd_pos : 0 < unitDeriv U 1 - (U 1 - U 0) := by
    have hlt := hU.sub_lt_mul_unitDeriv ⟨le_rfl, zero_le_one⟩ ⟨zero_lt_one, le_rfl⟩ zero_ne_one
    linarith
  refine ⟨hd_pos, ?_⟩
  let d := unitDeriv U 1 - (U 1 - U 0)
  let l₀ := d⁻¹
  let μ₀ := -(l₀ * U 0)
  let μ₁ := l₀ * (U 0 - U 1)
  have hl₀_pos : 0 < l₀ := inv_pos.mpr hd_pos
  have h1 : affineGen U l₀ μ₀ μ₁ 0 = 0 := by simp [affineGen_def, μ₀]
  have h2 : affineGen U l₀ μ₀ μ₁ 1 = 0 := by simp only [affineGen_def, mul_one, μ₀, μ₁]; ring
  have h3 : unitDeriv (affineGen U l₀ μ₀ μ₁) 1 = 1 := by
    rw [unitDeriv_affineGen hU.2.2 l₀ μ₀ μ₁ ⟨zero_lt_one, le_rfl⟩]
    dsimp only [l₀, μ₁, d]
    field_simp [hd_pos.ne']
    ring
  refine ⟨(l₀, μ₀, μ₁), ⟨hl₀_pos, h1, h2, h3⟩, ?_⟩
  rintro ⟨l, a, b⟩ ⟨hl, ha, hb, hc⟩
  have ha' : l * U 0 + a = 0 := by simpa [affineGen_def] using ha
  have hb' : l * U 1 + b + a = 0 := by simpa [affineGen_def] using hb
  rw [unitDeriv_affineGen hU.2.2 l a b ⟨zero_lt_one, le_rfl⟩] at hc
  have hl_d : l * d = 1 := by dsimp only [d]; linarith
  have hl_eq : l = l₀ := by dsimp only [l₀]; exact eq_inv_of_mul_eq_one_left hl_d
  have ha_eq : a = μ₀ := by dsimp only [μ₀]; rw [← hl_eq]; linarith
  have hb_eq : b = μ₁ := by dsimp only [μ₁]; rw [← hl_eq]; linarith
  exact Prod.ext hl_eq (Prod.ext ha_eq hb_eq)

/-! ### 2. $C^2$ Strictly Convex Generators and Four-Way Equivalence `(C0)`–`(D)` -/

/-- A $C^2$ strictly convex generator on $[0, 1]$: continuous on $[0, 1]$, continuously
differentiable on $(0, 1]$, twice continuously differentiable on $(0, 1)$, and strictly positive
second derivative on $(0, 1)$. -/
@[expose] def IsC2PosGen (U : ℝ → ℝ) : Prop :=
  ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
    ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r

/-- Definitional equality for `IsC2PosGen`. -/
theorem isC2PosGen_def (U : ℝ → ℝ) :
    IsC2PosGen U =
      (ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r) := rfl

/-- Logical characterization of `IsC2PosGen`. -/
@[grind =]
theorem isC2PosGen_iff {U : ℝ → ℝ} :
    IsC2PosGen U ↔
      ContinuousOn U (Icc 0 1) ∧ ContDiffOn ℝ 1 U (Ioc 0 1) ∧ ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r := Iff.rfl

/-- Every `IsC2PosGen` function is a `IsBregmanGen`. -/
theorem IsC2PosGen.isBregmanGen {U : ℝ → ℝ} (hU : IsC2PosGen U) : IsBregmanGen U :=
  ⟨hU.1, strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hU.1
    (by rw [interior_Icc, ← iteratedDeriv_eq_iterate]; exact hU.2.2.2), hU.2.1⟩

/-- Every `IsRegularBregmanGen` function satisfies `IsC2PosGen`. -/
theorem IsRegularBregmanGen.isC2PosGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    IsC2PosGen U :=
  ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1⟩

private lemma hasDerivAt_iteratedDeriv_Ioo_ne {U : ℝ → ℝ} {n m : ℕ}
    (hU : ContDiffOn ℝ n U (Ioo 0 1)) (hmn : m < n) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (iteratedDeriv m U) (iteratedDeriv (m + 1) U r) r := by
  have hd_at := (hU.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hmn)
    isOpen_Ioo.uniqueDiffOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
  rw [iteratedDeriv_succ]
  exact (hd_at.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hr)
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm)).hasDerivAt

private lemma hasDerivAt_self_Ioo_ne {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt U (deriv U r) r := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_Ioo_ne (n := 2) (m := 0) hU (by omega) hr

private lemma hasDerivAt_deriv_Ioo_ne {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt (deriv U) (iteratedDeriv 2 U r) r := by
  simpa [iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_Ioo_ne (n := 2) (m := 1) hU (by omega) hr

/-- For continuous functions on $[0, 1]$, agreement with an affine transform of $U$ on $(0, 1)$
is equivalent to agreement on $[0, 1]$. -/
theorem eqOn_affineGen_Ioo_iff_Icc {U W : ℝ → ℝ} (hU : ContinuousOn U (Icc 0 1))
    (hW : ContinuousOn W (Icc 0 1)) (l μ₀ μ₁ : ℝ) :
    EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1) ↔ EqOn W (affineGen U l μ₀ μ₁) (Icc 0 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono Ioo_subset_Icc_self⟩
  have hG : ContinuousOn (affineGen U l μ₀ μ₁) (Icc 0 1) :=
    ((continuousOn_const.mul hU).add (continuousOn_const.mul continuousOn_id)).add
      continuousOn_const
  have hsub : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
  have hcl : IsClosed {x ∈ Icc (0 : ℝ) 1 | W x = affineGen U l μ₀ μ₁ x} :=
    (hW.prodMk hG).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_eq continuous_fst continuous_snd)
  have hinc : Ioo (0 : ℝ) 1 ⊆ {x ∈ Icc (0 : ℝ) 1 | W x = affineGen U l μ₀ μ₁ x} :=
    fun x hx ↦ ⟨Ioo_subset_Icc_self hx, h hx⟩
  exact fun x hx ↦ (hcl.closure_subset_iff.mpr hinc (hsub hx)).2

private lemma eqOn_deriv_affineGen_of_eqOn {U W : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1))
    (l μ₀ μ₁ : ℝ) (h : EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) :
    EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1) := by
  intro r hr
  have hev : W =ᶠ[𝓝 r] affineGen U l μ₀ μ₁ :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun x hx ↦ h hx
  rw [hev.deriv_eq]
  have hd : HasDerivAt (affineGen U l μ₀ μ₁) (l * deriv U r + μ₁) r := by
    have h1 := (hasDerivAt_self_Ioo_ne hU hr).const_mul l
    have h2 : HasDerivAt (fun x ↦ μ₁ * x + μ₀) μ₁ r := by
      simpa using ((hasDerivAt_id r).const_mul μ₁).add_const μ₀
    exact (h1.fun_add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [affineGen_def, add_assoc])
  exact hd.deriv

private lemma eqOn_iteratedDeriv_two_of_eqOn_deriv {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (l μ₁ : ℝ)
    (h : EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) :
    EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  intro r hr
  have hev : deriv W =ᶠ[𝓝 r] fun x ↦ l * deriv U x + μ₁ :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun x hx ↦ h hx
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  simpa using (((hasDerivAt_deriv_Ioo_ne hU hr).const_mul l).add_const μ₁).deriv

private lemma exists_const_deriv_of_eqOn_iteratedDeriv_two {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (hW : ContDiffOn ℝ 2 W (Ioo 0 1)) (l : ℝ)
    (h : EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :
    ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1) := by
  have hd : DifferentiableOn ℝ (fun r ↦ deriv W r - l * deriv U r) (Ioo 0 1) := fun r hr ↦
    ((hasDerivAt_deriv_Ioo_ne hW hr).fun_sub
      ((hasDerivAt_deriv_Ioo_ne hU hr).const_mul l)).differentiableAt.differentiableWithinAt
  have hd0 : (Ioo (0 : ℝ) 1).EqOn (deriv fun r ↦ deriv W r - l * deriv U r) 0 := fun r hr ↦ by
    have hdr := (hasDerivAt_deriv_Ioo_ne hW hr).fun_sub
      ((hasDerivAt_deriv_Ioo_ne hU hr).const_mul l)
    rw [hdr.deriv, Pi.zero_apply, h hr, sub_self]
  obtain ⟨μ₁, hμ₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
    hd hd0
  refine ⟨μ₁, fun r hr ↦ ?_⟩
  linarith [hμ₁ r hr]

private lemma exists_const_affine_of_eqOn_deriv {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (hW : ContDiffOn ℝ 2 W (Ioo 0 1)) (l μ₁ : ℝ)
    (h : EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) :
    ∃ μ₀ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1) := by
  have hd : DifferentiableOn ℝ (fun r ↦ W r - (l * U r + μ₁ * r)) (Ioo 0 1) := fun r hr ↦ by
    have h2 : HasDerivAt (fun x ↦ μ₁ * x) μ₁ r := by simpa using (hasDerivAt_id r).const_mul μ₁
    exact ((hasDerivAt_self_Ioo_ne hW hr).fun_sub
      (((hasDerivAt_self_Ioo_ne hU hr).const_mul l).fun_add
        h2)).differentiableAt.differentiableWithinAt
  have hd0 : (Ioo (0 : ℝ) 1).EqOn (deriv fun r ↦ W r - (l * U r + μ₁ * r)) 0 := fun r hr ↦ by
    have h2 : HasDerivAt (fun x ↦ μ₁ * x) μ₁ r := by simpa using (hasDerivAt_id r).const_mul μ₁
    have hdr := (hasDerivAt_self_Ioo_ne hW hr).fun_sub
      (((hasDerivAt_self_Ioo_ne hU hr).const_mul l).fun_add h2)
    rw [hdr.deriv, Pi.zero_apply, h hr]
    ring
  obtain ⟨μ₀, hμ₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
    hd hd0
  refine ⟨μ₀, fun r hr ↦ ?_⟩
  simp only [affineGen_def]
  linarith [hμ₀ r hr]

private lemma vecBregman_affineGen_of_eqOn {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {l : ℝ} (hl : 0 < l) (μ₀ μ₁ : ℝ) (h : EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) :
    ∀ {K : ℕ}, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
      vecBregman W z w = ENNReal.ofReal l * vecBregman U z w := by
  have hIcc : EqOn W (affineGen U l μ₀ μ₁) (Icc 0 1) :=
    (eqOn_affineGen_Ioo_iff_Icc hU.1 hW.1 l μ₀ μ₁).mp h
  have hB := hU.isBregmanGen
  have hG := hB.affineGen hl μ₀ μ₁
  have hW_eq : ∀ {r r₀ : ℝ}, r ∈ Icc 0 1 → r₀ ∈ Icc 0 1 →
      scalarBregman W r r₀ = scalarBregman (affineGen U l μ₀ μ₁) r r₀ := by
    intro r r₀ hr hr₀
    have hd_eq : ∀ s ∈ Ioc (0 : ℝ) 1, unitDeriv W s = unitDeriv (affineGen U l μ₀ μ₁) s :=
      fun s hs ↦ derivWithin_congr (fun _ ht ↦ hIcc (Ioc_subset_Icc_self ht))
        (hIcc (Ioc_subset_Icc_self hs))
    by_cases hr₀_pos : 0 < r₀
    · rw [scalarBregman_of_pos hr₀_pos, scalarBregman_of_pos hr₀_pos]
      congr 1
      simp only [scalarBregmanReal_def]
      rw [hIcc hr, hIcc hr₀, hd_eq r₀ ⟨hr₀_pos, hr₀.2⟩]
    · have hev : unitDeriv W =ᶠ[𝓝[>] 0] unitDeriv (affineGen U l μ₀ μ₁) :=
        Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun s hs ↦ hd_eq s hs
      have hbot_iff : unitDerivZero W = ⊥ ↔ unitDerivZero (affineGen U l μ₀ μ₁) = ⊥ := by
        rw [unitDerivZero_eq_bot_iff hW.isBregmanGen, unitDerivZero_eq_bot_iff hG,
          tendsto_congr' hev]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [scalarBregman_def, hr₀_pos]
      · by_cases hbot : unitDerivZero (affineGen U l μ₀ μ₁) = ⊥
        · simp [scalarBregman_def, hr₀_pos, hr0, hbot, hbot_iff.mpr hbot]
        · have hbotW : unitDerivZero W ≠ ⊥ := mt hbot_iff.mp hbot
          have hlimW := (tendsto_congr' hev).mpr (by
            have ht := tendsto_unitDeriv_nhdsGT_zero hG
            rw [← EReal.coe_toReal (unitDerivZero_lt_top _).ne hbot] at ht
            exact EReal.tendsto_coe.mp ht)
          have hlimW0 : Tendsto (unitDeriv W) (𝓝[>] 0) (𝓝 (unitDerivZero W).toReal) := by
            have ht := tendsto_unitDeriv_nhdsGT_zero hW.isBregmanGen
            rw [← EReal.coe_toReal (unitDerivZero_lt_top _).ne hbotW] at ht
            exact EReal.tendsto_coe.mp ht
          have htoReal := tendsto_nhds_unique hlimW0 hlimW
          simp only [scalarBregman_def, hr₀_pos, ↓reduceIte, hr0, hbot, hbotW]
          congr 1
          rw [hIcc hr, hIcc ⟨le_rfl, zero_le_one⟩, htoReal]
  intro K z hz w hw
  simp only [vecBregman_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hW_eq (mem_Icc_of_mem_probSimplex hz k) (mem_Icc_of_mem_probSimplex hw k)]
  exact scalarBregman_affineGen hB hl μ₀ μ₁ (z k) (mem_Icc_of_mem_probSimplex hw k)

private lemma sum_fin_two_add_const {K : ℕ} (hK : 2 ≤ K) (f : Fin K → ℝ) (c : ℝ)
    (hc : ∀ k : Fin K, k.1 ≠ 0 → k.1 ≠ 1 → f k = c) :
    ∑ k : Fin K, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ((K : ℝ) - 2) * c := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let k₁ : Fin K := ⟨1, by omega⟩
  have hne : k₀ ≠ k₁ := Fin.ext_iff.not.mpr (by simp)
  have hk₁_mem : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩
  have hcard : ((Finset.univ.erase k₀).erase k₁).card = K - 2 := by
    rw [Finset.card_erase_of_mem hk₁_mem, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcast : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
    rw [Nat.cast_sub hK, Nat.cast_ofNat]
  have hcongr : ∑ k ∈ (Finset.univ.erase k₀).erase k₁, f k =
      ∑ _ ∈ (Finset.univ.erase k₀).erase k₁, c := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k ≠ k₁ := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact hc k (fun h ↦ hk0 (Fin.ext h)) (fun h ↦ hk1 (Fin.ext h))
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ f hk₁_mem, hcongr, Finset.sum_const, hcard, nsmul_eq_mul, hcast]
  ring

private noncomputable def zStarVec (K : ℕ) : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹

private lemma zStarVec_mem {K : ℕ} (hK : 0 < K) : zStarVec K ∈ probSimplex K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact ⟨fun _ ↦ inv_nonneg.mpr hKpos.le, by simp [zStarVec, hKpos.ne']⟩

private noncomputable def zParamVec (K : ℕ) (r : ℝ) (k : Fin K) : ℝ :=
  if k.1 = 0 then r else if k.1 = 1 then 1 - r else 0

private lemma zParamVec_mem {K : ℕ} (hK : 2 ≤ K) {r : ℝ} (hr : r ∈ Icc 0 1) :
    zParamVec K r ∈ probSimplex K := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp only [zParamVec]; split_ifs <;> linarith [hr.1, hr.2]
  · rw [sum_fin_two_add_const hK (zParamVec K r) 0 fun k h0 h1 ↦ by simp [zParamVec, h0, h1]]
    simp [zParamVec]

private noncomputable def zTwoVec (K : ℕ) (r s : ℝ) (k : Fin K) : ℝ :=
  if k.1 = 0 then 1 - (r + s)
  else if k.1 = 1 then r
  else ((K : ℝ) - 2)⁻¹ * s

private lemma zTwoVec_mem {K : ℕ} (hK : 3 ≤ K) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r + s < 1) : zTwoVec K r s ∈ probSimplex K := by
  have hKm2 : (0 : ℝ) < (K : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < K))
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp only [zTwoVec]; split_ifs
    · linarith
    · exact hr.le
    · exact mul_nonneg (inv_nonneg.mpr hKm2.le) hs.le
  · rw [sum_fin_two_add_const (by omega) (zTwoVec K r s) (((K : ℝ) - 2)⁻¹ * s)
      fun k h0 h1 ↦ by simp [zTwoVec, h0, h1]]
    simp only [zTwoVec, ↓reduceIte, Nat.one_ne_zero]
    field_simp [hKm2.ne']
    ring

private lemma vecBregman_zParam_eq_ofReal {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ} (hK : 2 ≤ K)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    vecBregman V (zParamVec K r) (zStarVec K) =
      ENNReal.ofReal (vecBregmanReal V (zParamVec K r) (zStarVec K)) :=
  vecBregman_eq_ofReal_vecBregmanReal hV.isBregmanGen
    (fun k ↦ mem_Icc_of_mem_probSimplex (zParamVec_mem hK hr) k)
    (fun k ↦ mem_Icc_of_mem_probSimplex (zStarVec_mem (by omega)) k)
    (fun _ hk0 ↦ absurd hk0 (inv_pos.mpr (Nat.cast_pos.mpr (by omega))).ne')

private lemma vecBregman_zTwo_eq_ofReal {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ} (hK : 3 ≤ K)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    vecBregman V (zParamVec K 1) (zTwoVec K r s) =
      ENNReal.ofReal (vecBregmanReal V (zParamVec K 1) (zTwoVec K r s)) := by
  have hz1 : zParamVec K 1 ∈ probSimplex K := zParamVec_mem (by omega) ⟨zero_le_one, le_rfl⟩
  have hz2 : zTwoVec K r s ∈ probSimplex K := zTwoVec_mem hK hr hs hrs
  refine vecBregman_eq_ofReal_vecBregmanReal hV.isBregmanGen
    (fun k ↦ mem_Icc_of_mem_probSimplex hz1 k) (fun k ↦ mem_Icc_of_mem_probSimplex hz2 k)
    fun k hk0 ↦ ?_
  exfalso
  have hKm2 : (0 : ℝ) < (K : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < K))
  dsimp only [zTwoVec] at hk0
  split_ifs at hk0 <;> [linarith; linarith; exact (mul_pos (inv_pos.mpr hKm2) hs).ne' hk0]

private lemma vecBregmanReal_zParam_eq {V : ℝ → ℝ} {K : ℕ} (hK : 2 ≤ K) (r : ℝ) :
    vecBregmanReal V (zParamVec K r) (zStarVec K) =
      V r + V (1 - r) + ((K : ℝ) - 2) * V 0 - (K : ℝ) * V (K : ℝ)⁻¹ -
        (1 - (K : ℝ) * (K : ℝ)⁻¹) * unitDeriv V (K : ℝ)⁻¹ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hstar_ne : (K : ℝ)⁻¹ ≠ 0 := (inv_pos.mpr hKpos).ne'
  rw [vecBregmanReal_def,
    sum_fin_two_add_const hK _ (scalarBregmanReal V 0 (K : ℝ)⁻¹) fun k h0 h1 ↦ by
      simp [zParamVec, zStarVec, hstar_ne, h0, h1]]
  simp [zParamVec, zStarVec, hstar_ne, scalarBregmanReal_def]
  ring

private lemma vecBregmanReal_zTwo_eq {V : ℝ → ℝ} {K : ℕ} (hK : 3 ≤ K) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    vecBregmanReal V (zParamVec K 1) (zTwoVec K r s) =
      scalarBregmanReal V 1 (1 - (r + s)) + scalarBregmanReal V 0 r +
        ((K : ℝ) - 2) * scalarBregmanReal V 0 (((K : ℝ) - 2)⁻¹ * s) := by
  have hKm2 : (0 : ℝ) < (K : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < K))
  have hk_ne : ((K : ℝ) - 2)⁻¹ * s ≠ 0 := (mul_pos (inv_pos.mpr hKm2) hs).ne'
  rw [vecBregmanReal_def,
    sum_fin_two_add_const (by omega) _ (scalarBregmanReal V 0 (((K : ℝ) - 2)⁻¹ * s))
      fun k h0 h1 ↦ by simp [zTwoVec, zParamVec, h0, h1, hk_ne]]
  simp [zTwoVec, zParamVec, show 1 - (r + s) ≠ 0 by linarith, hr.ne']

private lemma hasDerivAt_vecBregmanReal_zParam {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ}
    (hK : 2 ≤ K) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ vecBregmanReal V (zParamVec K t) (zStarVec K))
      (deriv V r - deriv V (1 - r)) r := by
  have heq : (fun t ↦ vecBregmanReal V (zParamVec K t) (zStarVec K)) =
      fun t ↦ V t + V (1 - t) + (((K : ℝ) - 2) * V 0 - (K : ℝ) * V (K : ℝ)⁻¹ -
        (1 - (K : ℝ) * (K : ℝ)⁻¹) * unitDeriv V (K : ℝ)⁻¹) := by
    ext t; rw [vecBregmanReal_zParam_eq hK t]; ring
  rw [heq]
  have h1r : 1 - r ∈ Ioo 0 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hd1 := hasDerivAt_self_Ioo_ne hV.2.2.1 hr
  have hd2 : HasDerivAt (fun t ↦ V (1 - t)) (-deriv V (1 - r)) r := by
    have hcomp := (hasDerivAt_self_Ioo_ne hV.2.2.1 h1r).comp r
      (by simpa using (hasDerivAt_id r).const_sub 1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r)
    simpa [Function.comp_def] using hcomp
  convert (hd1.fun_add hd2).add_const _ using 1

private lemma hasDerivAt_scalarBregmanReal_one_sub {V : ℝ → ℝ} (hV : IsC2PosGen V) (s : ℝ)
    {r : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    HasDerivAt (fun t ↦ scalarBregmanReal V 1 (1 - (t + s)))
      ((r + s) * iteratedDeriv 2 V (1 - (r + s))) r := by
  have h1rs : 1 - (r + s) ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hev : (fun t ↦ V 1 - V (1 - (t + s)) - (t + s) * deriv V (1 - (t + s))) =ᶠ[𝓝 r]
      fun t ↦ scalarBregmanReal V 1 (1 - (t + s)) := by
    have hopen : IsOpen {t : ℝ | 1 - (t + s) ∈ Ioo 0 1} :=
      isOpen_Ioo.preimage (continuous_const.sub (continuous_id.add continuous_const))
    filter_upwards [hopen.mem_nhds h1rs] with t ht
    simp only [scalarBregmanReal_def]
    rw [unitDeriv_eq_deriv_of_mem_Ioo ht]
    ring_nf
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - (t + s)) (-1) r := by
    simpa using ((hasDerivAt_id r).add_const s).const_sub 1
  have hV_comp : HasDerivAt (fun t ↦ V (1 - (t + s))) (-deriv V (1 - (r + s))) r := by
    simpa [Function.comp_def] using (hasDerivAt_self_Ioo_ne hV.2.2.1 h1rs).comp r hsub
  have hdV_comp : HasDerivAt (fun t ↦ deriv V (1 - (t + s)))
      (-iteratedDeriv 2 V (1 - (r + s))) r := by
    simpa [Function.comp_def] using (hasDerivAt_deriv_Ioo_ne hV.2.2.1 h1rs).comp r hsub
  have hprod := ((hasDerivAt_id r).add_const s).fun_mul hdV_comp
  have htot := (((hasDerivAt_const r (V 1)).fun_sub hV_comp).fun_sub hprod).congr_of_eventuallyEq
    hev.symm
  convert htot using 1
  dsimp only [id]
  ring

private lemma hasDerivAt_scalarBregmanReal_zero_right {V : ℝ → ℝ} (hV : IsC2PosGen V)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ scalarBregmanReal V 0 t) (r * iteratedDeriv 2 V r) r := by
  have hev : (fun t ↦ V 0 - V t + t * deriv V t) =ᶠ[𝓝 r]
      fun t ↦ scalarBregmanReal V 0 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    simp only [scalarBregmanReal_def, unitDeriv_eq_deriv_of_mem_Ioo ht]; ring
  have h1 := (hasDerivAt_const r (V 0)).fun_sub (hasDerivAt_self_Ioo_ne hV.2.2.1 hr)
  have h2 := (hasDerivAt_id r).fun_mul (hasDerivAt_deriv_Ioo_ne hV.2.2.1 hr)
  have htot := (h1.fun_add h2).congr_of_eventuallyEq hev.symm
  convert htot using 1
  dsimp only [id]
  ring

private lemma hasDerivAt_vecBregmanReal_zTwo {V : ℝ → ℝ} (hV : IsC2PosGen V) {K : ℕ}
    (hK : 3 ≤ K) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s < 1) :
    HasDerivAt (fun t ↦ vecBregmanReal V (zParamVec K 1) (zTwoVec K t s))
      ((r + s) * iteratedDeriv 2 V (1 - (r + s)) + r * iteratedDeriv 2 V r) r := by
  have hopen : IsOpen {t : ℝ | 0 < t ∧ t + s < 1} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (continuous_id.add continuous_const) continuous_const)
  have hev : (fun t ↦ scalarBregmanReal V 1 (1 - (t + s)) + scalarBregmanReal V 0 t +
        ((K : ℝ) - 2) * scalarBregmanReal V 0 (((K : ℝ) - 2)⁻¹ * s)) =ᶠ[𝓝 r]
      fun t ↦ vecBregmanReal V (zParamVec K 1) (zTwoVec K t s) :=
    Eventually.mono (hopen.mem_nhds ⟨hr, hrs⟩) fun t ht ↦
      (vecBregmanReal_zTwo_eq hK ht.1 hs ht.2).symm
  have hd1 := hasDerivAt_scalarBregmanReal_one_sub hV s hr hs hrs
  have hd2 := hasDerivAt_scalarBregmanReal_zero_right hV ⟨hr, by linarith⟩
  simpa using ((hd1.fun_add hd2).add_const _).congr_of_eventuallyEq hev.symm

private lemma vecBregmanReal_nonneg_of_mem_Icc {V : ℝ → ℝ} (hV : IsBregmanGen V) {K : ℕ}
    {z w : Fin K → ℝ} (hz : z ∈ probSimplex K) (hw : w ∈ probSimplex K) :
    0 ≤ vecBregmanReal V z w :=
  Finset.sum_nonneg fun k _ ↦ by
    split_ifs with hwk
    · exact le_rfl
    · exact scalarBregmanReal_nonneg hV (mem_Icc_of_mem_probSimplex hz k)
        ⟨(mem_Icc_of_mem_probSimplex hw k).1.lt_of_ne (Ne.symm hwk),
          (mem_Icc_of_mem_probSimplex hw k).2⟩

/-- For $C^2$ strictly convex generators on $[0, 1]$ and $K \ge 3$, vector Bregman divergence
proportionality $D_W = l D_U$ with a fixed constant $l > 0$ implies second-derivative
proportionality $W'' = l U''$ with the same constant $l$ on $(0, 1)$. -/
theorem eqOn_iteratedDeriv_two_of_vecBregman_eq_mul {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) {K : ℕ} (hK : 3 ≤ K) {l : ℝ} (hl : 0 < l)
    (hD : ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
      vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :
    EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  have hzParam_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      vecBregmanReal W (zParamVec K r) (zStarVec K) =
        l * vecBregmanReal U (zParamVec K r) (zStarVec K) := fun r hr ↦ by
    have hr_Icc : r ∈ Icc 0 1 := Ioo_subset_Icc_self hr
    have h1 := hD (zParamVec K r) (zParamVec_mem (by omega) hr_Icc) (zStarVec K)
      (zStarVec_mem (by omega))
    rw [vecBregman_zParam_eq_ofReal hW (by omega) hr_Icc,
      vecBregman_zParam_eq_ofReal hU (by omega) hr_Icc, ← ENNReal.ofReal_mul hl.le] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (vecBregmanReal_nonneg_of_mem_Icc hW.isBregmanGen (zParamVec_mem (by omega) hr_Icc)
        (zStarVec_mem (by omega)))
      (mul_nonneg hl.le (vecBregmanReal_nonneg_of_mem_Icc hU.isBregmanGen
        (zParamVec_mem (by omega) hr_Icc) (zStarVec_mem (by omega))))).mp h1
  have hdiff1 : ∀ r ∈ Ioo (0 : ℝ) 1,
      deriv W r - deriv W (1 - r) = l * (deriv U r - deriv U (1 - r)) := fun r hr ↦ by
    have hev : (fun t ↦ vecBregmanReal W (zParamVec K t) (zStarVec K)) =ᶠ[𝓝 r]
        fun t ↦ l * vecBregmanReal U (zParamVec K t) (zStarVec K) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ hzParam_eq t ht
    have hW1 := (hasDerivAt_vecBregmanReal_zParam hW (by omega : 2 ≤ K) hr).congr_of_eventuallyEq
      hev.symm
    have hU1 := (hasDerivAt_vecBregmanReal_zParam hU (by omega : 2 ≤ K) hr).const_mul l
    exact (hU1.unique hW1).symm
  have hsymm : ∀ r ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 2 W r - l * iteratedDeriv 2 U r =
        -(iteratedDeriv 2 W (1 - r) - l * iteratedDeriv 2 U (1 - r)) := fun r hr ↦ by
    have hev : (fun t ↦ deriv W t - deriv W (1 - t)) =ᶠ[𝓝 r]
        fun t ↦ l * (deriv U t - deriv U (1 - t)) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ hdiff1 t ht
    have h1r : 1 - r ∈ Ioo 0 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 1
    have hdW_comp : HasDerivAt (fun t ↦ deriv W (1 - t)) (-iteratedDeriv 2 W (1 - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_deriv_Ioo_ne hW.2.2.1 h1r).comp r hd_sub
    have hdU_comp : HasDerivAt (fun t ↦ deriv U (1 - t)) (-iteratedDeriv 2 U (1 - r)) r := by
      simpa [Function.comp_def] using (hasDerivAt_deriv_Ioo_ne hU.2.2.1 h1r).comp r hd_sub
    have hW2 := (hasDerivAt_deriv_Ioo_ne hW.2.2.1 hr).fun_sub hdW_comp
    have hU2 := ((hasDerivAt_deriv_Ioo_ne hU.2.2.1 hr).fun_sub hdU_comp).const_mul l
    have heq := (hU2.unique (hW2.congr_of_eventuallyEq hev.symm)).symm
    linarith
  have hzTwo_eq : ∀ {r s : ℝ}, 0 < r → 0 < s → r + s < 1 →
      vecBregmanReal W (zParamVec K 1) (zTwoVec K r s) =
        l * vecBregmanReal U (zParamVec K 1) (zTwoVec K r s) := by
    intro r s hr hs hrs
    have hz1 := zParamVec_mem (by omega : 2 ≤ K) ⟨zero_le_one, le_rfl⟩
    have hz2 := zTwoVec_mem hK hr hs hrs
    have h1 := hD (zParamVec K 1) hz1 (zTwoVec K r s) hz2
    rw [vecBregman_zTwo_eq_ofReal hW hK hr hs hrs,
      vecBregman_zTwo_eq_ofReal hU hK hr hs hrs, ← ENNReal.ofReal_mul hl.le] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (vecBregmanReal_nonneg_of_mem_Icc hW.isBregmanGen hz1 hz2)
      (mul_nonneg hl.le (vecBregmanReal_nonneg_of_mem_Icc hU.isBregmanGen hz1 hz2))).mp h1
  have htwo_deriv : ∀ {r s : ℝ}, 0 < r → 0 < s → r + s < 1 →
      (r + s) * iteratedDeriv 2 W (1 - (r + s)) + r * iteratedDeriv 2 W r =
        l * ((r + s) * iteratedDeriv 2 U (1 - (r + s)) + r * iteratedDeriv 2 U r) := by
    intro r s hr hs hrs
    have hopen : IsOpen {t : ℝ | 0 < t ∧ t + s < 1} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt (continuous_id.add continuous_const) continuous_const)
    have hev : (fun t ↦ vecBregmanReal W (zParamVec K 1) (zTwoVec K t s)) =ᶠ[𝓝 r]
        fun t ↦ l * vecBregmanReal U (zParamVec K 1) (zTwoVec K t s) :=
      Eventually.mono (hopen.mem_nhds ⟨hr, hrs⟩) fun t ht ↦ hzTwo_eq ht.1 hs ht.2
    have hW2 := (hasDerivAt_vecBregmanReal_zTwo hW hK hr hs hrs).congr_of_eventuallyEq hev.symm
    have hU2 := (hasDerivAt_vecBregmanReal_zTwo hU hK hr hs hrs).const_mul l
    exact (hU2.unique hW2).symm
  have hhalf : iteratedDeriv 2 W (1 / 2) - l * iteratedDeriv 2 U (1 / 2) = 0 := by
    have h1 := hsymm (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at h1; linarith
  have hlower : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      iteratedDeriv 2 W (1 / 2 - s) - l * iteratedDeriv 2 U (1 / 2 - s) = 0 := by
    intro s hs
    have h2 := htwo_deriv (by norm_num : (0 : ℝ) < 1 / 2) hs.1 (by linarith [hs.2])
    have hrel : (1 / 2 + s) *
        (iteratedDeriv 2 W (1 - (1 / 2 + s)) - l * iteratedDeriv 2 U (1 - (1 / 2 + s))) =
        -(1 / 2 * (iteratedDeriv 2 W (1 / 2) - l * iteratedDeriv 2 U (1 / 2))) := by linarith
    rw [hhalf, mul_zero, neg_zero, mul_eq_zero] at hrel
    rcases hrel with hzero | hdiff
    · linarith [hs.1]
    · rwa [show 1 - (1 / 2 + s) = 1 / 2 - s by ring] at hdiff
  intro r hr
  rcases lt_trichotomy r (1 / 2) with hlt | rfl | hgt
  · have h0 := hlower (1 / 2 - r) ⟨by linarith, by linarith [hr.1]⟩
    rw [show 1 / 2 - (1 / 2 - r) = r by ring] at h0; linarith
  · linarith
  · have h0 := hlower (r - 1 / 2) ⟨by linarith, by linarith [hr.2]⟩
    rw [show 1 / 2 - (r - 1 / 2) = 1 - r by ring] at h0
    have h1 := hsymm r hr; linarith

/-- Four-way equivalence between `(C0)` affine equivalence on $(0, 1)$, `(C1)` derivative
affinity on $(0, 1)$, `(C2)` second-derivative proportionality on $(0, 1)$, and `(D)` vector
Bregman divergence proportionality on $\mathcal{P}_K \times \mathcal{P}_K$ for $K \ge 3$. -/
theorem tfae_affineGen_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {K : ℕ} (hK : 3 ≤ K) :
    List.TFAE
      [ ∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1),
        ∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1),
        ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1),
        ∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
          vecBregman W z w = ENNReal.ofReal l * vecBregman U z w ] := by
  have h01 : (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) →
      (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) := by
    rintro ⟨l, hl, μ₀, μ₁, h⟩
    exact ⟨l, hl, μ₁, eqOn_deriv_affineGen_of_eqOn hU.2.2.1 l μ₀ μ₁ h⟩
  have h12 : (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) →
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) := by
    rintro ⟨l, hl, μ₁, h⟩
    exact ⟨l, hl, eqOn_iteratedDeriv_two_of_eqOn_deriv hU.2.2.1 l μ₁ h⟩
  have h21 : (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) →
      (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) := by
    rintro ⟨l, hl, h⟩
    obtain ⟨μ₁, hμ₁⟩ := exists_const_deriv_of_eqOn_iteratedDeriv_two hU.2.2.1 hW.2.2.1 l h
    exact ⟨l, hl, μ₁, hμ₁⟩
  have h10 : (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) →
      (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) := by
    rintro ⟨l, hl, μ₁, h⟩
    obtain ⟨μ₀, hμ₀⟩ := exists_const_affine_of_eqOn_deriv hU.2.2.1 hW.2.2.1 l μ₁ h
    exact ⟨l, hl, μ₀, μ₁, hμ₀⟩
  have h03 : (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) →
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) := by
    rintro ⟨l, hl, μ₀, μ₁, h⟩
    exact ⟨l, hl, vecBregman_affineGen_of_eqOn hU hW hl μ₀ μ₁ h⟩
  have h32 : (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) →
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) := by
    rintro ⟨l, hl, h⟩
    exact ⟨l, hl, eqOn_iteratedDeriv_two_of_vecBregman_eq_mul hU hW hK hl h⟩
  have h02 : (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :=
    ⟨fun h ↦ h12 (h01 h), fun h ↦ h10 (h21 h)⟩
  have h23 : (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
    ⟨fun h ↦ h03 (h02.mpr h), h32⟩
  refine List.tfae_of_forall (b :=
      ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h02
  · exact ⟨h12, h21⟩
  · exact Iff.rfl
  · exact h23.symm

/-- Pairwise equivalence between `(C0)` and `(C1)` for $C^2$ strictly convex generators. -/
theorem exists_affineGen_eqOn_iff_deriv {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W) :
    (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) :=
  (tfae_affineGen_vecBregman hU hW (by omega : 3 ≤ 3)).out 1 2

/-- Pairwise equivalence between `(C0)` and `(C2)` for $C^2$ strictly convex generators. -/
theorem exists_affineGen_eqOn_iff_iteratedDeriv_two {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) :
    (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :=
  (tfae_affineGen_vecBregman hU hW (by omega : 3 ≤ 3)).out 1 3

/-- Pairwise equivalence between `(C0)` and `(D)` for $C^2$ strictly convex generators and
$K \ge 3$. -/
theorem exists_affineGen_eqOn_iff_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {K : ℕ} (hK : 3 ≤ K) :
    (∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
  (tfae_affineGen_vecBregman hU hW hK).out 1 4

/-- Pairwise equivalence between `(C1)` and `(C2)` for $C^2$ strictly convex generators. -/
theorem exists_deriv_eqOn_iff_iteratedDeriv_two {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) :
    (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :=
  (tfae_affineGen_vecBregman hU hW (by omega : 3 ≤ 3)).out 2 3

/-- Pairwise equivalence between `(C1)` and `(D)` for $C^2$ strictly convex generators and
$K \ge 3$. -/
theorem exists_deriv_eqOn_iff_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U) (hW : IsC2PosGen W)
    {K : ℕ} (hK : 3 ≤ K) :
    (∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
  (tfae_affineGen_vecBregman hU hW hK).out 2 4

/-- Pairwise equivalence between `(C2)` and `(D)` for $C^2$ strictly convex generators and
$K \ge 3$. -/
theorem exists_iteratedDeriv_two_eqOn_iff_vecBregman {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) {K : ℕ} (hK : 3 ≤ K) :
    (∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) ↔
      (∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
        vecBregman W z w = ENNReal.ofReal l * vecBregman U z w) :=
  (tfae_affineGen_vecBregman hU hW hK).out 3 4

/-- Condition `(C2)` implies equality of concavity indices `(C)` on $(0, 1)$. -/
theorem eqOn_concavityIndex_of_eqOn_iteratedDeriv_two {U W : ℝ → ℝ} {l : ℝ} (hl : 0 < l)
    (h : EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) :
    EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1) := by
  intro r hr
  have h1 : (fun h ↦ (((1 / iteratedDeriv 2 W (r + h) - 1 / iteratedDeriv 2 W r) / h : ℝ) :
        EReal)) =ᶠ[𝓝[>] 0]
      fun h ↦ ((l⁻¹ * ((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h) : ℝ) :
        EReal) :=
    Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hr.2)) fun x hx ↦ by
      have hrx : r + x ∈ Ioo 0 1 := ⟨by linarith [hr.1, hx.1], by linarith [hx.2]⟩
      dsimp only; rw [h hrx, h hr]; congr 1; field_simp [hl.ne']
  have hc_pos : (0 : EReal) < (l⁻¹ : ℝ) := EReal.coe_pos.mpr (inv_pos.mpr hl)
  have hmul :
      limsup (fun h ↦ ((l⁻¹ *
          ((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h) : ℝ) : EReal))
        (𝓝[>] 0) =
      (l⁻¹ : ℝ) *
        limsup (fun h ↦ (((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h : ℝ) :
          EReal)) (𝓝[>] 0) := by
    let e : EReal ≃o EReal :=
      { toFun := fun x ↦ (l⁻¹ : ℝ) * x
        invFun := fun x ↦ (l : ℝ) * x
        left_inv := fun x ↦ by
          induction x with
          | bot => dsimp only; rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hl),
              EReal.coe_mul_bot_of_pos hl]
          | top => dsimp only; rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hl),
              EReal.coe_mul_top_of_pos hl]
          | coe y => dsimp only; rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hl.ne']
        right_inv := fun x ↦ by
          induction x with
          | bot => dsimp only; rw [EReal.coe_mul_bot_of_pos hl,
              EReal.coe_mul_bot_of_pos (inv_pos.mpr hl)]
          | top => dsimp only; rw [EReal.coe_mul_top_of_pos hl,
              EReal.coe_mul_top_of_pos (inv_pos.mpr hl)]
          | coe y => dsimp only; rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hl.ne']
        map_rel_iff' := fun {a b} ↦ ⟨fun hab ↦ by
          have h' := mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hl.le)
          have hl1 : ∀ x : EReal, (l : EReal) * ((l⁻¹ : ℝ) * x) = x := fun x ↦ by
            induction x with
            | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hl), EReal.coe_mul_bot_of_pos hl]
            | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hl), EReal.coe_mul_top_of_pos hl]
            | coe y => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hl.ne']
          change (l : EReal) * ((l⁻¹ : ℝ) * a) ≤ (l : EReal) * ((l⁻¹ : ℝ) * b) at h'
          rwa [hl1 a, hl1 b] at h',
          fun hab ↦ mul_le_mul_of_nonneg_left hab hc_pos.le⟩ }
    simpa [e, EReal.coe_mul] using
      (e.limsup_apply
        (u := fun h ↦ (((1 / iteratedDeriv 2 U (r + h) - 1 / iteratedDeriv 2 U r) / h : ℝ) :
          EReal))
        (f := 𝓝[>] 0)).symm
  rw [concavityIndex_def, concavityIndex_def, limsup_congr h1, hmul, h hr, ← mul_assoc,
    ← EReal.coe_mul, ← EReal.coe_mul]
  congr 1
  rw [← EReal.coe_mul, show r * (l * iteratedDeriv 2 U r) * l⁻¹ = r * iteratedDeriv 2 U r by
    field_simp [hl.ne']]

private lemma antitoneOn_Ioo_of_liminf_slope_countable {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1)) {E : Set ℝ} (hE : E.Countable)
    (hslope : ∀ r ∈ Ioo 0 1 \ E, ∀ ε > 0, ∃ᶠ z in 𝓝[>] r, slope f r z < ε) :
    AntitoneOn f (Ioo 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, E ⊆ range e := by
    rcases E.eq_empty_or_nonempty with rfl | hEn
    · exact ⟨fun _ ↦ 0, by simp⟩
    · obtain ⟨e, he⟩ := hE.exists_surjective hEn
      exact ⟨fun n ↦ (e n).1, fun x hx ↦ let ⟨n, hn⟩ := he ⟨x, hx⟩; ⟨n, congrArg Subtype.val hn⟩⟩
  suffices hε : ∀ ε : ℝ, 0 < ε → f b ≤ f a + ε * (b - a) + ε / 2 by
    by_contra hgt; push Not at hgt
    let ε : ℝ := (f b - f a) / (2 * (b - a + 1))
    have hden_pos : 0 < 2 * (b - a + 1) := by linarith
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) hden_pos
    have h1 := hε ε hε_pos
    have h2 : ε * (b - a) + ε / 2 < f b - f a := by
      have : ε * (b - a + 1) = (f b - f a) / 2 := by
        dsimp [ε]; field_simp [hden_pos.ne']
      linarith
    linarith
  intro ε hε
  let w : ℕ → ℝ := fun n ↦ (ε / 2) * (1 / 2 : ℝ) ^ (n + 1)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by positivity
  have hw_sum : Summable w :=
    ((summable_geometric_two.comp_injective Nat.succ_injective).mul_left (ε / 2)).congr
      fun n ↦ by simp [w]
  have hw_tsum : ∑' n : ℕ, w n = ε / 2 := by
    have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)
          = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := tsum_congr fun n ↦ pow_succ' _ _
        _ = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
        _ = 1 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ∑' n : ℕ, w n = (ε / 2) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := tsum_mul_left
      _ = ε / 2 := by rw [h1, mul_one]
  let jump : ℝ → ℝ := fun x ↦ ∑' n : ℕ, if e n < x then w n else 0
  have hjump_sum : ∀ x, Summable (fun n : ℕ ↦ if e n < x then w n else 0) := fun x ↦
    hw_sum.of_nonneg_of_le (fun n ↦ by split_ifs <;> linarith [hw_pos n])
      (fun n ↦ by split_ifs <;> linarith [hw_pos n])
  have hjump_nn : ∀ x, 0 ≤ jump x := fun x ↦
    tsum_nonneg fun n ↦ by split_ifs <;> linarith [hw_pos n]
  have hjump_le : ∀ x, jump x ≤ ε / 2 := fun x ↦ by
    rw [← hw_tsum]
    exact (hjump_sum x).tsum_le_tsum (fun n ↦ by split_ifs <;> linarith [hw_pos n]) hw_sum
  have hjump_mono : Monotone jump := fun x y hxy ↦
    (hjump_sum x).tsum_le_tsum (fun n ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hxy) h2
      · exact (hw_pos n).le
      · exact le_rfl) (hjump_sum y)
  have hjump_step : ∀ n {x z : ℝ}, e n = x → x < z → w n ≤ jump z - jump x := by
    intro n x z hn hxz
    rw [le_sub_iff_add_le, add_comm]
    have hsum_single : Summable (fun m : ℕ ↦ if m = n then w n else 0) :=
      summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by simp [Finset.mem_singleton.not.mp hm]
    have hle := ((hjump_sum x).add hsum_single).tsum_le_tsum (fun m ↦ by
      by_cases hm : m = n
      · subst hm; simp [hn, hxz]
      · simp only [hm, ↓reduceIte, add_zero]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans hxz) h2
        · exact (hw_pos m).le
        · exact le_rfl) (hjump_sum z)
    rwa [Summable.tsum_add (hjump_sum x) hsum_single, tsum_ite_eq] at hle
  let s : Set ℝ := {x ∈ Icc a b | f x ≤ f a + ε * (x - a) + jump x}
  have ha_mem : a ∈ s := ⟨⟨le_rfl, hlt.le⟩, by linarith [hjump_nn a]⟩
  have hs_sub : s ⊆ Icc a b := fun _ hx ↦ hx.1
  have hs_bdd : BddAbove s := bddAbove_Icc.mono hs_sub
  let c : ℝ := sSup s
  have hc_Icc : c ∈ Icc a b :=
    ⟨le_csSup hs_bdd ha_mem, csSup_le ⟨a, ha_mem⟩ fun _ hx ↦ hx.1.2⟩
  have hc_Ioo : c ∈ Ioo 0 1 := ⟨lt_of_lt_of_le ha.1 hc_Icc.1, lt_of_le_of_lt hc_Icc.2 hb.2⟩
  have hc_mem : c ∈ s := by
    rcases eq_or_lt_of_le hc_Icc.1 with hac | hac
    · rwa [← hac]
    · refine ⟨hc_Icc, ?_⟩
      have hlim_le : ∀ δ > 0, f c ≤ f a + ε * (c - a) + jump c + δ := fun δ hδ ↦ by
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hf c hc_Ioo) (δ / 2)
          (by linarith)
        let d : ℝ := min η (δ / (2 * ε))
        have hd_pos : 0 < d := lt_min hη_pos (div_pos hδ (by linarith))
        obtain ⟨x, hx_s, hcx⟩ := exists_lt_of_lt_csSup ⟨a, ha_mem⟩ (by linarith : c - d < c)
        have hxc : x ≤ c := le_csSup hs_bdd hx_s
        have hx_Ioo : x ∈ Ioo 0 1 :=
          ⟨lt_of_lt_of_le ha.1 hx_s.1.1, lt_of_le_of_lt hx_s.1.2 hb.2⟩
        have hfx : f c - f x < δ / 2 := by
          have hdist : dist x c < η := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxc), neg_sub]
            exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
          have hfd := hη hx_Ioo hdist
          rw [Real.dist_eq] at hfd
          exact lt_of_le_of_lt (le_abs_self _) (by simpa [abs_sub_comm] using hfd)
        have hxa : ε * (x - a) ≤ ε * (c - a) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        have hj := hjump_mono hxc
        linarith [hx_s.2]
      by_contra hgt; push Not at hgt
      linarith [hlim_le ((f c - (f a + ε * (c - a) + jump c)) / 2) (by linarith)]
  have hc_eq : c = b := by
    by_contra hcb
    have hcb_lt : c < b := lt_of_le_of_ne hc_Icc.2 hcb
    by_cases hcE : c ∈ E
    · obtain ⟨n, hn⟩ := he hcE
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hf c hc_Ioo) (w n / 2)
        (by linarith [hw_pos n])
      let z : ℝ := min b (c + η / 2)
      have hcz : c < z := lt_min hcb_lt (by linarith)
      have hz_Ioo : z ∈ Ioo 0 1 := ⟨hc_Ioo.1.trans hcz, lt_of_le_of_lt (min_le_left _ _) hb.2⟩
      have hdist : dist z c < η := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcz)]
        calc z - c ≤ (c + η / 2) - c := sub_le_sub_right (min_le_right _ _) c
          _ = η / 2 := by ring
          _ < η := half_lt_self hη_pos
      have hfz := hη hz_Ioo hdist
      rw [Real.dist_eq] at hfz
      have hfz' : f z - f c < w n / 2 := lt_of_le_of_lt (le_abs_self _) hfz
      have hstep := hjump_step n hn hcz
      have hz_mem : z ∈ s := ⟨⟨hc_Icc.1.trans hcz.le, min_le_left _ _⟩, by
        have : ε * (c - a) ≤ ε * (z - a) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        linarith [hc_mem.2, hw_pos n]⟩
      exact absurd (le_csSup hs_bdd hz_mem) (not_le_of_gt hcz)
    · have hfr := hslope c ⟨hc_Ioo, hcE⟩ (ε / 2) (by linarith)
      obtain ⟨z, hzf, hz_mem⟩ := (hfr.and_eventually (Ioc_mem_nhdsGT hcb_lt)).exists
      have hcz : c < z := hz_mem.1
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hcz)] at hzf
      have hε_half : (ε / 2) * (z - c) ≤ ε * (z - c) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hcz).le
      have hj := hjump_mono hcz.le
      have hz_s : z ∈ s := ⟨⟨hc_Icc.1.trans hcz.le, hz_mem.2⟩, by linarith [hc_mem.2]⟩
      exact absurd (le_csSup hs_bdd hz_s) (not_le_of_gt hcz)
  have hb_mem : b ∈ s := hc_eq ▸ hc_mem
  linarith [hb_mem.2, hjump_le b]

private lemma slope_neg_log_iteratedDeriv_two_bounds {U : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (hUpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r)
    {r : ℝ} (hr : r ∈ Ioo 0 1) {q : ℝ} (hq : concavityIndex U r = (q : EReal)) :
    ∀ δ > 0,
      (∀ᶠ z in 𝓝[>] r, slope (fun x ↦ -Real.log (iteratedDeriv 2 U x)) r z < q / r + δ) ∧
      (∃ᶠ z in 𝓝[>] r, q / r - δ < slope (fun x ↦ -Real.log (iteratedDeriv 2 U x)) r z) := by
  have hUcont : ContinuousOn (iteratedDeriv 2 U) (Ioo 0 1) :=
    (hU.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
  let c : ℝ := iteratedDeriv 2 U r
  have hc_pos : 0 < c := hUpos r hr
  let y₀ : ℝ := 1 / c
  have hy₀_pos : 0 < y₀ := one_div_pos.mpr hc_pos
  have hy₀_inv : y₀⁻¹ = c := by simp [y₀]
  let Φ : ℝ → ℝ := fun y ↦ if y = y₀ then y₀⁻¹ else (Real.log y - Real.log y₀) / (y - y₀)
  have hΦ_cont : ContinuousAt Φ y₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hlog := Metric.tendsto_nhds.mp
      ((Real.hasDerivAt_log hy₀_pos.ne').tendsto_slope) ε hε
    rw [eventually_nhdsWithin_iff] at hlog
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hlog
    refine Metric.eventually_nhds_iff.mpr ⟨η, hη_pos, fun y hy ↦ ?_⟩
    by_cases hy0 : y = y₀
    · simp [Φ, hy0, hε]
    · simpa [Φ, hy0, slope_def_field] using hη hy hy0
  have hΦ_eq : ∀ y > 0, Real.log y - Real.log y₀ = Φ y * (y - y₀) := fun y _ ↦ by
    by_cases hy0 : y = y₀
    · simp [Φ, hy0]
    · simp [Φ, hy0, div_mul_cancel₀ _ (sub_ne_zero.mpr hy0)]
  have hshift : Tendsto (fun h ↦ r + h) (𝓝[>] 0) (𝓝[Ioo 0 1] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((tendsto_const_nhds (x := r)).add
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
      Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hr.2))
        fun _ hh ↦ ⟨by linarith [hr.1, hh.1], by linarith [hh.2]⟩⟩
  have hy_lim : Tendsto (fun h ↦ 1 / iteratedDeriv 2 U (r + h)) (𝓝[>] 0) (𝓝 y₀) :=
    ((continuousOn_const.div hUcont fun x hx ↦ (hUpos x hx).ne') r hr).tendsto.comp hshift
  have hΦ_lim : Tendsto (fun h ↦ Φ (1 / iteratedDeriv 2 U (r + h))) (𝓝[>] 0) (𝓝 c) := by
    have hΦ_y₀ : Φ y₀ = c := by simp [Φ, hy₀_inv]
    rw [← hΦ_y₀]
    exact hΦ_cont.tendsto.comp hy_lim
  let f_inv : ℝ → ℝ := fun h ↦ (1 / iteratedDeriv 2 U (r + h) - 1 / c) / h
  let A : ℝ := q / (r * c)
  have hL_inv : limsup (fun h ↦ (f_inv h : EReal)) (𝓝[>] 0) = (A : EReal) := by
    have hrc_pos : 0 < r * c := mul_pos hr.1 hc_pos
    let L := limsup (fun h ↦ (f_inv h : EReal)) (𝓝[>] 0)
    have hmul : ((r * c : ℝ) : EReal) * L = (q : EReal) := by
      simpa [L, concavityIndex_def, c, f_inv, EReal.coe_mul, mul_assoc] using hq
    have hinv_cancel :
        ∀ x : EReal, (((r * c)⁻¹ : ℝ) : EReal) * (((r * c : ℝ) : EReal) * x) = x := by
      intro x
      induction x with
      | bot => rw [EReal.coe_mul_bot_of_pos hrc_pos, EReal.coe_mul_bot_of_pos (inv_pos.mpr hrc_pos)]
      | top => rw [EReal.coe_mul_top_of_pos hrc_pos, EReal.coe_mul_top_of_pos (inv_pos.mpr hrc_pos)]
      | coe y => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hrc_pos.ne']
    have h1 := congrArg ((((r * c)⁻¹ : ℝ) : EReal) * ·) hmul
    rw [hinv_cancel, ← EReal.coe_mul] at h1
    simpa [A, div_eq_inv_mul] using h1
  have hcA : c * A = q / r := by dsimp [A]; field_simp [hr.1.ne', hc_pos.ne']
  have hslope_eq : ∀ᶠ h in 𝓝[>] 0,
      slope (fun x ↦ -Real.log (iteratedDeriv 2 U x)) r (r + h) =
        Φ (1 / iteratedDeriv 2 U (r + h)) * f_inv h := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr.2)] with h hh
    have hrh : r + h ∈ Ioo 0 1 := ⟨by linarith [hr.1, hh.1], by linarith [hh.2]⟩
    have hyh_pos : 0 < 1 / iteratedDeriv 2 U (r + h) := one_div_pos.mpr (hUpos (r + h) hrh)
    have hlog_eq : -Real.log (iteratedDeriv 2 U (r + h)) - (-Real.log c) =
        Real.log (1 / iteratedDeriv 2 U (r + h)) - Real.log y₀ := by
      simp only [y₀, one_div, Real.log_inv]
    rw [slope_def_field, add_sub_cancel_left, hlog_eq, hΦ_eq _ hyh_pos]
    dsimp [f_inv, y₀]; ring
  have hmap : Tendsto (fun z ↦ z - r) (𝓝[>] r) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_id.continuousAt (x := r)).tendsto.sub_const r).mono_left
        nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ hz ↦ sub_pos.mpr hz⟩
  have hmap_inv : Tendsto (fun h ↦ r + h) (𝓝[>] 0) (𝓝[>] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((tendsto_const_nhds (x := r)).add
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun h hh ↦ lt_add_of_pos_right r hh⟩
  intro δ hδ
  let η : ℝ := min (min (c / 2) 1) (δ / (2 * (|A| + c + 1)))
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) one_pos) (div_pos hδ (by positivity))
  have hη_c : η < c := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hη_one : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_bound : η * (|A| + c + η) < δ := by
    have h1 : η * (|A| + c + η) ≤ η * (|A| + c + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    have h2 : η ≤ δ / (2 * (|A| + c + 1)) := min_le_right _ _
    have hden : 0 < |A| + c + 1 := by positivity
    have h3 : η * (|A| + c + 1) ≤ δ / 2 := by
      calc η * (|A| + c + 1) ≤ (δ / (2 * (|A| + c + 1))) * (|A| + c + 1) :=
            mul_le_mul_of_nonneg_right h2 hden.le
        _ = δ / 2 := by field_simp [hden.ne']
    linarith
  have hΦ_ev : ∀ᶠ h in 𝓝[>] 0, |Φ (1 / iteratedDeriv 2 U (r + h)) - c| < η :=
    Metric.tendsto_nhds.mp hΦ_lim η hη_pos
  have hf_lt : ∀ᶠ h in 𝓝[>] 0, f_inv h < A + η := by
    have hlt := eventually_lt_of_limsup_lt
      (hL_inv.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : A < A + η)))
    exact hlt.mono fun _ hh ↦ EReal.coe_lt_coe_iff.mp hh
  have hf_gt : ∃ᶠ h in 𝓝[>] 0, A - η < f_inv h := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hle : limsup (fun h ↦ (f_inv h : EReal)) (𝓝[>] 0) ≤ ((A - η : ℝ) : EReal) :=
      limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
        (hnot.mono fun _ hh ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp hh))
    rw [hL_inv, EReal.coe_le_coe_iff] at hle
    linarith
  have h_prod_lt : ∀ {c' A' : ℝ}, |c' - c| < η → A' < A + η → c' * A' < q / r + δ := by
    intro c' A' hc' hA'
    have hc'_pos : 0 < c' := by linarith [(abs_lt.mp hc').1]
    have h1 : c' * A' < c' * (A + η) := mul_lt_mul_of_pos_left hA' hc'_pos
    have h2 : (c' - c) * A ≤ η * |A| :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc'.le (abs_nonneg _))
    have h3 : (c' - c) * η ≤ η * η :=
      mul_le_mul_of_nonneg_right (abs_lt.mp hc').2.le hη_pos.le
    calc c' * A' < c' * (A + η) := h1
      _ = c * A + (c' - c) * A + c * η + (c' - c) * η := by ring
      _ ≤ c * A + η * |A| + c * η + η * η := by linarith
      _ = q / r + η * (|A| + c + η) := by rw [hcA]; ring
      _ < q / r + δ := by linarith
  have h_prod_gt : ∀ {c' A' : ℝ}, |c' - c| < η → A - η < A' → q / r - δ < c' * A' := by
    intro c' A' hc' hA'
    have hc'_pos : 0 < c' := by linarith [(abs_lt.mp hc').1]
    have h1 : c' * (A - η) < c' * A' := mul_lt_mul_of_pos_left hA' hc'_pos
    have h2 : -((c' - c) * A) ≤ η * |A| :=
      (le_abs_self _).trans (by
        rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right hc'.le (abs_nonneg _))
    have h3 : (c' - c) * η ≤ η * η :=
      mul_le_mul_of_nonneg_right (abs_lt.mp hc').2.le hη_pos.le
    calc q / r - δ < c * A - η * (|A| + c + η) := by rw [hcA]; linarith
      _ = c * A - c * η - η * |A| - η * η := by ring
      _ ≤ c * A - c * η + (c' - c) * A - (c' - c) * η := by linarith
      _ = c' * (A - η) := by ring
      _ < c' * A' := h1
  constructor
  · have hev0 : ∀ᶠ h in 𝓝[>] 0,
        slope (fun x ↦ -Real.log (iteratedDeriv 2 U x)) r (r + h) < q / r + δ :=
      (hslope_eq.and (hΦ_ev.and hf_lt)).mono fun h ⟨heq, hΦ, hf⟩ ↦ by
        rw [heq]; exact h_prod_lt hΦ hf
    exact (hmap.eventually hev0).mono fun z hz ↦ by simpa [add_sub_cancel] using hz
  · have hfr0 : ∃ᶠ h in 𝓝[>] 0,
        q / r - δ < slope (fun x ↦ -Real.log (iteratedDeriv 2 U x)) r (r + h) :=
      (hf_gt.and_eventually (hslope_eq.and hΦ_ev)).mono fun h ⟨hf, heq, hΦ⟩ ↦ by
        rw [heq]; exact h_prod_gt hΦ hf
    exact hmap_inv.frequently hfr0

/-- For $C^2$ generators with strictly positive second derivative on $(0, 1)$, equality of
concavity indices `(C)` together with finiteness of $q_U, q_W$ outside a countable subset of
$(0, 1)$ implies second-derivative proportionality `(C2)`. -/
theorem eqOn_iteratedDeriv_two_of_eqOn_concavityIndex_countable {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (hW : ContDiffOn ℝ 2 W (Ioo 0 1))
    (hUpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r)
    (hWpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 W r)
    (hUfin : ({r ∈ Ioo 0 1 | concavityIndex U r = ⊥ ∨ concavityIndex U r = ⊤}).Countable)
    (hWfin : ({r ∈ Ioo 0 1 | concavityIndex W r = ⊥ ∨ concavityIndex W r = ⊤}).Countable)
    (hq : EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1)) :
    ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  have hUcont : ContinuousOn (iteratedDeriv 2 U) (Ioo 0 1) :=
    (hU.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
  have hWcont : ContinuousOn (iteratedDeriv 2 W) (Ioo 0 1) :=
    (hW.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
  let u : ℝ → ℝ := fun r ↦ -Real.log (iteratedDeriv 2 U r)
  let w : ℝ → ℝ := fun r ↦ -Real.log (iteratedDeriv 2 W r)
  have hu_cont : ContinuousOn u (Ioo 0 1) :=
    (ContinuousOn.log hUcont fun r hr ↦ (hUpos r hr).ne').neg
  have hw_cont : ContinuousOn w (Ioo 0 1) :=
    (ContinuousOn.log hWcont fun r hr ↦ (hWpos r hr).ne').neg
  let E : Set ℝ :=
    {r ∈ Ioo 0 1 | concavityIndex U r = ⊥ ∨ concavityIndex U r = ⊤} ∪
    {r ∈ Ioo 0 1 | concavityIndex W r = ⊥ ∨ concavityIndex W r = ⊤}
  have hE : E.Countable := hUfin.union hWfin
  have h_anti : ∀ {A B : ℝ → ℝ},
      ContDiffOn ℝ 2 A (Ioo 0 1) → ContDiffOn ℝ 2 B (Ioo 0 1) →
      (∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 A r) →
      (∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 B r) →
      ContinuousOn (fun r ↦ -Real.log (iteratedDeriv 2 A r)) (Ioo 0 1) →
      ContinuousOn (fun r ↦ -Real.log (iteratedDeriv 2 B r)) (Ioo 0 1) →
      ({r ∈ Ioo 0 1 | concavityIndex A r = ⊥ ∨ concavityIndex A r = ⊤}).Countable →
      ({r ∈ Ioo 0 1 | concavityIndex B r = ⊥ ∨ concavityIndex B r = ⊤}).Countable →
      EqOn (concavityIndex A) (concavityIndex B) (Ioo 0 1) →
      AntitoneOn (fun r ↦ -Real.log (iteratedDeriv 2 B r) - (-Real.log (iteratedDeriv 2 A r)))
        (Ioo 0 1) := by
    intro A B hA hB hApos hBpos hAu_cont hBu_cont hAfin hBfin hAB
    refine antitoneOn_Ioo_of_liminf_slope_countable (hBu_cont.sub hAu_cont)
      (hAfin.union hBfin) ?_
    intro r ⟨hr, hrE⟩ ε hε
    have hrA_ne : concavityIndex A r ≠ ⊥ ∧ concavityIndex A r ≠ ⊤ :=
      ⟨fun hbot ↦ hrE (Or.inl ⟨hr, Or.inl hbot⟩),
       fun htop ↦ hrE (Or.inl ⟨hr, Or.inr htop⟩)⟩
    obtain ⟨q, hqA⟩ : ∃ q : ℝ, concavityIndex A r = (q : EReal) := by
      generalize hq_val : concavityIndex A r = v at hrA_ne
      induction v with
      | bot => exact absurd rfl hrA_ne.1
      | top => exact absurd rfl hrA_ne.2
      | coe x => exact ⟨x, rfl⟩
    have hqB : concavityIndex B r = (q : EReal) := (hAB hr).symm.trans hqA
    have hA_b := (slope_neg_log_iteratedDeriv_two_bounds hA hApos hr hqA (ε / 2) (by linarith)).2
    have hB_b := (slope_neg_log_iteratedDeriv_two_bounds hB hBpos hr hqB (ε / 2) (by linarith)).1
    refine (hA_b.and_eventually (hB_b.and self_mem_nhdsWithin)).mono fun z ⟨hAz, hBz, hrz⟩ ↦ ?_
    have h_eq : slope (fun x ↦ -Real.log (iteratedDeriv 2 B x) -
          (-Real.log (iteratedDeriv 2 A x))) r z =
        slope (fun x ↦ -Real.log (iteratedDeriv 2 B x)) r z -
          slope (fun x ↦ -Real.log (iteratedDeriv 2 A x)) r z := by
      simp only [slope_def_field]; ring
    rw [h_eq]; linarith
  have hwu_anti : AntitoneOn (fun r ↦ w r - u r) (Ioo 0 1) :=
    h_anti hU hW hUpos hWpos hu_cont hw_cont hUfin hWfin hq
  have huw_anti : AntitoneOn (fun r ↦ u r - w r) (Ioo 0 1) :=
    h_anti hW hU hWpos hUpos hw_cont hu_cont hWfin hUfin hq.symm
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let l : ℝ := iteratedDeriv 2 W (1 / 2) / iteratedDeriv 2 U (1 / 2)
  have hl_pos : 0 < l := div_pos (hWpos _ hhalf) (hUpos _ hhalf)
  refine ⟨l, hl_pos, fun r hr ↦ ?_⟩
  have hwu_const : w r - u r = w (1 / 2) - u (1 / 2) := by
    rcases le_total r (1 / 2) with hle | hge
    · have h1 := hwu_anti hr hhalf hle
      have h2 := huw_anti hr hhalf hle
      dsimp only at h1 h2; linarith
    · have h1 := hwu_anti hhalf hr hge
      have h2 := huw_anti hhalf hr hge
      dsimp only at h1 h2; linarith
  have hlog_eq : Real.log (iteratedDeriv 2 W r / iteratedDeriv 2 U r) =
      Real.log (iteratedDeriv 2 W (1 / 2) / iteratedDeriv 2 U (1 / 2)) := by
    rw [Real.log_div (hWpos r hr).ne' (hUpos r hr).ne',
      Real.log_div (hWpos _ hhalf).ne' (hUpos _ hhalf).ne']
    dsimp [u, w] at hwu_const; linarith
  have hr_eq := Real.log_injOn_pos (div_pos (hWpos r hr) (hUpos r hr)) hl_pos hlog_eq
  exact (div_eq_iff (hUpos r hr).ne').mp hr_eq

/-- For $C^2$ generators with strictly positive second derivative on $(0, 1)$ whose concavity
indices $q_U, q_W$ are finite outside a countable subset of $(0, 1)$, equality of concavity
indices $q_U = q_W$ on $(0, 1)$ is equivalent to second-derivative proportionality `(C2)`. -/
theorem eqOn_concavityIndex_iff_iteratedDeriv_two {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) (hW : ContDiffOn ℝ 2 W (Ioo 0 1))
    (hUpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r)
    (hWpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 W r)
    (hUfin : ({r ∈ Ioo 0 1 | concavityIndex U r = ⊥ ∨ concavityIndex U r = ⊤}).Countable)
    (hWfin : ({r ∈ Ioo 0 1 | concavityIndex W r = ⊥ ∨ concavityIndex W r = ⊤}).Countable) :
    EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1) ↔
      ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) :=
  ⟨eqOn_iteratedDeriv_two_of_eqOn_concavityIndex_countable hU hW hUpos hWpos hUfin hWfin,
    fun ⟨_, hl, h⟩ ↦ eqOn_concavityIndex_of_eqOn_iteratedDeriv_two hl h⟩

/-- Corollary for $C^3$ generators with strictly positive second derivative on $(0, 1)$: $q_U$
and $q_W$ are finite everywhere on $(0, 1)$, so `(C)` is equivalent to `(C2)`. -/
theorem eqOn_concavityIndex_iff_iteratedDeriv_two_of_contDiffOn_three {U W : ℝ → ℝ}
    (hU : ContDiffOn ℝ 3 U (Ioo 0 1)) (hW : ContDiffOn ℝ 3 W (Ioo 0 1))
    (hUpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 U r)
    (hWpos : ∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 W r) :
    EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1) ↔
      ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1) := by
  have hfin : ∀ {V : ℝ → ℝ}, ContDiffOn ℝ 3 V (Ioo 0 1) →
      (∀ r ∈ Ioo 0 1, 0 < iteratedDeriv 2 V r) →
      ({r ∈ Ioo 0 1 | concavityIndex V r = ⊥ ∨ concavityIndex V r = ⊤}).Countable := by
    intro V hV hVpos
    have hempty : {r ∈ Ioo 0 1 | concavityIndex V r = ⊥ ∨ concavityIndex V r = ⊤} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hr hbot_top
      rw [concavityIndex_of_contDiffOn_three hV hr (hVpos r hr)] at hbot_top
      rcases hbot_top with h | h <;> simp at h
    rw [hempty]; exact countable_empty
  exact eqOn_concavityIndex_iff_iteratedDeriv_two (hU.of_le (by norm_num))
    (hW.of_le (by norm_num)) hUpos hWpos (hfin hU hUpos) (hfin hW hWpos)

/-- Five-way equivalence among `(C0)`, `(C1)`, `(C2)`, `(D)` ($K \ge 3$), and `(C)` for $C^2$
strictly convex generators whose concavity indices are finite outside a countable set. -/
theorem tfae_affineGen_vecBregman_concavityIndex {U W : ℝ → ℝ} (hU : IsC2PosGen U)
    (hW : IsC2PosGen W) {K : ℕ} (hK : 3 ≤ K)
    (hUfin : ({r ∈ Ioo 0 1 | concavityIndex U r = ⊥ ∨ concavityIndex U r = ⊤}).Countable)
    (hWfin : ({r ∈ Ioo 0 1 | concavityIndex W r = ⊥ ∨ concavityIndex W r = ⊤}).Countable) :
    List.TFAE
      [ ∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn W (affineGen U l μ₀ μ₁) (Ioo 0 1),
        ∃ l > 0, ∃ μ₁ : ℝ, EqOn (deriv W) (fun r ↦ l * deriv U r + μ₁) (Ioo 0 1),
        ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1),
        ∃ l > 0, ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
          vecBregman W z w = ENNReal.ofReal l * vecBregman U z w,
        EqOn (concavityIndex U) (concavityIndex W) (Ioo 0 1) ] := by
  have h4 := tfae_affineGen_vecBregman hU hW hK
  have hC2_C := eqOn_concavityIndex_iff_iteratedDeriv_two hU.2.2.1 hW.2.2.1 hU.2.2.2 hW.2.2.2
    hUfin hWfin
  refine List.tfae_of_forall (b :=
      ∃ l > 0, EqOn (iteratedDeriv 2 W) (fun r ↦ l * iteratedDeriv 2 U r) (Ioo 0 1)) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h4.out 1 3
  · exact h4.out 2 3
  · exact Iff.rfl
  · exact h4.out 4 3
  · exact hC2_C


/-! ### 3. Cost-Scaling Counterexample (Remark 4.3) -/

/-- Standing-assumption-compliant counterexample to the inverse-scaled cost-parameter trade-off
remark: for every regular Bregman generator $U$, on $I = J = 2$ with uniform marginals
$x = y = (1/2, 1/2)$ and cost matrix $C = I_2$, $\Pi^U(C, x, y, 1) \neq
\Pi^U(2 C, x, y, 2^{-1})$. -/
theorem regPlan_smul_cost_inv_ne {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) :
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    x ∈ probSimplex 2 ∧ y ∈ probSimplex 2 ∧ IsNontrivialTransport C x y ∧
      regPlan U C x y 1 ≠ regPlan U ((2 : ℝ) • C) x y (2⁻¹ * 1) := by
  dsimp only
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hx : x ∈ probSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [Fin.sum_univ_two, x]; norm_num⟩
  have hy : y ∈ probSimplex 2 :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [y], by simp [Fin.sum_univ_two, y]; norm_num⟩
  let P_anti : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1 / 2
  let P_diag : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
  have hP_anti : P_anti ∈ transportPlans x y := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_anti], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [P_anti, x]
    · intro j; fin_cases j <;> simp [P_anti, y]
  have hP_diag : P_diag ∈ transportPlans x y := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_diag], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [P_diag, x]
    · intro j; fin_cases j <;> simp [P_diag, y]
  have hcost_anti : transportCost C P_anti = 0 := by simp [transportCost_def, C, P_anti]
  have hcost_diag : transportCost C P_diag = 1 := by simp [transportCost_def, C, P_diag]
  have hnt : IsNontrivialTransport C x y := by
    intro heq
    have hopt : P_diag ∈ optimalPlans C x y := heq ▸ hP_diag
    have hle := isMinOn_iff.mp hopt.2 P_anti hP_anti
    linarith
  refine ⟨hx, hy, hnt, ?_⟩
  have hB := hU.isBregmanGen
  have hbot : unitDerivZero U = ⊥ := hU.unitDerivZero_eq_bot
  have hxy_val : ∀ i j : Fin 2, prodPlan x y i j = 1 / 4 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [prodPlan_apply, x, y] <;> norm_num
  have hinterior : ∀ {c ε : ℝ}, 0 < ε →
      0 < regPlan U (c • C) x y ε 0 0 ∧ regPlan U (c • C) x y ε 0 0 < 1 / 2 := by
    intro c ε hε
    have hint := (regPlan_mem_intrinsicInterior_iff_unitDerivZero_eq_bot hB).mpr hbot
      (c • C) x y ε hx hy hε
    have hmem := regPlan_mem_transportPlans hB (c • C) hx hy hε
    have hpos := (mem_intrinsicInterior_transportPlans_iff hx hy hmem).mp hint
    have h00 : 0 < regPlan U (c • C) x y ε 0 0 := hpos 0 0 (by rw [hxy_val]; norm_num)
    have hrow : regPlan U (c • C) x y ε 0 0 + regPlan U (c • C) x y ε 0 1 = 1 / 2 := by
      simpa [Fin.sum_univ_two, x] using hmem.2.1 0
    exact ⟨h00, by linarith [hpos 0 1 (by rw [hxy_val]; norm_num)]⟩
  have hparam_mem : ∀ q ∈ Ioo (0 : ℝ) (1 / 2),
      (Matrix.of fun i j : Fin 2 ↦ if i = j then q else 1 / 2 - q) ∈ transportPlans x y :=
    fun q hq ↦ ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> linarith [hq.1, hq.2],
      fun i ↦ by fin_cases i <;> simp [x], fun j ↦ by fin_cases j <;> simp [y]⟩
  have hobj_val : ∀ {c ε q : ℝ}, q ∈ Ioo (0 : ℝ) (1 / 2) →
      regObjective U (c • C) x y ε (Matrix.of fun i j : Fin 2 ↦ if i = j then q else 1 / 2 - q) =
        2 * c * q + 2 * ε * (U q + U (1 / 2 - q) - 2 * U (1 / 4) -
          (1 / 2 - 2 * (1 / 4)) * unitDeriv U (1 / 4)) := fun _ ↦ by
    simp only [regObjective_def, transportCost_def, planBregmanReal_def, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, C, Matrix.one_apply, Matrix.of_apply, hxy_val,
      scalarBregmanReal_def]
    norm_num; ring
  have hfoc : ∀ {c ε : ℝ}, 0 < ε →
      let q := regPlan U (c • C) x y ε 0 0
      2 * c + 2 * ε * (unitDeriv U q - unitDeriv U (1 / 2 - q)) = 0 := by
    intro c ε hε q
    have hq_mem : q ∈ Ioo (0 : ℝ) (1 / 2) := hinterior hε
    have hmin_plan := isMinOn_regPlan hB (c • C) hx hy hε
    let g : ℝ → ℝ := fun t ↦
      2 * c * t + 2 * ε * (U t + U (1 / 2 - t) - 2 * U (1 / 4) -
        (1 / 2 - 2 * (1 / 4)) * unitDeriv U (1 / 4))
    have hq_plan : regPlan U (c • C) x y ε =
        Matrix.of fun i j : Fin 2 ↦ if i = j then q else 1 / 2 - q := by
      have hmem := regPlan_mem_transportPlans hB (c • C) hx hy hε
      have hr0 := hmem.2.1 0; have hr1 := hmem.2.1 1; have hc0 := hmem.2.2 0
      simp only [Fin.sum_univ_two, x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hr0 hr1 hc0
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply] <;> simp <;> linarith
    have hmin_g : IsLocalMin g q := by
      rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
      refine ⟨Ioo 0 (1 / 2), isOpen_Ioo.mem_nhds hq_mem, fun t ht ↦ ?_⟩
      change g q ≤ g t
      dsimp only [g]
      rw [← hobj_val hq_mem, ← hobj_val ht, ← hq_plan]
      exact isMinOn_iff.mp hmin_plan _ (hparam_mem t ht)
    have hq_Ioo : q ∈ Ioo (0 : ℝ) 1 := ⟨hq_mem.1, hq_mem.2.trans (by norm_num)⟩
    have hsub_Ioo : 1 / 2 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq_mem.2], by linarith [hq_mem.1]⟩
    have hdg : HasDerivAt g (2 * c + 2 * ε * (deriv U q - deriv U (1 / 2 - q))) q := by
      have hd1 := hasDerivAt_self_Ioo_ne hU.2.2.1 hq_Ioo
      have hd2 : HasDerivAt (fun t : ℝ ↦ U (1 / 2 - t)) (-deriv U (1 / 2 - q)) q := by
        simpa [Function.comp_def] using (hasDerivAt_self_Ioo_ne hU.2.2.1 hsub_Ioo).comp q
          (by simpa using (hasDerivAt_id q).const_sub (1 / 2 : ℝ) :
            HasDerivAt (fun t : ℝ ↦ 1 / 2 - t) (-1) q)
      have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) q := by
        simpa using (hasDerivAt_id q).const_mul (2 * c)
      have hd_all := hd_lin.fun_add (((hd1.fun_add hd2).sub_const
        (2 * U (1 / 4) + (1 / 2 - 2 * (1 / 4)) * unitDeriv U (1 / 4))).const_mul (2 * ε))
      rw [← sub_eq_add_neg] at hd_all
      exact hd_all.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp only [g]; ring)
    have heq0 := hmin_g.hasDerivAt_eq_zero hdg
    rwa [← unitDeriv_eq_deriv_of_mem_Ioo hq_Ioo, ← unitDeriv_eq_deriv_of_mem_Ioo hsub_Ioo] at heq0
  intro heq
  have h1 := hfoc (c := 1) (ε := 1) zero_lt_one
  have h2 := hfoc (c := 2) (ε := 2⁻¹ * 1) (by norm_num)
  rw [one_smul] at h1
  change 2 * 1 + 2 * 1 * (unitDeriv U (regPlan U C x y 1 0 0) -
      unitDeriv U (1 / 2 - regPlan U C x y 1 0 0)) = 0 at h1
  change 2 * 2 + 2 * (2⁻¹ * 1) * (unitDeriv U (regPlan U ((2 : ℝ) • C) x y (2⁻¹ * 1) 0 0) -
      unitDeriv U (1 / 2 - regPlan U ((2 : ℝ) • C) x y (2⁻¹ * 1) 0 0)) = 0 at h2
  rw [heq] at h1
  linarith

end Papers.arxiv_2309_11666
