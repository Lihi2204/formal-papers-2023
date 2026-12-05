module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, George Orfanides, Tim
   Hoheisel, "Difference of Submodular Minimization via DC Programming", arXiv:2305.11046 (v1),
   https://arxiv.org/abs/2305.11046. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11046.Decomposition

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convergence of Approximate DCA, Discrete Local Minimality, Restarting DCA, and DCAR

Formalization of the general and DS-specialized approximate DCA convergence theory from Section 3
(`DSviaDCA.tex:50-172`) and Appendix C (`appendix-proofs.tex:63-339`) of El Halabi, Orfanides,
and Hoheisel (`arXiv:2305.11046v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11046.IsApproxDCAStep`, `Papers.arxiv_2305_11046.IsApproxDCASeq`,
  `Papers.arxiv_2305_11046.barRho`, `Papers.arxiv_2305_11046.barEps`,
  `Papers.arxiv_2305_11046.epsSubdiff_strcvx_ineq`,
  `Papers.arxiv_2305_11046.epsSubdiff_strcvx_toReal_ineq`:
  `Algorithm alg:DCA` and `Lemma lem:eps-subdiff-strcvx` on Hilbert spaces.
* `Papers.arxiv_2305_11046.dca_convergence_app_a_bounds`,
  `Papers.arxiv_2305_11046.dca_convergence_app_a_g_crit`,
  `Papers.arxiv_2305_11046.dca_convergence_app_a_g_converse`,
  `Papers.arxiv_2305_11046.dca_convergence_app_a_h_crit`,
  `Papers.arxiv_2305_11046.dca_convergence_app_a_h_converse`,
  `Papers.arxiv_2305_11046.dca_convergence_app_b`,
  `Papers.arxiv_2305_11046.dca_convergence_app_c_iff`,
  `Papers.arxiv_2305_11046.dca_convergence_app_c`,
  `Papers.arxiv_2305_11046.dca_convergence_app_c_converse`,
  `Papers.arxiv_2305_11046.dca_convergence_app_d`,
  `Papers.arxiv_2305_11046.dca_convergence_app_e`,
  `Papers.arxiv_2305_11046.dca_convergence_a`, `Papers.arxiv_2305_11046.dca_convergence_b`,
  `Papers.arxiv_2305_11046.dca_convergence_c`, `Papers.arxiv_2305_11046.dca_convergence_d`,
  `Papers.arxiv_2305_11046.dca_convergence_d_Ioo`:
  `Theorem thm:convergence-app` (items a–e and weaker non-criticality bounds) and
  `Theorem thm:convergence` (items a–d).
* `Papers.arxiv_2305_11046.corr_locMinDCA_chain`,
  `Papers.arxiv_2305_11046.IsNeighborPermFamily`,
  `Papers.arxiv_2305_11046.exists_permFamily_indicatorLp`,
  `Papers.arxiv_2305_11046.corr_locMinDCA_perms`:
  `Corollary corr:LocMinDCA` (items a–b) and explicit `|E|`-permutation family construction.
* `Papers.arxiv_2305_11046.IsLocalMinCheckStep`,
  `Papers.arxiv_2305_11046.prop_convergence_localmin`,
  `Papers.arxiv_2305_11046.prop_convergence_localmin_le_floor`:
  `Algorithm alg:DCASetwithLocalMinCheck` and `Proposition prop:convergence-localmin`.
* `Papers.arxiv_2305_11046.IsApproxDCARStep`, `Papers.arxiv_2305_11046.IsApproxDCARSeq`,
  `Papers.arxiv_2305_11046.exists_isApproxDCARSeq`,
  `Papers.arxiv_2305_11046.dcar_convergence_a_g_lb`,
  `Papers.arxiv_2305_11046.dcar_convergence_a_h_ub`,
  `Papers.arxiv_2305_11046.dcar_convergence_a_g_crit`,
  `Papers.arxiv_2305_11046.dcar_convergence_a_g_converse`,
  `Papers.arxiv_2305_11046.dcar_convergence_a_h_crit`,
  `Papers.arxiv_2305_11046.dcar_convergence_a_h_converse`,
  `Papers.arxiv_2305_11046.dcar_convergence_b`, `Papers.arxiv_2305_11046.dcar_convergence_c`,
  `Papers.arxiv_2305_11046.dcar_convergence_c_converse`,
  `Papers.arxiv_2305_11046.dcar_convergence_d`, `Papers.arxiv_2305_11046.dcar_convergence_e`,
  `Papers.arxiv_2305_11046.dcar_locMin_perms`,
  `Papers.arxiv_2305_11046.dcar_locMin_perms_exists_lt`:
  approximate DCAR (`eq:DCAround`), `Theorem them:convergence-round-app` (items a–e), and the
  DCAR `ε'`-local minimality guarantee (`DSviaDCA.tex:169-170`).

## Source correspondence

* `preliminaries.tex`, `appendix-proofs.tex`: `IsApproxDCAStep`, `IsApproxDCASeq`,
  `dca_wellDefined_isApproxDCASeq`, `epsSubdiff_strcvx_ineq`, `epsSubdiff_strcvx_toReal_ineq`.
* `DSviaDCA.tex` and `appendix-proofs.tex`: `barRho`, `barEps`, `dca_convergence_app_*`,
  `dca_convergence_*`, `dca_dcStepGap_g_inf_le`, `dca_neg_dcStepGap_h_inf_le`,
  `dca_critical_of_min_dcStepGap_nonpos`.
* `DSviaDCA.tex` and `appendix-proofs.tex`: `corr_locMinDCA_chain`, `IsNeighborPermFamily`,
  `exists_permFamily_indicatorLp`, `corr_locMinDCA_perms`, `IsLocalMinCheckStep`,
  `prop_convergence_localmin`, `prop_convergence_localmin_le_floor`.
* `DSviaDCA.tex` and `appendix-proofs.tex`: `IsApproxDCARStep`, `IsApproxDCARSeq`,
  `exists_isApproxDCARSeq`, `dcar_convergence_*`, `dcar_locMin_perms`,
  `dcar_locMin_perms_exists_lt`.

## Formalization Notes

None (in `Theorem thm:convergence` item d and `Theorem thm:convergence-app` item e, `barRho`
vanishes at `tx = ty = 1`; we guard `0 < barRho` explicitly and prove `0 < barRho` holds
automatically for all `tx, ty ∈ Set.Ioo 0 1` when
`0 < strongConvexityModulus g + strongConvexityModulus h`).
-/

public section
noncomputable section

open Filter Set Topology Optimization
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_11046

/-! ### Algorithm 1 (`alg:DCA`) and Lemma C.1 (`lem:eps-subdiff-strcvx`) -/

section GeneralApproximateDCA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One iteration of **Approximate DCA (`Algorithm alg:DCA`)**: tolerances `0 ≤ εx`, `0 ≤ εy`,
dual iterate `y ∈ ∂_{εy} h(x)`, and primal iterate `xNext ∈ ∂_{εx} g⋆(y)`. -/
def IsApproxDCAStep (g h : H → EReal) (εx εy : ℝ) (x y xNext : H) : Prop :=
  0 ≤ εx ∧ 0 ≤ εy ∧
    y ∈ TauCeti.epsSubdifferential (innerₗ H) h εy x ∧
    xNext ∈ TauCeti.epsSubdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) εx y

/-- Definitional unfolding of `IsApproxDCAStep`. -/
theorem isApproxDCAStep_def (g h : H → EReal) (εx εy : ℝ) (x y xNext : H) :
    IsApproxDCAStep g h εx εy x y xNext ↔
      0 ≤ εx ∧ 0 ≤ εy ∧
        y ∈ TauCeti.epsSubdifferential (innerₗ H) h εy x ∧
        xNext ∈ TauCeti.epsSubdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) g) εx y := by
  rfl

@[simp, grind =]
theorem isApproxDCAStep_iff {g h : H → EReal} {εx εy : ℝ} {x y xNext : H} :
    IsApproxDCAStep g h εx εy x y xNext ↔
      0 ≤ εx ∧ 0 ≤ εy ∧
        y ∈ TauCeti.epsSubdifferential (innerₗ H) h εy x ∧
        xNext ∈ TauCeti.epsSubdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) g) εx y := by
  rfl

/-- Infinite iterate sequences `(xSeq, ySeq)` generated by **Approximate DCA (`Algorithm alg:DCA`)**
starting from `xSeq 0 ∈ domSubdiff g`. -/
def IsApproxDCASeq (g h : H → EReal) (εx εy : ℝ) (xSeq ySeq : ℕ → H) : Prop :=
  xSeq 0 ∈ domSubdiff g ∧
    ∀ k : ℕ, IsApproxDCAStep g h εx εy (xSeq k) (ySeq k) (xSeq (k + 1))

/-- Definitional unfolding of `IsApproxDCASeq`. -/
theorem isApproxDCASeq_def (g h : H → EReal) (εx εy : ℝ) (xSeq ySeq : ℕ → H) :
    IsApproxDCASeq g h εx εy xSeq ySeq ↔
      xSeq 0 ∈ domSubdiff g ∧
        ∀ k : ℕ, IsApproxDCAStep g h εx εy (xSeq k) (ySeq k) (xSeq (k + 1)) := by
  rfl

@[simp, grind =]
theorem isApproxDCASeq_iff {g h : H → EReal} {εx εy : ℝ} {xSeq ySeq : ℕ → H} :
    IsApproxDCASeq g h εx εy xSeq ySeq ↔
      xSeq 0 ∈ domSubdiff g ∧
        ∀ k : ℕ, IsApproxDCAStep g h εx εy (xSeq k) (ySeq k) (xSeq (k + 1)) := by
  rfl

/-- Primal subgradient reciprocity for an approximate DCA step when `g ∈ Γ₀`:
`xNext ∈ ∂_{εx} g⋆(y)` yields `y ∈ ∂_{εx} g(xNext)`. -/
theorem IsApproxDCAStep.mem_epsSubdifferential_g [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {εx εy : ℝ} {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext) :
    y ∈ TauCeti.epsSubdifferential (innerₗ H) g εx xNext :=
  (mem_epsSubdifferential_iff_mem_epsSubdifferential_fenchelConjugate hg).2 hstep.2.2.2

/-- Finiteness of `h x` in an approximate DCA step. -/
theorem IsApproxDCAStep.h_ne_top {g h : H → EReal} {εx εy : ℝ} {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext) : h x ≠ ⊤ :=
  TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) hstep.2.2.1

/-- Finiteness of `g xNext` in an approximate DCA step when `g ∈ Γ₀`. -/
theorem IsApproxDCAStep.g_next_ne_top [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {εx εy : ℝ} {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext) : g xNext ≠ ⊤ :=
  TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) (hstep.mem_epsSubdifferential_g hg)

/-- Every iterate of `IsApproxDCASeq` satisfies `g (xSeq k) ≠ ⊤` when `g ∈ Γ₀`. -/
theorem IsApproxDCASeq.g_ne_top [CompleteSpace H] {g h : H → EReal} (hg : TauCeti.InGamma0 g)
    {εx εy : ℝ} {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) (k : ℕ) :
    g (xSeq k) ≠ ⊤ := by
  cases k with
  | zero =>
    obtain ⟨y₀, hy₀⟩ := mem_domSubdiff_iff.1 hseq.1
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy₀
  | succ n =>
    exact (hseq.2 n).g_next_ne_top hg

/-- Every iterate of `IsApproxDCASeq` satisfies `h (xSeq k) ≠ ⊤`. -/
theorem IsApproxDCASeq.h_ne_top {g h : H → EReal} {εx εy : ℝ} {xSeq ySeq : ℕ → H}
    (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) (k : ℕ) :
    h (xSeq k) ≠ ⊤ :=
  (hseq.2 k).h_ne_top

/-- Bridge from `dca_wellDefined` to `IsApproxDCASeq`. -/
theorem dca_wellDefined_isApproxDCASeq [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hgh : domSubdiff g ⊆ domSubdiff h)
    (hconj : domSubdiff (TauCeti.fenchelConjugate (innerₗ H) h) ⊆
      domSubdiff (TauCeti.fenchelConjugate (innerₗ H) g))
    {εx εy : ℝ} (hεx : 0 ≤ εx) (hεy : 0 ≤ εy) {x₀ : H} (hx₀ : x₀ ∈ domSubdiff g) :
    ∃ xSeq ySeq : ℕ → H, xSeq 0 = x₀ ∧ IsApproxDCASeq g h εx εy xSeq ySeq := by
  obtain ⟨xSeq, ySeq, h0, hdom, hy, hxnext⟩ := dca_wellDefined hg hgh hconj hεx hεy hx₀
  exact ⟨xSeq, ySeq, h0, hdom 0, fun k ↦ ⟨hεx, hεy, hy k, hxnext k⟩⟩

/-- **Lemma C.1 (`Lemma lem:eps-subdiff-strcvx`, `appendix-proofs.tex:68-70`)**: if `Φ : H → EReal`
is `ρ`-strongly convex (`0 ≤ ρ` built into `IsStronglyConvexEReal Φ ρ`), `0 < t ≤ 1`, and
`y ∈ ∂_ε Φ(x)`, then `Φ x + (⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t) ≤ Φ z` for all
`z : H`. -/
theorem epsSubdiff_strcvx_ineq {Φ : H → EReal} {ρ ε t : ℝ} {x y : H}
    (hΦ : IsStronglyConvexEReal Φ ρ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hy : y ∈ TauCeti.epsSubdifferential (innerₗ H) Φ ε x) (z : H) :
    Φ x + ((⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t : ℝ) : EReal) ≤ Φ z :=
  epsSubdifferential_stronglyConvex_ineq hΦ ht.1 ht.2 hy z

/-- Real-valued `toReal` form of **Lemma C.1 (`lem:eps-subdiff-strcvx`)** when `Φ z ≠ ⊤`. -/
theorem epsSubdiff_strcvx_toReal_ineq {Φ : H → EReal} {ρ ε t : ℝ} {x y : H}
    (hΦ : IsStronglyConvexEReal Φ ρ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hy : y ∈ TauCeti.epsSubdifferential (innerₗ H) Φ ε x) {z : H} (hz : Φ z ≠ ⊤) :
    (Φ x).toReal + ⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t ≤ (Φ z).toReal :=
  toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex hΦ ht.1 ht.2 hy hz

/-! ### Theorem C.2 (`thm:convergence-app`) and Theorem 3.1 (`thm:convergence`) -/

/-- Combined strong-convexity modulus `ρ̄ = ρ(g)(1 - tx) + ρ(h)(1 - ty)` in
`Theorem thm:convergence` and `Theorem thm:convergence-app`. -/
def barRho (g h : H → EReal) (tx ty : ℝ) : ℝ :=
  strongConvexityModulus g * (1 - tx) + strongConvexityModulus h * (1 - ty)

/-- Definitional formula for `barRho`. -/
theorem barRho_def (g h : H → EReal) (tx ty : ℝ) :
    barRho g h tx ty =
      strongConvexityModulus g * (1 - tx) + strongConvexityModulus h * (1 - ty) := by
  rfl

/-- Combined inexactness penalty `ε̄ = εx / tx + εy / ty` in `Theorem thm:convergence` and
`Theorem thm:convergence-app`. -/
def barEps (εx εy tx ty : ℝ) : ℝ :=
  εx / tx + εy / ty

/-- Definitional formula for `barEps`. -/
theorem barEps_def (εx εy tx ty : ℝ) :
    barEps εx εy tx ty = εx / tx + εy / ty := by
  rfl

/-- Nonnegativity of `barRho g h tx ty` for `tx, ty ∈ (0, 1]`. -/
theorem barRho_nonneg (g h : H → EReal) {tx ty : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ barRho g h tx ty := by
  rw [barRho_def]
  exact add_nonneg
    (mul_nonneg (strongConvexityModulus_nonneg g) (sub_nonneg.2 htx.2))
    (mul_nonneg (strongConvexityModulus_nonneg h) (sub_nonneg.2 hty.2))

/-- Automatic positivity of `barRho g h tx ty` for `tx, ty ∈ (0, 1)` whenever
`0 < strongConvexityModulus g + strongConvexityModulus h`. -/
theorem barRho_pos_of_mem_Ioo {g h : H → EReal}
    (hpos : 0 < strongConvexityModulus g + strongConvexityModulus h) {tx ty : ℝ}
    (htx : tx ∈ Set.Ioo (0 : ℝ) 1) (hty : ty ∈ Set.Ioo (0 : ℝ) 1) :
    0 < barRho g h tx ty := by
  rw [barRho_def]
  have hmg := strongConvexityModulus_nonneg g
  have hmh := strongConvexityModulus_nonneg h
  have htx1 : 0 < 1 - tx := sub_pos.2 htx.2
  have hty1 : 0 < 1 - ty := sub_pos.2 hty.2
  rcases lt_or_ge 0 (strongConvexityModulus g) with hgp | hg0
  · exact add_pos_of_pos_of_nonneg (mul_pos hgp htx1) (mul_nonneg hmh hty1.le)
  · have hhp : 0 < strongConvexityModulus h := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hmg htx1.le) (mul_pos hhp hty1)

/-- **Theorem C.2(a), lower bound on `T_g` (`itm:criticality-app`)**: for a single approximate DCA
step with `g ∈ Γ₀` and `g x ≠ ⊤`, `T_g(xNext) ≥ (ρ(g)(1 - tx) / 2) ‖x - xNext‖² - εx / tx`. -/
theorem dca_step_dcStepGap_g_lb [CompleteSpace H] {g h : H → EReal} (hg : TauCeti.InGamma0 g)
    {εx εy tx : ℝ} (htx : tx ∈ Set.Ioc (0 : ℝ) 1) {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext) (hxg : g x ≠ ⊤) :
    strongConvexityModulus g * (1 - tx) / 2 * ‖x - xNext‖ ^ 2 - εx / tx ≤
      dcStepGap g x xNext y :=
  le_dcStepGap_of_mem_epsSubdifferential_stronglyConvex
    (isStronglyConvexEReal_strongConvexityModulus hg.convex_epigraph) htx.1 htx.2
    (hstep.mem_epsSubdifferential_g hg) hxg

/-- **Theorem C.2(a), upper bound on `T_h` (`itm:criticality-app`)**: for a single approximate DCA
step with `h ∈ Γ₀` and `h xNext ≠ ⊤`, `T_h(xNext) ≤ -(ρ(h)(1 - ty) / 2) ‖x - xNext‖² + εy / ty`. -/
theorem dca_step_dcStepGap_h_ub {g h : H → EReal} (hh : TauCeti.InGamma0 h)
    {εx εy ty : ℝ} (hty : ty ∈ Set.Ioc (0 : ℝ) 1) {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext) (hxNext_h : h xNext ≠ ⊤) :
    dcStepGap h x xNext y ≤
      -strongConvexityModulus h * (1 - ty) / 2 * ‖x - xNext‖ ^ 2 + εy / ty := by
  have hub := dcStepGap_le_of_mem_epsSubdifferential_stronglyConvex
    (isStronglyConvexEReal_strongConvexityModulus hh.convex_epigraph) hty.1 hty.2
    hstep.2.2.1 hxNext_h
  linarith

/-- Sequence form of **Theorem C.2(a), bounds on `T_g` and `T_h` (`itm:criticality-app`)**. -/
theorem dca_convergence_app_a_bounds [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) (k : ℕ) :
    strongConvexityModulus g * (1 - tx) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2 - εx / tx ≤
        dcStepGap g (xSeq k) (xSeq (k + 1)) (ySeq k) ∧
      dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k) ≤
        -strongConvexityModulus h * (1 - ty) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2 + εy / ty :=
  ⟨dca_step_dcStepGap_g_lb hg htx (hseq.2 k) (hseq.g_ne_top hg k),
    dca_step_dcStepGap_h_ub hh hty (hseq.2 k) (hseq.h_ne_top (k + 1))⟩

/-- **Theorem C.2(a), `T_g ≤ ε` criticality (`itm:criticality-app`)**: if
`dcStepGap g x xNext y ≤ ε`, then `x` is `(ε + εx, εy)`-critical with
`y ∈ ∂_{ε + εx} g(x) ∩ ∂_{εy} h(x)` and `(ρ(g)(1 - tx) / 2) ‖x - xNext‖² ≤ εx / tx + ε`. -/
theorem dca_convergence_app_a_g_crit [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {εx εy tx ε : ℝ} (htx : tx ∈ Set.Ioc (0 : ℝ) 1)
    {x y xNext : H} (hstep : IsApproxDCAStep g h εx εy x y xNext) (hxg : g x ≠ ⊤)
    (hgap : dcStepGap g x xNext y ≤ ε) :
    IsCriticalPoint g h (ε + εx) εy x ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ H) g (ε + εx) x ∩
        TauCeti.epsSubdifferential (innerₗ H) h εy x ∧
      strongConvexityModulus g * (1 - tx) / 2 * ‖x - xNext‖ ^ 2 ≤ εx / tx + ε := by
  have hy_gx : y ∈ TauCeti.epsSubdifferential (innerₗ H) g (ε + εx) x :=
    mem_epsSubdifferential_of_dcStepGap_le (hstep.mem_epsSubdifferential_g hg) hgap hxg
  have hlb := dca_step_dcStepGap_g_lb hg htx hstep hxg
  exact ⟨⟨y, hy_gx, hstep.2.2.1⟩, ⟨hy_gx, hstep.2.2.1⟩, by linarith⟩

/-- **Theorem C.2(a), converse for `T_g` (`itm:criticality-app`)**: if `g ∈ Γ₀` and
`x ∈ ∂_{ε + εx} g⋆(y)`, then `dcStepGap g x xNext y ≤ εx + ε`. -/
theorem dca_convergence_app_a_g_converse [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {εx εy ε : ℝ} {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext)
    (hx_dual : x ∈ TauCeti.epsSubdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) g) (ε + εx) y) :
    dcStepGap g x xNext y ≤ εx + ε :=
  dcStepGap_le_of_mem_epsSubdifferential_fenchelConjugate_of_inGamma0 hg hx_dual
    (hstep.g_next_ne_top hg)

/-- **Theorem C.2(a), `T_h ≥ -ε` criticality (`itm:criticality-app`)**: if
`-ε ≤ dcStepGap h x xNext y`, then `xNext` is `(εx, ε + εy)`-critical with
`y ∈ ∂_{εx} g(xNext) ∩ ∂_{ε + εy} h(xNext)` and
`(ρ(h)(1 - ty) / 2) ‖x - xNext‖² ≤ εy / ty + ε`. -/
theorem dca_convergence_app_a_h_crit [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy ty ε : ℝ}
    (hty : ty ∈ Set.Ioc (0 : ℝ) 1) {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext) (hxNext_h : h xNext ≠ ⊤)
    (hgap : -ε ≤ dcStepGap h x xNext y) :
    IsCriticalPoint g h εx (ε + εy) xNext ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ H) g εx xNext ∩
        TauCeti.epsSubdifferential (innerₗ H) h (ε + εy) xNext ∧
      strongConvexityModulus h * (1 - ty) / 2 * ‖x - xNext‖ ^ 2 ≤ εy / ty + ε := by
  have hy_gxNext := hstep.mem_epsSubdifferential_g hg
  have hy_hxNext : y ∈ TauCeti.epsSubdifferential (innerₗ H) h (ε + εy) xNext :=
    mem_epsSubdifferential_of_neg_le_dcStepGap hstep.2.2.1 hgap hxNext_h
  have hub := dca_step_dcStepGap_h_ub hh hty hstep hxNext_h
  exact ⟨⟨y, hy_gxNext, hy_hxNext⟩, ⟨hy_gxNext, hy_hxNext⟩, by linarith⟩

/-- **Theorem C.2(a), converse for `T_h` (`itm:criticality-app`)**: if
`y ∈ ∂_{ε + εy} h(xNext)`, then `-εy - ε ≤ dcStepGap h x xNext y`. -/
theorem dca_convergence_app_a_h_converse {g h : H → EReal} {εx εy ε : ℝ} {x y xNext : H}
    (hstep : IsApproxDCAStep g h εx εy x y xNext)
    (hy_next : y ∈ TauCeti.epsSubdifferential (innerₗ H) h (ε + εy) xNext) :
    -εy - ε ≤ dcStepGap h x xNext y := by
  have h := neg_le_dcStepGap_of_mem_epsSubdifferential_next hy_next hstep.h_ne_top
  linarith

/-- **Theorem C.2(b) (`itm:descent-app`)** for a single approximate DCA step:
`f(x) - f(xNext) = T_g(xNext) - T_h(xNext)` and
`(barRho g h tx ty / 2) * ‖x - xNext‖² - barEps εx εy tx ty ≤ f(x) - f(xNext)`. -/
theorem dca_step_descent [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    {x y xNext : H} (hstep : IsApproxDCAStep g h εx εy x y xNext)
    (hxg : g x ≠ ⊤) (hxNext_h : h xNext ≠ ⊤) :
    ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) =
        dcStepGap g x xNext y - dcStepGap h x xNext y ∧
      barRho g h tx ty / 2 * ‖x - xNext‖ ^ 2 - barEps εx εy tx ty ≤
        ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) := by
  refine ⟨(dcStepGap_sub_dcStepGap g h x xNext y).symm, ?_⟩
  rw [barRho_def, barEps_def]
  exact dcStep_descent_stronglyConvex
    (isStronglyConvexEReal_strongConvexityModulus hg.convex_epigraph)
    (isStronglyConvexEReal_strongConvexityModulus hh.convex_epigraph)
    htx.1 htx.2 hty.1 hty.2 hstep.2.2.1 (hstep.mem_epsSubdifferential_g hg) hxg hxNext_h

/-- Sequence form of **Theorem C.2(b) (`itm:descent-app`)** and **Theorem 3.1(a)**
(`itm:descent`). -/
theorem dca_convergence_app_b [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) (k : ℕ) :
    ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
        ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal) =
        dcStepGap g (xSeq k) (xSeq (k + 1)) (ySeq k) -
          dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k) ∧
      barRho g h tx ty / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2 - barEps εx εy tx ty ≤
        ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
          ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal) :=
  dca_step_descent hg hh htx hty (hseq.2 k) (hseq.g_ne_top hg k) (hseq.h_ne_top (k + 1))

/-- **Theorem 3.1(a) (`itm:descent`)**: almost-monotone one-step descent of approximate DCA. -/
theorem dca_convergence_a [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) (k : ℕ) :
    barRho g h tx ty / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2 - barEps εx εy tx ty ≤
      ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
        ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal) :=
  (dca_convergence_app_b hg hh htx hty hseq k).2

/-- **Theorem C.2(c), equivalence (`itm:convergence-app`)**: `f(x) - f(xNext) ≤ ε` iff
`T_g(xNext) - T_h(xNext) ≤ ε`. -/
theorem dca_convergence_app_c_iff (g h : H → EReal) (x y xNext : H) (ε : ℝ) :
    ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) ≤ ε ↔
      dcStepGap g x xNext y - dcStepGap h x xNext y ≤ ε := by
  rw [dcStepGap_sub_dcStepGap]

/-- **Theorem C.2(c), forward criticality decomposition (`itm:convergence-app`)**: if
`f(x) - f(xNext) ≤ ε`, there exist `ε₁, ε₂` with `ε₁ + ε₂ = ε`, `-εx ≤ ε₁`, `-εy ≤ ε₂` such that
`x` is `(ε₁ + εx, εy)`-critical, `xNext` is `(εx, ε₂ + εy)`-critical (both witnessed by `y`), and
`(barRho g h tx ty / 2) * ‖x - xNext‖² ≤ barEps εx εy tx ty + ε`. -/
theorem dca_convergence_app_c [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty ε : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    {x y xNext : H} (hstep : IsApproxDCAStep g h εx εy x y xNext)
    (hxg : g x ≠ ⊤) (hxNext_h : h xNext ≠ ⊤)
    (hdesc : ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) ≤ ε) :
    (∃ ε₁ ε₂ : ℝ,
      ε₁ + ε₂ = ε ∧ -εx ≤ ε₁ ∧ -εy ≤ ε₂ ∧
      IsCriticalPoint g h (ε₁ + εx) εy x ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ H) g (ε₁ + εx) x ∩
        TauCeti.epsSubdifferential (innerₗ H) h εy x ∧
      IsCriticalPoint g h εx (ε₂ + εy) xNext ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ H) g εx xNext ∩
        TauCeti.epsSubdifferential (innerₗ H) h (ε₂ + εy) xNext) ∧
      barRho g h tx ty / 2 * ‖x - xNext‖ ^ 2 ≤ barEps εx εy tx ty + ε := by
  have hy_gxNext := hstep.mem_epsSubdifferential_g hg
  have hg_lb : -εx ≤ dcStepGap g x xNext y :=
    neg_le_dcStepGap_of_mem_epsSubdifferential hy_gxNext hxg
  have hh_ub : dcStepGap h x xNext y ≤ εy :=
    dcStepGap_le_of_mem_epsSubdifferential hstep.2.2.1 hxNext_h
  have hgap_sub : dcStepGap g x xNext y - dcStepGap h x xNext y ≤ ε :=
    (dca_convergence_app_c_iff g h x y xNext ε).1 hdesc
  let ε₁ : ℝ := dcStepGap g x xNext y
  let ε₂ : ℝ := ε - dcStepGap g x xNext y
  have hε₂_ge : -ε₂ ≤ dcStepGap h x xNext y := by dsimp only [ε₂]; linarith
  obtain ⟨hcrit1, hinter1, _⟩ := dca_convergence_app_a_g_crit hg htx hstep hxg (le_refl ε₁)
  obtain ⟨hcrit2, hinter2, _⟩ := dca_convergence_app_a_h_crit hg hh hty hstep hxNext_h hε₂_ge
  have hnorm : barRho g h tx ty / 2 * ‖x - xNext‖ ^ 2 ≤ barEps εx εy tx ty + ε := by
    have hd := (dca_step_descent hg hh htx hty hstep hxg hxNext_h).2
    linarith
  exact ⟨⟨ε₁, ε₂, by dsimp only [ε₁, ε₂]; ring, hg_lb, by dsimp only [ε₂]; linarith,
    hcrit1, hinter1, hcrit2, hinter2⟩, hnorm⟩

/-- **Theorem C.2(c), converse (`itm:convergence-app`)**: if `x ∈ ∂_{εx + ε₁} g⋆(y)` and
`y ∈ ∂_{εy + ε₂} h(xNext)` with `ε₁ + ε₂ = ε`, then both `T_g(xNext) - T_h(xNext)` and
`f(x) - f(xNext)` are bounded above by `εx + εy + ε`. -/
theorem dca_convergence_app_c_converse [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {εx εy ε₁ ε₂ ε : ℝ} (hsum : ε₁ + ε₂ = ε)
    {x y xNext : H} (hstep : IsApproxDCAStep g h εx εy x y xNext)
    (hx_dual : x ∈ TauCeti.epsSubdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) g) (εx + ε₁) y)
    (hy_next : y ∈ TauCeti.epsSubdifferential (innerₗ H) h (εy + ε₂) xNext) :
    dcStepGap g x xNext y - dcStepGap h x xNext y ≤ εx + εy + ε ∧
      ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) ≤ εx + εy + ε := by
  have hg_ub : dcStepGap g x xNext y ≤ εx + ε₁ := by
    rw [add_comm εx ε₁] at hx_dual
    exact dca_convergence_app_a_g_converse hg hstep hx_dual
  have hh_lb : -εy - ε₂ ≤ dcStepGap h x xNext y := by
    rw [add_comm εy ε₂] at hy_next
    exact dca_convergence_app_a_h_converse hstep hy_next
  have h1 : dcStepGap g x xNext y - dcStepGap h x xNext y ≤ εx + εy + ε := by linarith
  exact ⟨h1, (dca_convergence_app_c_iff g h x y xNext _).2 h1⟩

/-- **Theorem 3.1(b) (`itm:convergence`)** for a single approximate DCA step: if
`f(x) - f(xNext) ≤ ε`, then setting `ε' = ε + εx + εy`, `x` is `(ε', εy)`-critical, `xNext` is
`(εx, ε')`-critical (both witnessed by `y`), and
`(barRho g h tx ty / 2) * ‖x - xNext‖² ≤ barEps εx εy tx ty + ε`. -/
theorem dca_step_convergence_b [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty ε : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    {x y xNext : H} (hstep : IsApproxDCAStep g h εx εy x y xNext)
    (hxg : g x ≠ ⊤) (hxNext_h : h xNext ≠ ⊤)
    (hdesc : ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) ≤ ε) :
    let ε' : ℝ := ε + εx + εy
    IsCriticalPoint g h ε' εy x ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ H) g ε' x ∩
        TauCeti.epsSubdifferential (innerₗ H) h εy x ∧
      IsCriticalPoint g h εx ε' xNext ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ H) g εx xNext ∩
        TauCeti.epsSubdifferential (innerₗ H) h ε' xNext ∧
      barRho g h tx ty / 2 * ‖x - xNext‖ ^ 2 ≤ barEps εx εy tx ty + ε := by
  have hy_gxNext := hstep.mem_epsSubdifferential_g hg
  obtain ⟨hc1, hc2, hyg, hyh⟩ :=
    isCriticalPoint_of_dcStep_descent_le hstep.2.2.1 hy_gxNext hxg hxNext_h hdesc
  have hd := (dca_step_descent hg hh htx hty hstep hxg hxNext_h).2
  exact ⟨hc1, ⟨hyg, hstep.2.2.1⟩, hc2, ⟨hy_gxNext, hyh⟩, by linarith⟩

/-- Sequence form of **Theorem 3.1(b) (`itm:convergence`)**. -/
theorem dca_convergence_b [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty ε : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) (k : ℕ)
    (hdesc : ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
      ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal) ≤ ε) :
    let ε' : ℝ := ε + εx + εy
    IsCriticalPoint g h ε' εy (xSeq k) ∧
      ySeq k ∈ TauCeti.epsSubdifferential (innerₗ H) g ε' (xSeq k) ∩
        TauCeti.epsSubdifferential (innerₗ H) h εy (xSeq k) ∧
      IsCriticalPoint g h εx ε' (xSeq (k + 1)) ∧
      ySeq k ∈ TauCeti.epsSubdifferential (innerₗ H) g εx (xSeq (k + 1)) ∩
        TauCeti.epsSubdifferential (innerₗ H) h ε' (xSeq (k + 1)) ∧
      barRho g h tx ty / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤ barEps εx εy tx ty + ε :=
  dca_step_convergence_b hg hh htx hty (hseq.2 k) (hseq.g_ne_top hg k)
    (hseq.h_ne_top (k + 1)) hdesc

private lemma inf'_range_le_avg {K : ℕ} (hK : 0 < K) (u : ℕ → ℝ) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') u ≤
      (∑ k ∈ Finset.range K, u k) / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  rw [le_div_iff₀ hK_pos]
  let m := (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') u
  calc
    m * (K : ℝ) = ∑ _k ∈ Finset.range K, m := by
      simp [Finset.sum_const, Finset.card_range, mul_comm]
    _ ≤ ∑ k ∈ Finset.range K, u k :=
      Finset.sum_le_sum fun k hk ↦ Finset.inf'_le u hk

/-- **Theorem C.2(d) (`itm:obj-rate-app`)** and **Theorem 3.1(c) (`itm:obj-rate`)**: for `0 < K`
and any lower bound `fStar ≤ f(x^K)` (in particular `fStar = inf_x f(x)`),
`min_{0 ≤ k < K} (T_g(x^{k+1}) - T_h(x^{k+1})) = min_{0 ≤ k < K} (f(x^k) - f(x^{k+1})) ≤
  (f(x^0) - fStar) / K`. -/
theorem dca_convergence_app_d {g h : H → EReal} (xSeq ySeq : ℕ → H) {K : ℕ} (hK : 0 < K)
    {fStar : ℝ} (hfStar : fStar ≤ (g (xSeq K)).toReal - (h (xSeq K)).toReal) :
    let hne := Finset.nonempty_range_iff.2 hK.ne'
    (Finset.range K).inf' hne
        (fun k ↦ dcStepGap g (xSeq k) (xSeq (k + 1)) (ySeq k) -
          dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k)) =
      (Finset.range K).inf' hne
        (fun k ↦ ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
          ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal)) ∧
      (Finset.range K).inf' hne
        (fun k ↦ ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
          ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal)) ≤
        ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) := by
  intro hne
  let φ : ℕ → ℝ := fun k ↦ (g (xSeq k)).toReal - (h (xSeq k)).toReal
  have heq : (fun k ↦ dcStepGap g (xSeq k) (xSeq (k + 1)) (ySeq k) -
      dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k)) = fun k ↦ φ k - φ (k + 1) :=
    funext fun k ↦ dcStepGap_sub_dcStepGap g h (xSeq k) (xSeq (k + 1)) (ySeq k)
  refine ⟨by simp only [heq, φ], ?_⟩
  calc
    (Finset.range K).inf' hne (fun k ↦ φ k - φ (k + 1)) ≤
        (∑ k ∈ Finset.range K, (φ k - φ (k + 1))) / (K : ℝ) :=
      inf'_range_le_avg hK (fun k ↦ φ k - φ (k + 1))
    _ = (φ 0 - φ K) / (K : ℝ) := by rw [Finset.sum_range_sub' φ K]
    _ ≤ (φ 0 - fStar) / (K : ℝ) := by
      gcongr

/-- **Theorem 3.1(c) (`itm:obj-rate`)**: existence of an iterate `k < K` achieving the `O(1 / K)`
objective-decrease rate `(f(x^0) - fStar) / K`. -/
theorem dca_convergence_c {g h : H → EReal} (xSeq : ℕ → H) {K : ℕ} (hK : 0 < K)
    {fStar : ℝ} (hfStar : fStar ≤ (g (xSeq K)).toReal - (h (xSeq K)).toReal) :
    ∃ k < K,
      ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
        ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) := by
  have hne := Finset.nonempty_range_iff.2 hK.ne'
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun k ↦ ((g (xSeq k)).toReal - (h (xSeq k)).toReal) -
      ((g (xSeq (k + 1))).toReal - (h (xSeq (k + 1))).toReal))
  exact ⟨k, Finset.mem_range.1 hk,
    hmin ▸ (dca_convergence_app_d xSeq (fun _ ↦ 0) hK hfStar).2⟩

/-- **Theorem C.2(e) (`itm:iterates-rate-app`)** and **Theorem 3.1(d) (`itm:iterates-rate`)**:
for `tx, ty ∈ (0, 1]` with `0 < barRho g h tx ty`, `0 < K`, and `fStar ≤ f(x^K)`,
`min_{0 ≤ k < K} ‖x^k - x^{k+1}‖ ≤ √((2 / barRho) * ((f(x^0) - fStar) / K + barEps))`. -/
theorem dca_convergence_app_e [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 0 < barRho g h tx ty) {xSeq ySeq : ℕ → H}
    (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) {K : ℕ} (hK : 0 < K)
    {fStar : ℝ} (hfStar : fStar ≤ (g (xSeq K)).toReal - (h (xSeq K)).toReal) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
        (fun k ↦ ‖xSeq k - xSeq (k + 1)‖) ≤
      Real.sqrt ((2 / barRho g h tx ty) *
        (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) +
          barEps εx εy tx ty)) := by
  obtain ⟨k, hk, hle⟩ := dca_convergence_c xSeq hK hfStar
  have hd := dca_convergence_a hg hh htx hty hseq k
  have hsq : ‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤
      (2 / barRho g h tx ty) *
        (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) +
          barEps εx εy tx ty) := by
    have hmul : barRho g h tx ty * ‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤
        2 * (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) +
          barEps εx εy tx ty) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
    exact hmul
  have hnorm_le : ‖xSeq k - xSeq (k + 1)‖ ≤
      Real.sqrt ((2 / barRho g h tx ty) *
        (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) +
          barEps εx εy tx ty)) :=
    Real.le_sqrt_of_sq_le hsq
  exact (Finset.inf'_le (fun j ↦ ‖xSeq j - xSeq (j + 1)‖) (Finset.mem_range.2 hk)).trans hnorm_le

/-- Existential iterate-rate form of **Theorem 3.1(d) (`itm:iterates-rate`)** under `0 < barRho`. -/
theorem dca_convergence_d [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h) {εx εy tx ty : ℝ}
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) (hty : ty ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 0 < barRho g h tx ty) {xSeq ySeq : ℕ → H}
    (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) {K : ℕ} (hK : 0 < K)
    {fStar : ℝ} (hfStar : fStar ≤ (g (xSeq K)).toReal - (h (xSeq K)).toReal) :
    ∃ k < K, ‖xSeq k - xSeq (k + 1)‖ ≤
      Real.sqrt ((2 / barRho g h tx ty) *
        (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) +
          barEps εx εy tx ty)) := by
  have hne := Finset.nonempty_range_iff.2 hK.ne'
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ ‖xSeq j - xSeq (j + 1)‖)
  exact ⟨k, Finset.mem_range.1 hk,
    hmin ▸ dca_convergence_app_e hg hh htx hty hρ hseq hK hfStar⟩

/-- Automatic `Set.Ioo 0 1` corollary of **Theorem 3.1(d) (`itm:iterates-rate`)** when
`0 < strongConvexityModulus g + strongConvexityModulus h`. -/
theorem dca_convergence_d_Ioo [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h)
    (hpos : 0 < strongConvexityModulus g + strongConvexityModulus h)
    {εx εy tx ty : ℝ} (htx : tx ∈ Set.Ioo (0 : ℝ) 1) (hty : ty ∈ Set.Ioo (0 : ℝ) 1)
    {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) {K : ℕ} (hK : 0 < K)
    {fStar : ℝ} (hfStar : fStar ≤ (g (xSeq K)).toReal - (h (xSeq K)).toReal) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
        (fun k ↦ ‖xSeq k - xSeq (k + 1)‖) ≤
      Real.sqrt ((2 / barRho g h tx ty) *
        (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) +
          barEps εx εy tx ty)) :=
  dca_convergence_app_e hg hh ⟨htx.1, htx.2.le⟩ ⟨hty.1, hty.2.le⟩
    (barRho_pos_of_mem_Ioo hpos htx hty) hseq hK hfStar

/-- **Weaker non-criticality rate on `T_g` (`appendix-proofs.tex:183-184`)**:
`min_{0 ≤ k < K} T_g(x^{k+1}) ≤ (f(x^0) - fStar) / K + εy`. -/
theorem dca_dcStepGap_g_inf_le {g h : H → EReal} {εx εy : ℝ}
    {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq) {K : ℕ} (hK : 0 < K)
    {fStar : ℝ} (hfStar : fStar ≤ (g (xSeq K)).toReal - (h (xSeq K)).toReal) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
        (fun k ↦ dcStepGap g (xSeq k) (xSeq (k + 1)) (ySeq k)) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) + εy := by
  obtain ⟨k, hk, hle⟩ := dca_convergence_c xSeq hK hfStar
  have hh_ub : dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k) ≤ εy :=
    dcStepGap_le_of_mem_epsSubdifferential (hseq.2 k).2.2.1 (hseq.h_ne_top (k + 1))
  have hsub := dcStepGap_sub_dcStepGap g h (xSeq k) (xSeq (k + 1)) (ySeq k)
  have hgk : dcStepGap g (xSeq k) (xSeq (k + 1)) (ySeq k) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) + εy := by linarith
  exact (Finset.inf'_le _ (Finset.mem_range.2 hk)).trans hgk

/-- **Weaker non-criticality rate on `-T_h` (`appendix-proofs.tex:183-184`)**:
`min_{0 ≤ k < K} (-T_h(x^{k+1})) ≤ (f(x^0) - fStar) / K + εx` (giving `(f(x^0) - fStar) / (K - 1)
+ εx` when re-indexed over `1 ≤ k < K`). -/
theorem dca_neg_dcStepGap_h_inf_le [CompleteSpace H] {g h : H → EReal} (hg : TauCeti.InGamma0 g)
    {εx εy : ℝ} {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h εx εy xSeq ySeq)
    {K : ℕ} (hK : 0 < K)
    {fStar : ℝ} (hfStar : fStar ≤ (g (xSeq K)).toReal - (h (xSeq K)).toReal) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
        (fun k ↦ -dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k)) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) + εx := by
  obtain ⟨k, hk, hle⟩ := dca_convergence_c xSeq hK hfStar
  have hg_lb : -εx ≤ dcStepGap g (xSeq k) (xSeq (k + 1)) (ySeq k) :=
    neg_le_dcStepGap_of_mem_epsSubdifferential ((hseq.2 k).mem_epsSubdifferential_g hg)
      (hseq.g_ne_top hg k)
  have hsub := dcStepGap_sub_dcStepGap g h (xSeq k) (xSeq (k + 1)) (ySeq k)
  have hhk : -dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal - fStar) / (K : ℝ) + εx := by linarith
  exact (Finset.inf'_le _ (Finset.mem_range.2 hk)).trans hhk

/-- Exact criticality of `xSeq (k + 1)` when `εx = εy = 0` and
`min (T_g(x^{k+2})) (-T_h(x^{k+1})) ≤ 0` (`appendix-proofs.tex:183`). -/
theorem dca_critical_of_min_dcStepGap_nonpos [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) (hh : TauCeti.InGamma0 h)
    {xSeq ySeq : ℕ → H} (hseq : IsApproxDCASeq g h 0 0 xSeq ySeq) (k : ℕ)
    (hmin : min (dcStepGap g (xSeq (k + 1)) (xSeq (k + 2)) (ySeq (k + 1)))
      (-dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k)) ≤ 0) :
    IsCriticalPoint g h 0 0 (xSeq (k + 1)) := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rcases min_le_iff.1 hmin with hg0 | hh0
  · have hc := (dca_convergence_app_a_g_crit hg h1 (hseq.2 (k + 1))
      (hseq.g_ne_top hg (k + 1)) hg0).1
    simpa only [add_zero] using hc
  · have hh0' : -0 ≤ dcStepGap h (xSeq k) (xSeq (k + 1)) (ySeq k) := by linarith
    have hc := (dca_convergence_app_a_h_crit hg hh h1 (hseq.2 k)
      (hseq.h_ne_top (k + 1)) hh0').1
    simpa only [add_zero] using hc

end GeneralApproximateDCA

/-! ### Corollary 3.2 (`corr:LocMinDCA`): discrete local minimality from DCA -/

section DSLocalMinimality

variable {E : Type*} [Fintype E]

private lemma antitone_indicatorLp_chainPrefix [DecidableEq E] (σ : Fin (Fintype.card E) ≃ E)
    (ℓ : Fin (Fintype.card E + 1)) :
    Antitone ((indicatorLp (chainPrefix σ ℓ)).ofLp ∘ σ) := by
  intro i j hij
  simp only [Function.comp_apply, indicatorLp_ofLp]
  by_cases hj : σ j ∈ chainPrefix σ ℓ
  · have hj_lt : j.val < ℓ.val := by
      simpa only [mem_chainPrefix_iff, σ.symm_apply_apply] using hj
    have hi : σ i ∈ chainPrefix σ ℓ := by
      rw [mem_chainPrefix_iff, σ.symm_apply_apply]
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj_lt
    simp [hi, hj]
  · by_cases hi : σ i ∈ chainPrefix σ ℓ <;> simp [hi, hj]

/-- **Corollary 3.2(a) (`corr:LocMinDCA`, `itm:noPerms`, `DSviaDCA.tex:98-108`)**: for normalized
submodular `G, H : Finset E → ℝ`, `0 ≤ ρ`, `0 ≤ εx`, an integral iterate `x = indicatorLp X`,
permutation `σ` sorting `x.ofLp` nonincreasingly, greedy subgradient
`y = WithLp.toLp 2 (greedyVec H σ) + ρ • x`, and `xNext ∈ ∂_{εx} (dsG G ρ)⋆(y)`, if
`(dsF G H x).toReal - (dsF G H xNext).toReal ≤ ε`, then
`G X - H X ≤ (G (chainPrefix σ ℓ) - H (chainPrefix σ ℓ)) +
  epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)` for every prefix index `ℓ`. -/
theorem corr_locMinDCA_chain [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx ε : ℝ} (hρ : 0 ≤ ρ) (hεx : 0 ≤ εx)
    {X : Finset E} {σ : Fin (Fintype.card E) ≃ E}
    (hxσ : Antitone ((indicatorLp X).ofLp ∘ σ))
    {xNext : EuclideanSpace ℝ E}
    (hxNext : xNext ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx
      (WithLp.toLp 2 (greedyVec H σ) + ρ • indicatorLp X))
    (hdesc : (dsF G H (indicatorLp X)).toReal - (dsF G H xNext).toReal ≤ ε)
    (ℓ : Fin (Fintype.card E + 1)) :
    G X - H X ≤
      (G (chainPrefix σ ℓ) - H (chainPrefix σ ℓ)) +
        epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx) := by
  let x : EuclideanSpace ℝ E := indicatorLp X
  let y : EuclideanSpace ℝ E := WithLp.toLp 2 (greedyVec H σ) + ρ • x
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x :=
    greedyVec_add_smul_mem_subdifferential_dsH hH0 hH hρ x hxσ
  have hy_eps : y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) 0 x := by
    rwa [TauCeti.epsSubdifferential_zero]
  have hstep : IsApproxDCAStep (dsG G ρ) (dsH H ρ) εx 0 x y xNext :=
    ⟨hεx, le_rfl, hy_eps, hxNext⟩
  have hx_mem : x ∈ hypercubeSet E := indicatorLp_mem_hypercubeSet X
  have hxNext_mem : xNext ∈ hypercubeSet E :=
    dsG_ne_top_iff.1 (hstep.g_next_ne_top (inGamma0_dsG hG0 hG hρ))
  have hdesc_gh : ((dsG G ρ x).toReal - (dsH H ρ x).toReal) -
      ((dsG G ρ xNext).toReal - (dsH H ρ xNext).toReal) ≤ ε := by
    rwa [← dsF_toReal_eq_sub ρ hx_mem, ← dsF_toReal_eq_sub ρ hxNext_mem]
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hy_gx : y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (dsG G ρ) (ε + εx) x := by
    have hc := (dca_step_convergence_b (inGamma0_dsG hG0 hG hρ) (inGamma0_dsH hH0 hH hρ)
      h1 h1 hstep (dsG_ne_top_iff.2 hx_mem) (dsH_ne_top H ρ xNext) hdesc_gh).2.1.1
    simpa only [add_zero] using hc
  have hreg := mem_epsSubdifferential_dsG0_of_dsG hG0 hG hρ hy_gx
  have hysub_eq : y - ρ • x = WithLp.toLp 2 (greedyVec H σ) := add_sub_cancel_right _ _
  rw [hysub_eq] at hreg
  let z : EuclideanSpace ℝ E := indicatorLp (chainPrefix σ ℓ)
  let hL : EuclideanSpace ℝ E → EReal := fun u ↦ ((lovaszExtension H u.ofLp : ℝ) : EReal)
  have hz_sub : WithLp.toLp 2 (greedyVec H σ) ∈
      TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) hL 0 z := by
    rw [TauCeti.epsSubdifferential_zero]
    exact (greedyVec_mem_subdifferential_lovaszExtension_euclidean hH0 hH z
      (antitone_indicatorLp_chainPrefix σ ℓ)).2.2
  have hopt := localOptCondition_inter (add_zero _) ⟨WithLp.toLp 2 (greedyVec H σ), hreg, hz_sub⟩
    (EReal.coe_ne_top _) (dsG0_ne_top_iff.2 (indicatorLp_mem_hypercubeSet _))
  simpa only [x, z, hL, dsG0_of_mem hx_mem,
    dsG0_of_mem (indicatorLp_mem_hypercubeSet (chainPrefix σ ℓ)), EReal.toReal_coe,
    lovaszExtension_indicatorLp_of_map_empty hG0,
    lovaszExtension_indicatorLp_of_map_empty hH0] using hopt

/-- A family of `|E|` permutations `σFam : E → (Fin |E| ≃ E)` adapted to `X : Finset E`
(`DSviaDCA.tex:111`, `appendix-proofs.tex:235`): every `σFam i` sorts `(indicatorLp X).ofLp`
nonincreasingly, removes `i ∈ X` at prefix `|X| - 1`, and inserts `i ∉ X` at prefix `|X| + 1`. -/
def IsNeighborPermFamily [DecidableEq E] (X : Finset E)
    (σFam : E → (Fin (Fintype.card E) ≃ E)) : Prop :=
  (∀ i : E, Antitone ((indicatorLp X).ofLp ∘ σFam i)) ∧
    (∀ i ∈ X, ∃ hlt : X.card - 1 < Fintype.card E + 1,
      chainPrefix (σFam i) ⟨X.card - 1, hlt⟩ = X.erase i) ∧
    (∀ i : E, i ∉ X → ∃ hlt : X.card + 1 < Fintype.card E + 1,
      chainPrefix (σFam i) ⟨X.card + 1, hlt⟩ = insert i X)

/-- Definitional unfolding of `IsNeighborPermFamily`. -/
theorem isNeighborPermFamily_def [DecidableEq E] (X : Finset E)
    (σFam : E → (Fin (Fintype.card E) ≃ E)) :
    IsNeighborPermFamily X σFam ↔
      (∀ i : E, Antitone ((indicatorLp X).ofLp ∘ σFam i)) ∧
        (∀ i ∈ X, ∃ hlt : X.card - 1 < Fintype.card E + 1,
          chainPrefix (σFam i) ⟨X.card - 1, hlt⟩ = X.erase i) ∧
        (∀ i : E, i ∉ X → ∃ hlt : X.card + 1 < Fintype.card E + 1,
          chainPrefix (σFam i) ⟨X.card + 1, hlt⟩ = insert i X) := by
  rfl

@[simp, grind =]
theorem isNeighborPermFamily_iff [DecidableEq E] {X : Finset E}
    {σFam : E → (Fin (Fintype.card E) ≃ E)} :
    IsNeighborPermFamily X σFam ↔
      (∀ i : E, Antitone ((indicatorLp X).ofLp ∘ σFam i)) ∧
        (∀ i ∈ X, ∃ hlt : X.card - 1 < Fintype.card E + 1,
          chainPrefix (σFam i) ⟨X.card - 1, hlt⟩ = X.erase i) ∧
        (∀ i : E, i ∉ X → ∃ hlt : X.card + 1 < Fintype.card E + 1,
          chainPrefix (σFam i) ⟨X.card + 1, hlt⟩ = insert i X) := by
  rfl

/-- **Existence of the `|E|`-permutation family (`DSviaDCA.tex:111`, `appendix-proofs.tex:235`)**:
every subset `X : Finset E` admits an `E`-indexed permutation family `σFam` satisfying
`IsNeighborPermFamily X σFam`. -/
theorem exists_permFamily_indicatorLp [DecidableEq E] (X : Finset E) :
    ∃ σFam : E → (Fin (Fintype.card E) ≃ E), IsNeighborPermFamily X σFam := by
  let x : E → ℝ := (indicatorLp X).ofLp
  let s : E → E → ℝ := fun i e ↦ if e = i then (if i ∈ X then (-1 : ℝ) else 1) else 0
  let σFam : E → (Fin (Fintype.card E) ≃ E) := fun i ↦
    (exists_equiv_antitone_tieBreak x (s i)).choose
  have hspec : ∀ i : E, Antitone (x ∘ σFam i) ∧
      ∀ a b, a ≤ b → x (σFam i a) = x (σFam i b) → s i (σFam i b) ≤ s i (σFam i a) :=
    fun i ↦ (exists_equiv_antitone_tieBreak x (s i)).choose_spec
  have hprefX : ∀ i : E,
      chainPrefix (σFam i) ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩ = X := by
    intro i
    obtain ⟨hk, heq⟩ := chainPrefix_eq_of_gt (σFam i) x (hspec i).1 X (fun a ha b hb ↦ by
      simp [x, indicatorLp_ofLp, ha, hb])
    exact heq
  refine ⟨σFam, fun i ↦ (hspec i).1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hpos : 0 < X.card := Finset.card_pos.2 ⟨i, hi⟩
    have hcard_le : X.card ≤ Fintype.card E := Finset.card_le_univ X
    let m : Fin (Fintype.card E) := ⟨X.card - 1, by omega⟩
    refine ⟨by omega, ?_⟩
    have hi_pref : i ∈ chainPrefix (σFam i)
        ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩ := (hprefX i).symm ▸ hi
    have hk_lt : ((σFam i).symm i).val < X.card := mem_chainPrefix_iff.1 hi_pref
    have hk_le_m : (σFam i).symm i ≤ m := Fin.le_iff_val_le_val.2 (by dsimp [m]; omega)
    have hm_mem : σFam i m ∈ X := by
      rw [← hprefX i, mem_chainPrefix_iff, (σFam i).symm_apply_apply]
      dsimp [m]; omega
    have hx_eq : x (σFam i ((σFam i).symm i)) = x (σFam i m) := by
      rw [(σFam i).apply_symm_apply]
      simp [x, indicatorLp_ofLp, hi, hm_mem]
    have htie := (hspec i).2 ((σFam i).symm i) m hk_le_m hx_eq
    rw [(σFam i).apply_symm_apply] at htie
    have hσm_eq : σFam i m = i := by by_contra hne; simp [s, hi, hne] at htie; linarith
    have hsucc : m.succ = ⟨X.card, Nat.lt_succ_of_le hcard_le⟩ := by ext; dsimp [m]; omega
    have hins : X = insert i (chainPrefix (σFam i) m.castSucc) := by
      rw [← hprefX i, ← hsucc, chainPrefix_succ, hσm_eq]
    have hnot : i ∉ chainPrefix (σFam i) m.castSucc := by
      simpa only [hσm_eq] using notMem_chainPrefix_castSucc (σFam i) m
    have herase : X.erase i = chainPrefix (σFam i) m.castSucc := by
      conv_lhs => rw [hins]
      exact Finset.erase_insert hnot
    exact herase.symm
  · have hsub : X ⊆ Finset.univ.erase i := fun e he ↦
      Finset.mem_erase.2 ⟨fun hei ↦ hi (hei ▸ he), Finset.mem_univ e⟩
    have hcard_lt : X.card < Fintype.card E := by
      have hle := Finset.card_le_card hsub
      have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨i⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hle; omega
    let m : Fin (Fintype.card E) := ⟨X.card, hcard_lt⟩
    refine ⟨Nat.add_lt_add_right hcard_lt 1, ?_⟩
    have hi_not : i ∉ chainPrefix (σFam i)
        ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩ := by rwa [hprefX i]
    have hm_le_k : m ≤ (σFam i).symm i := by
      rw [mem_chainPrefix_iff, not_lt] at hi_not; exact Fin.le_iff_val_le_val.2 hi_not
    have hm_not : σFam i m ∉ X := by
      rw [← hprefX i, mem_chainPrefix_iff, (σFam i).symm_apply_apply]; dsimp [m]; omega
    have hx_eq : x (σFam i m) = x (σFam i ((σFam i).symm i)) := by
      rw [(σFam i).apply_symm_apply]; simp [x, indicatorLp_ofLp, hi, hm_not]
    have htie := (hspec i).2 m ((σFam i).symm i) hm_le_k hx_eq
    rw [(σFam i).apply_symm_apply] at htie
    have hσm_eq : σFam i m = i := by by_contra hne; simp [s, hi, hne] at htie; linarith
    have hcast : m.castSucc = ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩ := rfl
    have hsucc : (⟨X.card + 1, Nat.add_lt_add_right hcard_lt 1⟩ : Fin (Fintype.card E + 1)) =
        m.succ := rfl
    rw [hsucc, chainPrefix_succ, hσm_eq, hcast, hprefX i]

/-- **Corollary 3.2(b) (`corr:LocMinDCA`, `itm:Perms`, `DSviaDCA.tex:110-114`)**: given an
`X`-adapted permutation family `σFam` (`IsNeighborPermFamily X σFam`), candidate iterates
`xCand i ∈ ∂_{εx} (dsG G ρ)⋆(y_{σFam i})`, and `xNext` satisfying
`∀ i, (dsF G H xNext).toReal ≤ (dsF G H (xCand i)).toReal`, if
`(dsF G H (indicatorLp X)).toReal - (dsF G H xNext).toReal ≤ ε` (`0 ≤ ε`), then the chain bound
holds along every `σFam i` and `X` is an `epsRegBound ρ (√|E|) (ε + εx)`-local minimum of
`S ↦ G S - H S`. -/
theorem corr_locMinDCA_perms [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx ε : ℝ} (hρ : 0 ≤ ρ) (hεx : 0 ≤ εx) (hε : 0 ≤ ε)
    {X : Finset E} {σFam : E → (Fin (Fintype.card E) ≃ E)}
    (hσFam : IsNeighborPermFamily X σFam)
    {xCand : E → EuclideanSpace ℝ E}
    (hxCand : ∀ i : E, xCand i ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx
      (WithLp.toLp 2 (greedyVec H (σFam i)) + ρ • indicatorLp X))
    {xNext : EuclideanSpace ℝ E}
    (hmin : ∀ i : E, (dsF G H xNext).toReal ≤ (dsF G H (xCand i)).toReal)
    (hdesc : (dsF G H (indicatorLp X)).toReal - (dsF G H xNext).toReal ≤ ε) :
    (∀ i : E, ∀ ℓ : Fin (Fintype.card E + 1),
      G X - H X ≤ (G (chainPrefix (σFam i) ℓ) - H (chainPrefix (σFam i) ℓ)) +
        epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)) ∧
      IsEpsLocalMin (fun S ↦ G S - H S)
        (epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)) X := by
  have hchain : ∀ i : E, ∀ ℓ : Fin (Fintype.card E + 1),
      G X - H X ≤ (G (chainPrefix (σFam i) ℓ) - H (chainPrefix (σFam i) ℓ)) +
        epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx) := fun i ℓ ↦
    corr_locMinDCA_chain hG0 hG hH0 hH hρ hεx (hσFam.1 i) (hxCand i) (by linarith [hmin i]) ℓ
  refine ⟨hchain, isEpsLocalMin_iff.2
    ⟨epsRegBound_nonneg hρ (Real.sqrt_nonneg _) (add_nonneg hε hεx),
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · obtain ⟨hlt, hpref⟩ := hσFam.2.2 i hi; simpa only [hpref] using hchain i ⟨X.card + 1, hlt⟩
  · obtain ⟨hlt, hpref⟩ := hσFam.2.1 i hi; simpa only [hpref] using hchain i ⟨X.card - 1, hlt⟩

end DSLocalMinimality

/-! ### Algorithm 2 (`alg:DCASetwithLocalMinCheck`) and Proposition C.4 -/

section RestartingDCA

variable {E : Type*} [Fintype E]

/-- One non-terminating step from `x` to `xOut` in **Algorithm 2
(`alg:DCASetwithLocalMinCheck`, `appendix-proofs.tex:245-261`)**: compute `y ∈ ∂ (dsH H ρ)(x)` and
`xRaw ∈ ∂_{εx} (dsG G ρ)⋆(y)`; either `f(x) - f(xRaw) > ε` and `xOut = xRaw`, or
`f(x) - f(xRaw) ≤ ε`, `XRaw = roundSet (G - H) xRaw` is not an `ε'`-local minimum of `G - H`, and
`xOut = indicatorLp XHat` where `XHat` minimizes `G - H` over `{Z | |Z ∆ XRaw| = 1}`. -/
def IsLocalMinCheckStep [DecidableEq E] (G H : Finset E → ℝ) (ρ ε ε' εx : ℝ)
    (x xOut : EuclideanSpace ℝ E) : Prop :=
  x ∈ hypercubeSet E ∧
    ∃ y xRaw : EuclideanSpace ℝ E,
      y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x ∧
      xRaw ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx y ∧
      ((ε < (dsF G H x).toReal - (dsF G H xRaw).toReal ∧ xOut = xRaw) ∨
        ((dsF G H x).toReal - (dsF G H xRaw).toReal ≤ ε ∧
          let F : Finset E → ℝ := fun S ↦ G S - H S
          let XRaw : Finset E := roundSet F xRaw
          ¬ IsEpsLocalMin F ε' XRaw ∧
            ∃ XHat : Finset E,
              (symmDiff XHat XRaw).card = 1 ∧
              (∀ Z : Finset E, (symmDiff Z XRaw).card = 1 → F XHat ≤ F Z) ∧
              xOut = indicatorLp XHat))

/-- Definitional unfolding of `IsLocalMinCheckStep`. -/
theorem isLocalMinCheckStep_def [DecidableEq E] (G H : Finset E → ℝ) (ρ ε ε' εx : ℝ)
    (x xOut : EuclideanSpace ℝ E) :
    IsLocalMinCheckStep G H ρ ε ε' εx x xOut ↔
      x ∈ hypercubeSet E ∧
        ∃ y xRaw : EuclideanSpace ℝ E,
          y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x ∧
          xRaw ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx y ∧
          ((ε < (dsF G H x).toReal - (dsF G H xRaw).toReal ∧ xOut = xRaw) ∨
            ((dsF G H x).toReal - (dsF G H xRaw).toReal ≤ ε ∧
              let F : Finset E → ℝ := fun S ↦ G S - H S
              let XRaw : Finset E := roundSet F xRaw
              ¬ IsEpsLocalMin F ε' XRaw ∧
                ∃ XHat : Finset E,
                  (symmDiff XHat XRaw).card = 1 ∧
                  (∀ Z : Finset E, (symmDiff Z XRaw).card = 1 → F XHat ≤ F Z) ∧
                  xOut = indicatorLp XHat)) := by
  rfl

/-- Every non-terminating step of Algorithm 2 stays in `hypercubeSet E` and strictly reduces
`dsF G H` by more than `ε` (`appendix-proofs.tex:270-278`). -/
theorem IsLocalMinCheckStep.strict_descent [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε ε' εx : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hεx : 0 ≤ εx) (hε' : ε + εx ≤ ε')
    {x xOut : EuclideanSpace ℝ E} (hstep : IsLocalMinCheckStep G H ρ ε ε' εx x xOut) :
    xOut ∈ hypercubeSet E ∧ ε < (dsF G H x).toReal - (dsF G H xOut).toReal := by
  rcases isLocalMinCheckStep_def G H ρ ε ε' εx x xOut |>.1 hstep with
    ⟨hx, y, xRaw, hy_sub, hxRaw, hbranch⟩
  have hy_eps : y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) 0 x := by
    rwa [TauCeti.epsSubdifferential_zero]
  have hdca : IsApproxDCAStep (dsG G ρ) (dsH H ρ) εx 0 x y xRaw := ⟨hεx, le_rfl, hy_eps, hxRaw⟩
  have hxRaw_mem : xRaw ∈ hypercubeSet E :=
    dsG_ne_top_iff.1 (hdca.g_next_ne_top (inGamma0_dsG hG0 hG hρ))
  rcases hbranch with ⟨hgt, rfl⟩ | ⟨_hle, hnotLoc, XHat, _hsd, hmin, rfl⟩
  · exact ⟨hxRaw_mem, hgt⟩
  · refine ⟨indicatorLp_mem_hypercubeSet XHat, ?_⟩
    let F : Finset E → ℝ := fun S ↦ G S - H S
    let XRaw : Finset E := roundSet F xRaw
    have hF0 : F ∅ = 0 := by simp [F, hG0, hH0]
    rw [isEpsLocalMin_iff_symmDiff_card_eq_one, not_and, not_forall] at hnotLoc
    obtain ⟨Y, hY_not⟩ := hnotLoc (by linarith)
    rw [not_imp, not_le] at hY_not
    have hXHat_lt : F XHat < F XRaw - ε' := by linarith [hmin Y hY_not.1, hY_not.2]
    have hXHat_eq : (dsF G H (indicatorLp XHat)).toReal = F XHat := by
      rw [dsF_of_mem (indicatorLp_mem_hypercubeSet XHat), EReal.toReal_coe,
        lovaszExtension_indicatorLp_of_map_empty hG0,
        lovaszExtension_indicatorLp_of_map_empty hH0]
    have hround : F XRaw ≤ (dsF G H xRaw).toReal := by
      rw [dsF_of_mem hxRaw_mem, EReal.toReal_coe, ← lovaszExtension_sub_left]
      exact roundSet_le_lovaszExtension hF0 hxRaw_mem
    have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hd := (dca_step_descent (inGamma0_dsG hG0 hG hρ) (inGamma0_dsH hH0 hH hρ)
      h1 h1 hdca (dsG_ne_top_iff.2 hx) (dsH_ne_top H ρ xRaw)).2
    rw [barRho_def, barEps_def, ← dsF_toReal_eq_sub ρ hx, ← dsF_toReal_eq_sub ρ hxRaw_mem] at hd
    simp only [sub_self, mul_zero, add_zero, zero_div, zero_mul, div_one, zero_sub] at hd; linarith

/-- **Proposition C.4 (`Proposition prop:convergence-localmin`, `appendix-proofs.tex:263-279`)**:
for normalized submodular `G, H`, `0 ≤ ρ`, `0 < ε`, `0 ≤ εx`, and `ε + εx ≤ ε'`, if Algorithm 2
executes `K ≥ 1` non-terminating steps from `xSeq 0 ∈ hypercubeSet E`, then
`(K : ℝ) < ((dsF G H (xSeq 0)).toReal - sInf (Set.range fun S ↦ G S - H S)) / ε`
(and `K ≤ ⌊(f(x^0) - F⋆) / ε⌋₊` for every `K : ℕ`). -/
theorem prop_convergence_localmin [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε ε' εx : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hεx : 0 ≤ εx) (hε' : ε + εx ≤ ε')
    {xSeq : ℕ → EuclideanSpace ℝ E} {K : ℕ} (hK : 0 < K)
    (hsteps : ∀ k < K, IsLocalMinCheckStep G H ρ ε ε' εx (xSeq k) (xSeq (k + 1))) :
    (K : ℝ) <
      ((dsF G H (xSeq 0)).toReal - sInf (Set.range fun S : Finset E ↦ G S - H S)) / ε := by
  let F : Finset E → ℝ := fun S ↦ G S - H S
  have hF0 : F ∅ = 0 := by simp [F, hG0, hH0]
  have hdesc : ∀ k < K, xSeq (k + 1) ∈ hypercubeSet E ∧
      ε < (dsF G H (xSeq k)).toReal - (dsF G H (xSeq (k + 1))).toReal :=
    fun k hk ↦ (hsteps k hk).strict_descent hG0 hG hH0 hH hρ hε.le hεx hε'
  have hxK_mem : xSeq K ∈ hypercubeSet E := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'; exact (hdesc m (Nat.lt_succ_self m)).1
  have htel : (K : ℝ) * ε < (dsF G H (xSeq 0)).toReal - (dsF G H (xSeq K)).toReal := by
    let φ : ℕ → ℝ := fun k ↦ (dsF G H (xSeq k)).toReal
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' φ K, φ] using
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hK.ne')
        fun k hk ↦ (hdesc k (Finset.mem_range.1 hk)).2
  have hsInf_le : sInf (Set.range F) ≤ (dsF G H (xSeq K)).toReal := by
    rw [dsF_of_mem hxK_mem, EReal.toReal_coe, ← lovaszExtension_sub_left]
    exact sInf_range_le_lovaszExtension hF0 (mem_hypercubeSet_iff.1 hxK_mem)
  rw [lt_div_iff₀ hε]; linarith

/-- Floor iteration cap for Algorithm 2 (`K ≤ ⌊(f(x^0) - F⋆) / ε⌋₊` for all `K : ℕ`). -/
theorem prop_convergence_localmin_le_floor [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε ε' εx : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hεx : 0 ≤ εx) (hε' : ε + εx ≤ ε')
    {xSeq : ℕ → EuclideanSpace ℝ E} {K : ℕ}
    (hsteps : ∀ k < K, IsLocalMinCheckStep G H ρ ε ε' εx (xSeq k) (xSeq (k + 1))) :
    K ≤ Nat.floor
      (((dsF G H (xSeq 0)).toReal - sInf (Set.range fun S : Finset E ↦ G S - H S)) / ε) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact Nat.zero_le _
  · exact Nat.le_floor (prop_convergence_localmin hG0 hG hH0 hH hρ hε hεx hε' hK hsteps).le

end RestartingDCA

/-! ### DCAR (`eq:DCAround`) and Theorem C.5 (`them:convergence-round-app`) -/

section DCARSection

variable {E : Type*} [Fintype E]

/-- One iteration of **Approximate DCAR (`eq:DCAround`, `DSviaDCA.tex:155-163`)**: starting from
`x = indicatorLp X`, pick `y ∈ ∂ (dsH H ρ)(x)`, `xTilde ∈ ∂_{εx} (dsG G ρ)⋆(y)` (`0 ≤ εx`), and
round `XNext = roundSet (fun S ↦ G S - H S) xTilde`. -/
def IsApproxDCARStep [DecidableEq E] (G H : Finset E → ℝ) (ρ εx : ℝ)
    (X : Finset E) (y xTilde : EuclideanSpace ℝ E) (XNext : Finset E) : Prop :=
  0 ≤ εx ∧
    y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) (indicatorLp X) ∧
    xTilde ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx y ∧
    XNext = roundSet (fun S ↦ G S - H S) xTilde

/-- Definitional unfolding of `IsApproxDCARStep`. -/
theorem isApproxDCARStep_def [DecidableEq E] (G H : Finset E → ℝ) (ρ εx : ℝ)
    (X : Finset E) (y xTilde : EuclideanSpace ℝ E) (XNext : Finset E) :
    IsApproxDCARStep G H ρ εx X y xTilde XNext ↔
      0 ≤ εx ∧
        y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) (indicatorLp X) ∧
        xTilde ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx y ∧
        XNext = roundSet (fun S ↦ G S - H S) xTilde := by
  rfl

@[simp, grind =]
theorem isApproxDCARStep_iff [DecidableEq E] {G H : Finset E → ℝ} {ρ εx : ℝ}
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E} :
    IsApproxDCARStep G H ρ εx X y xTilde XNext ↔
      0 ≤ εx ∧
        y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) (indicatorLp X) ∧
        xTilde ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx y ∧
        XNext = roundSet (fun S ↦ G S - H S) xTilde := by
  rfl

/-- Infinite iterate sequences `(XSeq, ySeq, xTildeSeq)` generated by **Approximate DCAR
(`eq:DCAround`)** (`xTildeSeq (k + 1)` denotes `\tilde x^{k+1}`). -/
def IsApproxDCARSeq [DecidableEq E] (G H : Finset E → ℝ) (ρ εx : ℝ)
    (XSeq : ℕ → Finset E) (ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E) : Prop :=
  ∀ k : ℕ, IsApproxDCARStep G H ρ εx (XSeq k) (ySeq k) (xTildeSeq (k + 1)) (XSeq (k + 1))

/-- Definitional unfolding of `IsApproxDCARSeq`. -/
theorem isApproxDCARSeq_def [DecidableEq E] (G H : Finset E → ℝ) (ρ εx : ℝ)
    (XSeq : ℕ → Finset E) (ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E) :
    IsApproxDCARSeq G H ρ εx XSeq ySeq xTildeSeq ↔
      ∀ k : ℕ, IsApproxDCARStep G H ρ εx (XSeq k) (ySeq k) (xTildeSeq (k + 1)) (XSeq (k + 1)) := by
  rfl

@[simp, grind =]
theorem isApproxDCARSeq_iff [DecidableEq E] {G H : Finset E → ℝ} {ρ εx : ℝ}
    {XSeq : ℕ → Finset E} {ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E} :
    IsApproxDCARSeq G H ρ εx XSeq ySeq xTildeSeq ↔
      ∀ k : ℕ, IsApproxDCARStep G H ρ εx (XSeq k) (ySeq k) (xTildeSeq (k + 1)) (XSeq (k + 1)) := by
  rfl

/-- **Unconditional existence of approximate DCAR sequences (`eq:DCAround`)** from any initial set
`X₀ : Finset E` whenever `G, H` are normalized submodular, `0 ≤ ρ`, and `0 ≤ εx`. -/
theorem exists_isApproxDCARSeq [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx : ℝ} (hρ : 0 ≤ ρ) (hεx : 0 ≤ εx) (X₀ : Finset E) :
    ∃ (XSeq : ℕ → Finset E) (ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E),
      XSeq 0 = X₀ ∧ IsApproxDCARSeq G H ρ εx XSeq ySeq xTildeSeq := by
  have hone : ∀ X : Finset E, ∃ (y xTilde : EuclideanSpace ℝ E) (XNext : Finset E),
      IsApproxDCARStep G H ρ εx X y xTilde XNext := fun X ↦ by
    have hdomH : indicatorLp X ∈ domSubdiff (dsH H ρ) := by
      rw [domSubdiff_dsH_eq hH0 hH hρ]; exact Set.mem_univ _
    obtain ⟨y, hy⟩ := mem_domSubdiff_iff.1 hdomH
    have hdomG : y ∈ domSubdiff
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) := by
      rw [domSubdiff_fenchelConjugate_dsG_eq hG0 hG ρ]; exact Set.mem_univ y
    obtain ⟨xTilde, hxTilde_exact⟩ := mem_domSubdiff_iff.1 hdomG
    exact ⟨y, xTilde, roundSet (fun S ↦ G S - H S) xTilde, ⟨hεx, hy,
      TauCeti.subdifferential_subset_epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) hεx
        hxTilde_exact, rfl⟩⟩
  let XSeq : ℕ → Finset E := Nat.rec X₀ fun _ X ↦ (hone X).choose_spec.choose_spec.choose
  let xTildeSeq : ℕ → EuclideanSpace ℝ E
    | 0 => 0
    | k + 1 => (hone (XSeq k)).choose_spec.choose
  exact ⟨XSeq, fun k ↦ (hone (XSeq k)).choose, xTildeSeq, rfl,
    fun k ↦ (hone (XSeq k)).choose_spec.choose_spec.choose_spec⟩

/-- The unrounded half-step `(indicatorLp X, y, xTilde)` of DCAR is a valid `IsApproxDCAStep`
with `εy = 0`. -/
theorem IsApproxDCARStep.toIsApproxDCAStep [DecidableEq E] {G H : Finset E → ℝ} {ρ εx : ℝ}
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext) :
    IsApproxDCAStep (dsG G ρ) (dsH H ρ) εx 0 (indicatorLp X) y xTilde := by
  rcases isApproxDCARStep_iff.1 hstep with ⟨hεx, hy, hxTilde, _⟩
  exact ⟨hεx, le_rfl, by rwa [TauCeti.epsSubdifferential_zero], hxTilde⟩

/-- Every unrounded iterate `xTilde` of DCAR lies in `hypercubeSet E`. -/
theorem IsApproxDCARStep.xTilde_mem_hypercubeSet [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ εx : ℝ} (hρ : 0 ≤ ρ)
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext) :
    xTilde ∈ hypercubeSet E :=
  dsG_ne_top_iff.1 (hstep.toIsApproxDCAStep.g_next_ne_top (inGamma0_dsG hG0 hG hρ))

/-- **Theorem C.5(a), lower bound on `T_g(\tilde x^{k+1})` (`itm:criticality-round-app`)**. -/
theorem dcar_convergence_a_g_lb [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ εx tx : ℝ} (hρ : 0 ≤ ρ)
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) {X : Finset E} {y xTilde : EuclideanSpace ℝ E}
    {XNext : Finset E} (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext) :
    ρ * (1 - tx) / 2 * ‖indicatorLp X - xTilde‖ ^ 2 - εx / tx ≤
      dcStepGap (dsG G ρ) (indicatorLp X) xTilde y :=
  le_dcStepGap_of_mem_epsSubdifferential_stronglyConvex
    (isStronglyConvexEReal_dsG hG0 hG hρ) htx.1 htx.2
    (hstep.toIsApproxDCAStep.mem_epsSubdifferential_g (inGamma0_dsG hG0 hG hρ))
    (dsG_ne_top_iff.2 (indicatorLp_mem_hypercubeSet X))

/-- **Theorem C.5(a), exact upper bound on `T_h(\tilde x^{k+1})` (`itm:criticality-round-app`)**:
`T_h(\tilde x^{k+1}) ≤ -(ρ / 2) * ‖x^k - \tilde x^{k+1}‖²`. -/
theorem dcar_convergence_a_h_ub [DecidableEq E] {G H : Finset E → ℝ}
    (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H) {ρ εx : ℝ} (hρ : 0 ≤ ρ)
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext) :
    dcStepGap (dsH H ρ) (indicatorLp X) xTilde y ≤
      -(ρ / 2) * ‖indicatorLp X - xTilde‖ ^ 2 := by
  have hy := (isApproxDCARStep_iff.1 hstep).2.1
  have h := toReal_add_le_toReal_of_mem_subdifferential_stronglyConvex
    (isStronglyConvexEReal_dsH hH0 hH hρ) hy (dsH_ne_top H ρ xTilde)
  rw [← neg_sub (indicatorLp X) xTilde, inner_neg_right, norm_neg] at h
  rw [dcStepGap_def]
  linarith

/-- **Theorem C.5(a), `T_g(\tilde x^{k+1}) ≤ ε` criticality (`itm:criticality-round-app`)**. -/
theorem dcar_convergence_a_g_crit [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ εx tx ε : ℝ} (hρ : 0 ≤ ρ)
    (htx : tx ∈ Set.Ioc (0 : ℝ) 1) {X : Finset E} {y xTilde : EuclideanSpace ℝ E}
    {XNext : Finset E} (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext)
    (hgap : dcStepGap (dsG G ρ) (indicatorLp X) xTilde y ≤ ε) :
    IsCriticalPoint (dsG G ρ) (dsH H ρ) (ε + εx) 0 (indicatorLp X) ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) (ε + εx)
          (indicatorLp X) ∩
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) (indicatorLp X) ∧
      ρ * (1 - tx) / 2 * ‖indicatorLp X - xTilde‖ ^ 2 ≤ εx / tx + ε := by
  have hy_sub := (isApproxDCARStep_iff.1 hstep).2.1
  obtain ⟨hc, ⟨hyg, _⟩, _⟩ := dca_convergence_app_a_g_crit (inGamma0_dsG hG0 hG hρ) htx
    hstep.toIsApproxDCAStep (dsG_ne_top_iff.2 (indicatorLp_mem_hypercubeSet X)) hgap
  have hlb := dcar_convergence_a_g_lb hG0 hG hρ htx hstep
  exact ⟨hc, ⟨hyg, hy_sub⟩, by linarith⟩

/-- **Theorem C.5(a), converse for `T_g(\tilde x^{k+1})` (`itm:criticality-round-app`)**. -/
theorem dcar_convergence_a_g_converse [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ εx ε : ℝ} (hρ : 0 ≤ ρ)
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext)
    (hx_dual : indicatorLp X ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) (ε + εx) y) :
    dcStepGap (dsG G ρ) (indicatorLp X) xTilde y ≤ εx + ε :=
  dca_convergence_app_a_g_converse (inGamma0_dsG hG0 hG hρ) hstep.toIsApproxDCAStep hx_dual

/-- **Theorem C.5(a), `T_h(\tilde x^{k+1}) ≥ -ε` criticality (`itm:criticality-round-app`)**. -/
theorem dcar_convergence_a_h_crit [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx ε : ℝ} (hρ : 0 ≤ ρ) {X : Finset E} {y xTilde : EuclideanSpace ℝ E}
    {XNext : Finset E} (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext)
    (hgap : -ε ≤ dcStepGap (dsH H ρ) (indicatorLp X) xTilde y) :
    IsCriticalPoint (dsG G ρ) (dsH H ρ) εx ε xTilde ∧
      y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) εx xTilde ∩
        TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) ε xTilde ∧
      ρ / 2 * ‖indicatorLp X - xTilde‖ ^ 2 ≤ ε := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨hc, hinter, _⟩ := dca_convergence_app_a_h_crit
    (inGamma0_dsG hG0 hG hρ) (inGamma0_dsH hH0 hH hρ) h1 hstep.toIsApproxDCAStep
    (dsH_ne_top H ρ xTilde) hgap
  have hub := dcar_convergence_a_h_ub hH0 hH hρ hstep
  rw [add_zero] at hc hinter
  exact ⟨hc, hinter, by linarith⟩

/-- **Theorem C.5(a), converse for `T_h(\tilde x^{k+1})` (`itm:criticality-round-app`)**. -/
theorem dcar_convergence_a_h_converse [DecidableEq E] {G H : Finset E → ℝ} {ρ εx ε : ℝ}
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext)
    (hy_next : y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (dsH H ρ) ε xTilde) :
    -ε ≤ dcStepGap (dsH H ρ) (indicatorLp X) xTilde y := by
  have h := dca_convergence_app_a_h_converse hstep.toIsApproxDCAStep (ε := ε)
    (by simpa only [add_zero] using hy_next)
  linarith

/-- **Theorem C.5(b) (`itm:descent-round-app`, `appendix-proofs.tex:301-302`)**:
`F(X^k) - F(X^{k+1}) ≥ f(x^k) - f(\tilde x^{k+1}) = T_g(\tilde x^{k+1}) - T_h(\tilde x^{k+1}) ≥
  (ρ * (2 - tx) / 2) * ‖x^k - \tilde x^{k+1}‖² - εx / tx`. -/
theorem dcar_convergence_b [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx tx : ℝ} (hρ : 0 ≤ ρ) (htx : tx ∈ Set.Ioc (0 : ℝ) 1)
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext) :
    (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal ≤
        (G X - H X) - (G XNext - H XNext) ∧
      (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal =
        dcStepGap (dsG G ρ) (indicatorLp X) xTilde y -
          dcStepGap (dsH H ρ) (indicatorLp X) xTilde y ∧
      ρ * (2 - tx) / 2 * ‖indicatorLp X - xTilde‖ ^ 2 - εx / tx ≤
        (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal := by
  have hx_mem : indicatorLp X ∈ hypercubeSet E := indicatorLp_mem_hypercubeSet X
  have hxTilde_mem : xTilde ∈ hypercubeSet E := hstep.xTilde_mem_hypercubeSet hG0 hG hρ
  have hXNext_eq := (isApproxDCARStep_iff.1 hstep).2.2.2
  let F : Finset E → ℝ := fun S ↦ G S - H S
  have hF0 : F ∅ = 0 := by simp [F, hG0, hH0]
  have hx_val : (dsF G H (indicatorLp X)).toReal = G X - H X := by
    rw [dsF_of_mem hx_mem, EReal.toReal_coe,
      lovaszExtension_indicatorLp_of_map_empty hG0,
      lovaszExtension_indicatorLp_of_map_empty hH0]
  have hround : G XNext - H XNext ≤ (dsF G H xTilde).toReal := by
    change F XNext ≤ (dsF G H xTilde).toReal
    rw [hXNext_eq, dsF_of_mem hxTilde_mem, EReal.toReal_coe, ← lovaszExtension_sub_left]
    exact roundSet_le_lovaszExtension hF0 hxTilde_mem
  have hgap_eq : (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal =
      dcStepGap (dsG G ρ) (indicatorLp X) xTilde y -
        dcStepGap (dsH H ρ) (indicatorLp X) xTilde y := by
    rw [dsF_toReal_eq_sub ρ hx_mem, dsF_toReal_eq_sub ρ hxTilde_mem, dcStepGap_sub_dcStepGap]
  have hglb := dcar_convergence_a_g_lb hG0 hG hρ htx hstep
  have hhub := dcar_convergence_a_h_ub hH0 hH hρ hstep
  refine ⟨by linarith, hgap_eq, ?_⟩
  linarith

/-- **Theorem C.5(c) (`itm:convergence-round-app`, `appendix-proofs.tex:305-308`)**: if
`(G X - H X) - (G XNext - H XNext) ≤ ε`, then `f(x^k) - f(\tilde x^{k+1}) ≤ ε`, `x^k` is
`(εx + ε₁, 0)`-critical and `\tilde x^{k+1}` is `(εx, ε₂)`-critical for some `ε₁ + ε₂ = ε` with
`-εx ≤ ε₁` and `0 ≤ ε₂`, and `(ρ * (2 - tx) / 2) * ‖x^k - \tilde x^{k+1}‖² ≤ ε + εx / tx`. -/
theorem dcar_convergence_c [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx tx ε : ℝ} (hρ : 0 ≤ ρ) (htx : tx ∈ Set.Ioc (0 : ℝ) 1)
    {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext)
    (hdesc : (G X - H X) - (G XNext - H XNext) ≤ ε) :
    (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal =
        dcStepGap (dsG G ρ) (indicatorLp X) xTilde y -
          dcStepGap (dsH H ρ) (indicatorLp X) xTilde y ∧
      (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal ≤ ε ∧
      (∃ ε₁ ε₂ : ℝ,
        ε₁ + ε₂ = ε ∧ -εx ≤ ε₁ ∧ 0 ≤ ε₂ ∧
        IsCriticalPoint (dsG G ρ) (dsH H ρ) (εx + ε₁) 0 (indicatorLp X) ∧
        y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) (εx + ε₁)
            (indicatorLp X) ∩
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) (indicatorLp X) ∧
        IsCriticalPoint (dsG G ρ) (dsH H ρ) εx ε₂ xTilde ∧
        y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) εx xTilde ∩
          TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) ε₂ xTilde) ∧
      ρ * (2 - tx) / 2 * ‖indicatorLp X - xTilde‖ ^ 2 ≤ ε + εx / tx := by
  obtain ⟨hf_le_F, hf_eq_gap, hquad⟩ := dcar_convergence_b hG0 hG hH0 hH hρ htx hstep
  have hf_le_eps : (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal ≤ ε :=
    hf_le_F.trans hdesc
  have hgap_le_eps : dcStepGap (dsG G ρ) (indicatorLp X) xTilde y -
      dcStepGap (dsH H ρ) (indicatorLp X) xTilde y ≤ ε := hf_eq_gap ▸ hf_le_eps
  have hg_lb : -εx ≤ dcStepGap (dsG G ρ) (indicatorLp X) xTilde y :=
    neg_le_dcStepGap_of_mem_epsSubdifferential
      (hstep.toIsApproxDCAStep.mem_epsSubdifferential_g (inGamma0_dsG hG0 hG hρ))
      (dsG_ne_top_iff.2 (indicatorLp_mem_hypercubeSet X))
  have hh_nonpos : dcStepGap (dsH H ρ) (indicatorLp X) xTilde y ≤ 0 := by
    have hub := dcar_convergence_a_h_ub hH0 hH hρ hstep
    have hnonneg : 0 ≤ (ρ / 2) * ‖indicatorLp X - xTilde‖ ^ 2 := by positivity
    linarith
  let ε₁ : ℝ := dcStepGap (dsG G ρ) (indicatorLp X) xTilde y
  let ε₂ : ℝ := ε - dcStepGap (dsG G ρ) (indicatorLp X) xTilde y
  have hε₂_ge : -ε₂ ≤ dcStepGap (dsH H ρ) (indicatorLp X) xTilde y := by
    dsimp only [ε₂]; linarith
  obtain ⟨hc1, hinter1, _⟩ := dcar_convergence_a_g_crit hG0 hG hρ htx hstep (le_refl ε₁)
  obtain ⟨hc2, hinter2, _⟩ := dcar_convergence_a_h_crit hG0 hG hH0 hH hρ hstep hε₂_ge
  rw [add_comm ε₁ εx] at hc1 hinter1
  exact ⟨hf_eq_gap, hf_le_eps,
    ⟨ε₁, ε₂, by dsimp only [ε₁, ε₂]; ring, hg_lb, by dsimp only [ε₂]; linarith,
      hc1, hinter1, hc2, hinter2⟩,
    by linarith⟩

/-- **Theorem C.5(c), converse (`itm:convergence-round-app`, `appendix-proofs.tex:307-308`)**. -/
theorem dcar_convergence_c_converse [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ εx ε₁ ε₂ ε : ℝ} (hρ : 0 ≤ ρ)
    (hsum : ε₁ + ε₂ = ε) {X : Finset E} {y xTilde : EuclideanSpace ℝ E} {XNext : Finset E}
    (hstep : IsApproxDCARStep G H ρ εx X y xTilde XNext)
    (hx_dual : indicatorLp X ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) (εx + ε₁) y)
    (hy_next : y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (dsH H ρ) ε₂ xTilde) :
    dcStepGap (dsG G ρ) (indicatorLp X) xTilde y -
        dcStepGap (dsH H ρ) (indicatorLp X) xTilde y ≤ εx + ε ∧
      (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal ≤ εx + ε := by
  have hg_ub : dcStepGap (dsG G ρ) (indicatorLp X) xTilde y ≤ εx + ε₁ := by
    rw [add_comm εx ε₁] at hx_dual
    exact dcar_convergence_a_g_converse hG0 hG hρ hstep hx_dual
  have hh_lb : -ε₂ ≤ dcStepGap (dsH H ρ) (indicatorLp X) xTilde y :=
    dcar_convergence_a_h_converse hstep hy_next
  have h1 : dcStepGap (dsG G ρ) (indicatorLp X) xTilde y -
      dcStepGap (dsH H ρ) (indicatorLp X) xTilde y ≤ εx + ε := by linarith
  have hx_mem : indicatorLp X ∈ hypercubeSet E := indicatorLp_mem_hypercubeSet X
  have hxTilde_mem : xTilde ∈ hypercubeSet E := hstep.xTilde_mem_hypercubeSet hG0 hG hρ
  have heq : (dsF G H (indicatorLp X)).toReal - (dsF G H xTilde).toReal =
      dcStepGap (dsG G ρ) (indicatorLp X) xTilde y -
        dcStepGap (dsH H ρ) (indicatorLp X) xTilde y := by
    rw [dsF_toReal_eq_sub ρ hx_mem, dsF_toReal_eq_sub ρ hxTilde_mem, dcStepGap_sub_dcStepGap]
  exact ⟨h1, heq.trans_le h1⟩

/-- **Theorem C.5(d) (`itm:obj-rate-round-app`, `appendix-proofs.tex:310-311`)**: for `0 < K` and
any lower bound `FStar ≤ G (XSeq K) - H (XSeq K)` (e.g. `FStar = sInf (Set.range (G - H))`),
`min_{k < K} (T_g(\tilde x^{k+1}) - T_h(\tilde x^{k+1})) =
  min_{k < K} (f(x^k) - f(\tilde x^{k+1})) ≤ min_{k < K} (F(X^k) - F(X^{k+1})) ≤
  (F(X^0) - FStar) / K`. -/
theorem dcar_convergence_d [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx : ℝ} (hρ : 0 ≤ ρ) {XSeq : ℕ → Finset E} {ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E}
    (hseq : IsApproxDCARSeq G H ρ εx XSeq ySeq xTildeSeq) {K : ℕ} (hK : 0 < K)
    {FStar : ℝ} (hFStar : FStar ≤ G (XSeq K) - H (XSeq K)) :
    let hne := Finset.nonempty_range_iff.2 hK.ne'
    let gapF := fun k ↦ (G (XSeq k) - H (XSeq k)) - (G (XSeq (k + 1)) - H (XSeq (k + 1)))
    let gapf := fun k ↦
      (dsF G H (indicatorLp (XSeq k))).toReal - (dsF G H (xTildeSeq (k + 1))).toReal
    let gapT := fun k ↦
      dcStepGap (dsG G ρ) (indicatorLp (XSeq k)) (xTildeSeq (k + 1)) (ySeq k) -
        dcStepGap (dsH H ρ) (indicatorLp (XSeq k)) (xTildeSeq (k + 1)) (ySeq k)
    (Finset.range K).inf' hne gapT = (Finset.range K).inf' hne gapf ∧
      (Finset.range K).inf' hne gapf ≤ (Finset.range K).inf' hne gapF ∧
      (Finset.range K).inf' hne gapF ≤
        (G (XSeq 0) - H (XSeq 0) - FStar) / (K : ℝ) := by
  intro hne gapF gapf gapT
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hstep_b := fun k ↦ dcar_convergence_b hG0 hG hH0 hH hρ h1 (hseq k)
  have heq : gapT = gapf := funext fun k ↦ (hstep_b k).2.1.symm
  have hle_pt : ∀ k ∈ Finset.range K, (Finset.range K).inf' hne gapf ≤ gapF k :=
    fun k hk ↦ (Finset.inf'_le gapf hk).trans (hstep_b k).1
  have hinf_le : (Finset.range K).inf' hne gapf ≤ (Finset.range K).inf' hne gapF := by
    rw [Finset.le_inf'_iff]
    exact hle_pt
  let φ : ℕ → ℝ := fun k ↦ G (XSeq k) - H (XSeq k)
  have havg : (Finset.range K).inf' hne gapF ≤ (φ 0 - FStar) / (K : ℝ) := by
    calc
      (Finset.range K).inf' hne gapF ≤ (∑ k ∈ Finset.range K, (φ k - φ (k + 1))) / (K : ℝ) :=
        inf'_range_le_avg hK (fun k ↦ φ k - φ (k + 1))
      _ = (φ 0 - φ K) / (K : ℝ) := by rw [Finset.sum_range_sub' φ K]
      _ ≤ (φ 0 - FStar) / (K : ℝ) := by gcongr
  exact ⟨by rw [heq], hinf_le, havg⟩

/-- **Theorem C.5(e) (`itm:iterates-rate-round-app`, `appendix-proofs.tex:313-316`)**: if `0 < ρ`,
`tx ∈ (0, 1]`, `0 < K`, and `FStar ≤ G (XSeq K) - H (XSeq K)`, then
`min_{k < K} ‖x^k - \tilde x^{k+1}‖ ≤ √((2 / (ρ * (2 - tx))) * ((F(X^0) - FStar) / K + εx / tx))`.
Note that `0 < ρ * (2 - tx)` holds on the entire half-open interval `tx ∈ (0, 1]`. -/
theorem dcar_convergence_e [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx tx : ℝ} (hρ : 0 < ρ) (htx : tx ∈ Set.Ioc (0 : ℝ) 1)
    {XSeq : ℕ → Finset E} {ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E}
    (hseq : IsApproxDCARSeq G H ρ εx XSeq ySeq xTildeSeq) {K : ℕ} (hK : 0 < K)
    {FStar : ℝ} (hFStar : FStar ≤ G (XSeq K) - H (XSeq K)) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
        (fun k ↦ ‖indicatorLp (XSeq k) - xTildeSeq (k + 1)‖) ≤
      Real.sqrt ((2 / (ρ * (2 - tx))) *
        ((G (XSeq 0) - H (XSeq 0) - FStar) / (K : ℝ) + εx / tx)) := by
  have hne := Finset.nonempty_range_iff.2 hK.ne'
  obtain ⟨_, hinf1, hinf2⟩ := dcar_convergence_d hG0 hG hH0 hH hρ.le hseq hK hFStar
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun j ↦ (dsF G H (indicatorLp (XSeq j))).toReal - (dsF G H (xTildeSeq (j + 1))).toReal)
  have hfk : (dsF G H (indicatorLp (XSeq k))).toReal - (dsF G H (xTildeSeq (k + 1))).toReal ≤
      (G (XSeq 0) - H (XSeq 0) - FStar) / (K : ℝ) := hmin ▸ hinf1.trans hinf2
  have hquad := (dcar_convergence_b hG0 hG hH0 hH hρ.le htx (hseq k)).2.2
  have hdenom : 0 < ρ * (2 - tx) := mul_pos hρ (by linarith [htx.2])
  have hsq : ‖indicatorLp (XSeq k) - xTildeSeq (k + 1)‖ ^ 2 ≤
      (2 / (ρ * (2 - tx))) *
        ((G (XSeq 0) - H (XSeq 0) - FStar) / (K : ℝ) + εx / tx) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom, mul_comm]
    linarith
  exact (Finset.inf'_le (fun j ↦ ‖indicatorLp (XSeq j) - xTildeSeq (j + 1)‖) hk).trans
    (Real.le_sqrt_of_sq_le hsq)

/-- **DCAR `ε'`-local minimality guarantee (`DSviaDCA.tex:169-171`)**: in DCAR with an `X`-adapted
`|E|`-permutation family `σFam`, candidate primal solutions `xCand i ∈ ∂_{εx} (dsG G ρ)⋆(y_i)`,
and rounded next set `XNext` satisfying `∀ i, F(XNext) ≤ (dsF G H (xCand i)).toReal` (which holds
both when `XNext = roundSet F (xCand i*)` minimizes `dsF` and when `XNext` minimizes `F` over
`{roundSet F (xCand i)}`), if `(G X - H X) - (G XNext - H XNext) ≤ ε` (`0 ≤ ε`), then `X` is an
`epsRegBound ρ (√|E|) (ε + εx)`-local minimum of `G - H`. -/
theorem dcar_locMin_perms [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx ε : ℝ} (hρ : 0 ≤ ρ) (hεx : 0 ≤ εx) (hε : 0 ≤ ε)
    {X XNext : Finset E} {σFam : E → (Fin (Fintype.card E) ≃ E)}
    (hσFam : IsNeighborPermFamily X σFam)
    {xCand : E → EuclideanSpace ℝ E}
    (hxCand : ∀ i : E, xCand i ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx
      (WithLp.toLp 2 (greedyVec H (σFam i)) + ρ • indicatorLp X))
    (hXNext : ∀ i : E, G XNext - H XNext ≤ (dsF G H (xCand i)).toReal)
    (hdesc : (G X - H X) - (G XNext - H XNext) ≤ ε) :
    IsEpsLocalMin (fun S ↦ G S - H S)
      (epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)) X := by
  have hx_val : (dsF G H (indicatorLp X)).toReal = G X - H X := by
    rw [dsF_of_mem (indicatorLp_mem_hypercubeSet X), EReal.toReal_coe,
      lovaszExtension_indicatorLp_of_map_empty hG0,
      lovaszExtension_indicatorLp_of_map_empty hH0]
  have hmin : ∀ i : E, (dsF G H (indicatorLp XNext)).toReal ≤ (dsF G H (xCand i)).toReal := by
    intro i
    rw [dsF_of_mem (indicatorLp_mem_hypercubeSet XNext), EReal.toReal_coe,
      lovaszExtension_indicatorLp_of_map_empty hG0,
      lovaszExtension_indicatorLp_of_map_empty hH0]
    exact hXNext i
  have hdesc' : (dsF G H (indicatorLp X)).toReal - (dsF G H (indicatorLp XNext)).toReal ≤ ε := by
    rw [hx_val, dsF_of_mem (indicatorLp_mem_hypercubeSet XNext), EReal.toReal_coe,
      lovaszExtension_indicatorLp_of_map_empty hG0,
      lovaszExtension_indicatorLp_of_map_empty hH0]
    exact hdesc
  exact (corr_locMinDCA_perms hG0 hG hH0 hH hρ hεx hε hσFam hxCand hmin hdesc').2

/-- **DCAR finite-iteration bound to an `ε'`-local minimum (`DSviaDCA.tex:169-170`)**: if `0 < ε`
and `(G (XSeq 0) - H (XSeq 0) - sInf (Set.range (G - H))) / ε ≤ K` (`0 < K`), then along any
`O(|E|)`-permutation DCAR sequence there exists `k < K` where `(G (XSeq k) - H (XSeq k)) -
(G (XSeq (k + 1)) - H (XSeq (k + 1))) ≤ ε` and `XSeq k` is an
`epsRegBound ρ (√|E|) (ε + εx)`-local minimum of `G - H`. -/
theorem dcar_locMin_perms_exists_lt [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx ε : ℝ} (hρ : 0 ≤ ρ) (hεx : 0 ≤ εx) (hε : 0 < ε)
    {XSeq : ℕ → Finset E} {σFam : ℕ → E → (Fin (Fintype.card E) ≃ E)}
    (hσFam : ∀ k : ℕ, IsNeighborPermFamily (XSeq k) (σFam k))
    {xCand : ℕ → E → EuclideanSpace ℝ E}
    (hxCand : ∀ k i, xCand k i ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx
      (WithLp.toLp 2 (greedyVec H (σFam k i)) + ρ • indicatorLp (XSeq k)))
    (hXNext : ∀ k i, G (XSeq (k + 1)) - H (XSeq (k + 1)) ≤ (dsF G H (xCand k i)).toReal)
    {K : ℕ} (hK : 0 < K)
    (hbound : (G (XSeq 0) - H (XSeq 0) - sInf (Set.range fun S : Finset E ↦ G S - H S)) / ε ≤
      (K : ℝ)) :
    ∃ k < K,
      (G (XSeq k) - H (XSeq k)) - (G (XSeq (k + 1)) - H (XSeq (k + 1))) ≤ ε ∧
        IsEpsLocalMin (fun S ↦ G S - H S)
          (epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)) (XSeq k) := by
  let F : Finset E → ℝ := fun S ↦ G S - H S
  let φ : ℕ → ℝ := fun k ↦ F (XSeq k)
  have hne := Finset.nonempty_range_iff.2 hK.ne'
  obtain ⟨k, hk_mem, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ φ j - φ (j + 1))
  have hk_lt : k < K := Finset.mem_range.1 hk_mem
  have hsInf_le : sInf (Set.range F) ≤ φ K :=
    csInf_le (Set.finite_range F).bddBelow ⟨XSeq K, rfl⟩
  have havg : φ k - φ (k + 1) ≤ (φ 0 - sInf (Set.range F)) / (K : ℝ) := by
    calc
      φ k - φ (k + 1) = (Finset.range K).inf' hne (fun j ↦ φ j - φ (j + 1)) := hmin.symm
      _ ≤ (∑ j ∈ Finset.range K, (φ j - φ (j + 1))) / (K : ℝ) :=
        inf'_range_le_avg hK (fun j ↦ φ j - φ (j + 1))
      _ = (φ 0 - φ K) / (K : ℝ) := by rw [Finset.sum_range_sub' φ K]
      _ ≤ (φ 0 - sInf (Set.range F)) / (K : ℝ) := by gcongr
  have hle_eps : φ k - φ (k + 1) ≤ ε := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
    have hmul : φ 0 - sInf (Set.range F) ≤ (K : ℝ) * ε := (div_le_iff₀ hε).1 hbound
    exact havg.trans ((div_le_iff₀ hK_pos).2 (by linarith))
  exact ⟨k, hk_lt, hle_eps,
    dcar_locMin_perms hG0 hG hH0 hH hρ hεx hε.le (hσFam k) (hxCand k) (hXNext k) hle_eps⟩

end DCARSection

end Papers.arxiv_2305_11046

end
end
