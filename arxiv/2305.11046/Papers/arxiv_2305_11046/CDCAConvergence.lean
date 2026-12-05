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
# DS Minimization via Complete DCA (CDCA) and CDCA with Rounding (CDCAR)

Formalization of Section 4 (`DSviaCDCA.tex`), the CDCA dual subproblem formulations
(`preliminaries.tex:199-210`), and Appendix D (`appendix-proofs.tex:340-432`) of El Halabi,
Orfanides, and Hoheisel (`arXiv:2305.11046v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11046.cdcaPhi`, `Papers.arxiv_2305_11046.cdca_dual_eq_on_subdifferential`,
  `Papers.arxiv_2305_11046.isMinOn_cdca_dual_iff`,
  `Papers.arxiv_2305_11046.fenchelConjugate_ne_top_and_le_cdcaPhi_of_bddBelow`,
  `Papers.arxiv_2305_11046.exists_isMinOn_cdcaPhi_dsG_dsH`: `cdcaPhi`, equivalence with
  `h⋆(w) - g⋆(w)` on `∂h(x^k)` (`eq:CDCA-y`), lower boundedness on `∂h(x^k)` when `g - h` is
  bounded below, and unconditional attainment of the dual `argmin` for `(dsG G ρ, dsH H ρ)`.
* `Papers.arxiv_2305_11046.concaveEpsSuperdifferential`, `Papers.arxiv_2305_11046.fwGap`,
  `Papers.arxiv_2305_11046.IsApproxFWConcaveSeq`, `Papers.arxiv_2305_11046.corr_fwConvergence`,
  `Papers.arxiv_2305_11046.corr_fwConvergence_exists`,
  `Papers.arxiv_2305_11046.corr_fwConvergence_dsG_dsH`: concave `ε`-superdifferential,
  `x^k - ∂_ε g⋆(w^t) = ∂_ε^{\mathrm{conc}} φ_k(w^t)`, Frank–Wolfe gap, DCA reduction, and
  Corollary 4.1 (`corr:FWconvergence`).
* `Papers.arxiv_2305_11046.IsDecreasingLevelPartition`,
  `Papers.arxiv_2305_11046.prop_fwLO_tieBreak`, `Papers.arxiv_2305_11046.prop_fwLO_partition`,
  `Papers.arxiv_2305_11046.isLeast_subdifferential_dsH_greedyVec`,
  `Papers.arxiv_2305_11046.exists_isApproxFWConcaveSeq_dsG_dsH`,
  `Papers.arxiv_2305_11046.exists_isApproxFWConcaveSeq_and_fwGap_le_dsG_dsH`: Proposition 4.2
  (`prop:FWLO`), exact linear minimization over `∂ (dsH H ρ)(x)`, and explicit greedy-LMO
  construction of `IsApproxFWConcaveSeq` on `(dsG G ρ, dsH H ρ)`.
* `Papers.arxiv_2305_11046.strongCriticalityCDCA_of_isMinOn`,
  `Papers.arxiv_2305_11046.strongCriticalityCDCA_iff`,
  `Papers.arxiv_2305_11046.strongCriticalityCDCA_dsG_dsH_iff`,
  `Papers.arxiv_2305_11046.thm_convCDCA`, `Papers.arxiv_2305_11046.thm_convCDCA_dsG_dsH`:
  Lemma D.1 (`lem:strongCriticalityCDCA`) and Theorem 4.3 (`thm:ConvCDCA`).
* `Papers.arxiv_2305_11046.corr_locMinCDCA`,
  `Papers.arxiv_2305_11046.cdca_integral_exists_lt_strongLocalMin`,
  `Papers.arxiv_2305_11046.subdifferential_dsH_modular_eq_singleton`,
  `Papers.arxiv_2305_11046.isCriticalPoint_iff_isStrongCriticalPoint_dsH_modular`: Corollary 4.4
  (`corr:LocMinCDCA`), integral-iterate rate, and modular-`H` criticality equivalence.
* `Papers.arxiv_2305_11046.IsApproxCDCARStep`, `Papers.arxiv_2305_11046.IsApproxCDCARSeq`,
  `Papers.arxiv_2305_11046.exists_isApproxCDCARSeq`,
  `Papers.arxiv_2305_11046.corr_cdcarConv_step`, `Papers.arxiv_2305_11046.corr_cdcarConv_rate`,
  `Papers.arxiv_2305_11046.corr_cdcarConv_exists_lt`: approximate CDCAR (`eq:CDCAR`) and
  Corollary D.2 (`corr:CDCARconv`).

## Source correspondence

Formalizes `preliminaries.tex:199-210`, Section 4 (`DSviaCDCA.tex`), and Appendix D
(`appendix-proofs.tex:340-432`) of El Halabi–Orfanides–Hoheisel (`arXiv:2305.11046v1`):

* `preliminaries.tex` and
  `DSviaCDCA.tex`: `cdcaPhi`, `cdca_dual_eq_on_subdifferential`,
  `isMinOn_cdca_dual_iff`, `cdca_primal_eq_on_subdifferential`, `isMinOn_cdca_primal_iff`,
  `fenchelConjugate_ne_top_and_le_cdcaPhi_of_bddBelow`, `exists_isMinOn_cdcaPhi_dsG_dsH`.
* `DSviaCDCA.tex` and
  `appendix-proofs.tex`: `concaveEpsSuperdifferential`,
  `sub_mem_concaveEpsSuperdifferential_cdcaPhi_iff`, `fwGap`, `IsApproxFWConcaveSeq`,
  `inGamma0_erealIndicator_subdifferential`, `inGamma0_neg_cdcaPhi`, `corr_fwConvergence`,
  `corr_fwConvergence_exists`, `corr_fwConvergence_dsG_dsH`.
* `DSviaCDCA.tex` and `appendix-proofs.tex`:
  `IsDecreasingLevelPartition`, `tieBreak_iff_blockAntitone_of_levelPartition`,
  `prop_fwLO_tieBreak`, `prop_fwLO_partition`, `isLeast_subdifferential_dsH_greedyVec`,
  `exists_isApproxFWConcaveSeq_dsG_dsH`, `exists_isApproxFWConcaveSeq_and_fwGap_le_dsG_dsH`.
* `DSviaCDCA.tex` and `appendix-proofs.tex`:
  `strongCriticalityCDCA_of_isMinOn`, `strongCriticalityCDCA_iff`,
  `strongCriticalityCDCA_dsG_dsH_iff`, `thm_convCDCA`, `thm_convCDCA_dsG_dsH`.
* `DSviaCDCA.tex` (`\label{corr:LocMinCDCA}`, line 126) and `appendix-proofs.tex`
  (`\label{sec:LocMinCDCA-proof}`, line 566): `corr_locMinCDCA`,
  `cdca_integral_exists_lt_strongLocalMin`, `subdifferential_dsH_modular_eq_singleton`,
  `isCriticalPoint_iff_isStrongCriticalPoint_dsH_modular`.
* `DSviaCDCA.tex` and `appendix-proofs.tex`:
  `IsApproxCDCARStep`, `IsApproxCDCARSeq`, `exists_isApproxCDCARSeq`, `corr_cdcarConv_step`,
  `corr_cdcarConv_rate`, `corr_cdcarConv_exists_lt`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology Optimization
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_11046

/-! ### CDCA dual objective `φ_k`, dual/primal subproblem identities, and `argmin` existence -/

section CDCADualSubproblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ereal_neg_coe_sub (a : ℝ) (b : EReal) : -((a : EReal) - b) = b - (a : EReal) := by
  induction b with
  | bot | top => simp
  | coe r => rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub]; congr 1; ring

private lemma ereal_coe_sub_sub_eq (a r : ℝ) (b : EReal) :
    ((a - r : ℝ) : EReal) - b = ((a : EReal) - b) - (r : EReal) := by
  induction b with
  | bot | top => simp [sub_eq_add_neg]
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring

private lemma ereal_sub_coe_le_sub_coe_iff (a b : EReal) (r : ℝ) :
    a - (r : EReal) ≤ b - (r : EReal) ↔ a ≤ b := by
  induction a <;> induction b <;> simp [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]

private lemma ereal_neg_toReal (a : EReal) : (-a).toReal = -a.toReal := by induction a <;> simp

/-- The CDCA dual subproblem objective `φ_k(w) = ⟪w, x⟫ - g⋆(w)` (`eq:phik`, `DSviaCDCA.tex:10`). -/
def cdcaPhi (g : H → EReal) (x w : H) : EReal :=
  (⟪w, x⟫ : EReal) - TauCeti.fenchelConjugate (innerₗ H) g w

/-- Definitional formula for `cdcaPhi`. -/
theorem cdcaPhi_def (g : H → EReal) (x w : H) :
    cdcaPhi g x w = (⟪w, x⟫ : EReal) - TauCeti.fenchelConjugate (innerₗ H) g w := by rfl

@[simp, grind =]
theorem cdcaPhi_apply (g : H → EReal) (x w : H) :
    cdcaPhi g x w = (⟪w, x⟫ : EReal) - TauCeti.fenchelConjugate (innerₗ H) g w := by rfl

/-- Negating `cdcaPhi g x w` yields `g⋆(w) - ⟪w, x⟫` unconditionally in `EReal`. -/
theorem neg_cdcaPhi_eq (g : H → EReal) (x w : H) :
    -cdcaPhi g x w = TauCeti.fenchelConjugate (innerₗ H) g w - (⟪w, x⟫ : EReal) := by
  rw [cdcaPhi_def, ereal_neg_coe_sub]

/-- Real value of `cdcaPhi g x w` when `g⋆(w)` is finite. -/
theorem cdcaPhi_toReal {g : H → EReal} (x : H) {w : H}
    (hbot : TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊥)
    (htop : TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊤) :
    (cdcaPhi g x w).toReal = ⟪w, x⟫ - (TauCeti.fenchelConjugate (innerₗ H) g w).toReal := by
  conv_lhs => rw [cdcaPhi_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.toReal_coe]

/-- **CDCA dual subproblem identity (`eq:CDCA-y`, `preliminaries.tex:204-205`)**: for every
`y ∈ ∂h(x)`, `h⋆(y) = ⟪y, x⟫ - h(x)` and `h⋆(y) - g⋆(y) = cdcaPhi g x y - h(x)`. -/
theorem cdca_dual_eq_on_subdifferential (g h : H → EReal) {x y : H}
    (hy : y ∈ TauCeti.subdifferential (innerₗ H) h x) :
    TauCeti.fenchelConjugate (innerₗ H) h y = (⟪y, x⟫ : EReal) - h x ∧
      TauCeti.fenchelConjugate (innerₗ H) h y - TauCeti.fenchelConjugate (innerₗ H) g y =
        cdcaPhi g x y - h x := by
  have hx_bot : h x ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hy
  have hx_top : h x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy
  have hconj : TauCeti.fenchelConjugate (innerₗ H) h y = (⟪y, x⟫ : EReal) - h x := by
    simpa only [innerₗ_apply_apply, real_inner_comm] using
      TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hy
  refine ⟨hconj, ?_⟩
  rw [hconj, cdcaPhi_def, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_sub]
  exact ereal_coe_sub_sub_eq ⟪y, x⟫ (h x).toReal (TauCeti.fenchelConjugate (innerₗ H) g y)

/-- **Equivalence of the two `eq:CDCA-y` formulations**: minimizing `y ↦ h⋆(y) - g⋆(y)` over
`∂h(x)` is equivalent to minimizing `cdcaPhi g x` over `∂h(x)`. -/
theorem isMinOn_cdca_dual_iff (g h : H → EReal) {x y₀ : H}
    (hy₀ : y₀ ∈ TauCeti.subdifferential (innerₗ H) h x) :
    IsMinOn (fun y ↦ TauCeti.fenchelConjugate (innerₗ H) h y -
        TauCeti.fenchelConjugate (innerₗ H) g y)
      (TauCeti.subdifferential (innerₗ H) h x) y₀ ↔
      IsMinOn (cdcaPhi g x) (TauCeti.subdifferential (innerₗ H) h x) y₀ := by
  have hr : h x = ((h x).toReal : EReal) := (EReal.coe_toReal
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy₀)
    (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hy₀)).symm
  constructor <;> intro hmin y hy
  · have h1 : TauCeti.fenchelConjugate (innerₗ H) h y₀ -
        TauCeti.fenchelConjugate (innerₗ H) g y₀ ≤
      TauCeti.fenchelConjugate (innerₗ H) h y - TauCeti.fenchelConjugate (innerₗ H) g y := hmin hy
    change cdcaPhi g x y₀ ≤ cdcaPhi g x y
    rwa [(cdca_dual_eq_on_subdifferential g h hy₀).2,
      (cdca_dual_eq_on_subdifferential g h hy).2, hr, ereal_sub_coe_le_sub_coe_iff] at h1
  · have h1 : cdcaPhi g x y₀ ≤ cdcaPhi g x y := hmin hy
    change TauCeti.fenchelConjugate (innerₗ H) h y₀ - TauCeti.fenchelConjugate (innerₗ H) g y₀ ≤
      TauCeti.fenchelConjugate (innerₗ H) h y - TauCeti.fenchelConjugate (innerₗ H) g y
    rw [(cdca_dual_eq_on_subdifferential g h hy₀).2, (cdca_dual_eq_on_subdifferential g h hy).2]
    exact EReal.sub_le_sub h1 le_rfl

/-- **CDCA exact primal subproblem identity (`eq:CDCA-x`, `preliminaries.tex:206-207`)**: when
`g ∈ Γ₀`, on `x ∈ ∂ g⋆(y)` we have `g(x) = ⟪x, y⟫ - g⋆(y)`, so minimizing `x ↦ g(x) - h(x)` over
`∂ g⋆(y)` is equivalent to minimizing `x ↦ ⟪x, y⟫ - h(x)` over `∂ g⋆(y)`. -/
theorem cdca_primal_eq_on_subdifferential [CompleteSpace H] {g : H → EReal}
    (hg : TauCeti.InGamma0 g) (h : H → EReal) {y x : H}
    (hx : x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) y) :
    g x = (⟪x, y⟫ : EReal) - TauCeti.fenchelConjugate (innerₗ H) g y ∧
      g x - h x = ((⟪x, y⟫ : EReal) - h x) - TauCeti.fenchelConjugate (innerₗ H) g y := by
  have hflip : (innerₗ H).flip = innerₗ H := LinearMap.ext₂ fun _ _ ↦ by simp
  have hbiconj := congr_fun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hg.convex_epigraph hg.lowerSemicontinuous hg.isProper.ne_bot) x
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ H) g x :=
    (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H)
      (by simpa only [hflip] using hbiconj)).1 (by simpa only [hflip] using hx)
  have hgy_bot := hg.isProper.fenchelConjugate_ne_bot (innerₗ H) y
  have hgy_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hy_sub
  have hg_eq : g x = (⟪x, y⟫ : EReal) - TauCeti.fenchelConjugate (innerₗ H) g y := by
    have hconj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hx
    rw [innerₗ_apply_apply, real_inner_comm] at hconj; exact hbiconj ▸ hconj
  refine ⟨hg_eq, ?_⟩; rw [hg_eq, ← EReal.coe_toReal hgy_top hgy_bot, ← EReal.coe_sub]
  exact ereal_coe_sub_sub_eq ⟪x, y⟫ (TauCeti.fenchelConjugate (innerₗ H) g y).toReal (h x)

/-- **Equivalence of the two exact `eq:CDCA-x` formulations**: when `g ∈ Γ₀`, minimizing
`x ↦ g(x) - h(x)` over `∂ g⋆(y)` is equivalent to minimizing `x ↦ ⟪x, y⟫ - h(x)` over `∂ g⋆(y)`. -/
theorem isMinOn_cdca_primal_iff [CompleteSpace H] {g : H → EReal} (hg : TauCeti.InGamma0 g)
    (h : H → EReal) {y x₀ : H}
    (hx₀ : x₀ ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) y) :
    IsMinOn (fun x ↦ g x - h x)
      (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) y) x₀ ↔
      IsMinOn (fun x ↦ (⟪x, y⟫ : EReal) - h x)
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) y) x₀ := by
  have hr : TauCeti.fenchelConjugate (innerₗ H) g y =
      ((TauCeti.fenchelConjugate (innerₗ H) g y).toReal : EReal) :=
    (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hx₀)
      (hg.isProper.fenchelConjugate_ne_bot (innerₗ H) y)).symm
  constructor <;> intro hmin x hx
  · have h1 : g x₀ - h x₀ ≤ g x - h x := hmin hx
    change (⟪x₀, y⟫ : EReal) - h x₀ ≤ (⟪x, y⟫ : EReal) - h x
    rwa [(cdca_primal_eq_on_subdifferential hg h hx₀).2,
      (cdca_primal_eq_on_subdifferential hg h hx).2, hr, ereal_sub_coe_le_sub_coe_iff] at h1
  · have h1 : (⟪x₀, y⟫ : EReal) - h x₀ ≤ (⟪x, y⟫ : EReal) - h x := hmin hx
    change g x₀ - h x₀ ≤ g x - h x
    rw [(cdca_primal_eq_on_subdifferential hg h hx₀).2,
      (cdca_primal_eq_on_subdifferential hg h hx).2]
    exact EReal.sub_le_sub h1 le_rfl

/-- **Finiteness and lower boundedness of `φ_k` on `∂h(x)` (`appendix-proofs.tex:349`)**: if
`g` is proper, `fStar : ℝ` is a finite lower bound on `g - h` over `{z | g z ≠ ⊤}`, and
`w ∈ ∂h(x)`, then `g⋆(w)` is finite (`∂h(x) ⊆ dom g⋆`) and
`(h x).toReal + fStar ≤ (cdcaPhi g x w).toReal`. -/
theorem fenchelConjugate_ne_top_and_le_cdcaPhi_of_bddBelow {g h : H → EReal}
    (hg : TauCeti.IsProper g) {fStar : ℝ}
    (hlb : ∀ z : H, g z ≠ ⊤ → (fStar : EReal) ≤ g z - h z)
    {x w : H} (hw : w ∈ TauCeti.subdifferential (innerₗ H) h x) :
    TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊤ ∧
      (((h x).toReal + fStar : ℝ) : EReal) ≤ cdcaPhi g x w ∧
      (h x).toReal + fStar ≤ (cdcaPhi g x w).toReal := by
  have hgw_bot : TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊥ :=
    hg.fenchelConjugate_ne_bot (innerₗ H) w
  have hh_bot : ∀ z : H, h z ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hw
  have hg_bot : ∀ z : H, g z ≠ ⊥ := hg.ne_bot
  have hgw_le : TauCeti.fenchelConjugate (innerₗ H) g w ≤
      ((⟪w, x⟫ - (h x).toReal - fStar : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ H) fun z ↦ ?_
    rcases eq_or_ne (g z) ⊤ with hgz | hgz
    · rw [hgz]; simp
    · have hlb_z := hlb z hgz
      have hhz : h z ≠ ⊤ := by
        intro htop
        rw [htop, ← EReal.coe_toReal hgz (hg_bot z)] at hlb_z
        simp only [sub_eq_add_neg, EReal.neg_top, EReal.add_bot, le_bot_iff] at hlb_z
        exact EReal.coe_ne_bot fStar hlb_z
      rw [← EReal.coe_toReal hgz (hg_bot z), ← EReal.coe_toReal hhz (hh_bot z),
        ← EReal.coe_sub, EReal.coe_le_coe_iff] at hlb_z
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hhz
      rw [innerₗ_apply_apply, inner_sub_left] at hsub
      rw [← EReal.coe_toReal hgz (hg_bot z), innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith [real_inner_comm w z, real_inner_comm w x]
  have hgw_top : TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hgw_le
  have hgw_real : (TauCeti.fenchelConjugate (innerₗ H) g w).toReal ≤
      ⟪w, x⟫ - (h x).toReal - fStar := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hgw_top hgw_bot]
    exact hgw_le
  have hphi_real : (h x).toReal + fStar ≤ (cdcaPhi g x w).toReal := by
    rw [cdcaPhi_toReal x hgw_bot hgw_top]
    linarith
  have hphi_ereal : (((h x).toReal + fStar : ℝ) : EReal) ≤ cdcaPhi g x w := by
    rw [cdcaPhi_def, ← EReal.coe_toReal hgw_top hgw_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  exact ⟨hgw_bot, hgw_top, hphi_ereal, hphi_real⟩

end CDCADualSubproblem

section DCDualSubproblemAttainment

variable {E : Type*} [Fintype E]

/-- Finiteness and continuity of `w ↦ ((dsG G ρ)⋆ w).toReal` on `EuclideanSpace ℝ E`. -/
theorem fenchelConjugate_dsG_finite_and_continuous [DecidableEq E] {G : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (ρ : ℝ) :
    (∀ w : EuclideanSpace ℝ E,
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) w ≠ ⊥ ∧
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) w ≠ ⊤) ∧
      Continuous (fun w : EuclideanSpace ℝ E ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) w).toReal) := by
  let ψ : EuclideanSpace ℝ E → EuclideanSpace ℝ E → ℝ :=
    fun w x ↦ ⟪x, w⟫ - (lovaszExtension G x.ofLp + ρ / 2 * ‖x‖ ^ 2)
  have hψ_cont : ∀ w, Continuous (ψ w) := fun w ↦
    (continuous_id.inner continuous_const).sub
      ((lipschitzWith_lovaszExtension hG0 hG).continuous.add
        (continuous_const.mul (continuous_norm.pow 2)))
  have hmax : ∀ w : EuclideanSpace ℝ E,
      ∃ x₀ ∈ hypercubeSet E, IsMaxOn (ψ w) (hypercubeSet E) x₀ := fun w ↦
    isCompact_hypercubeSet.exists_isMaxOn hypercubeSet_nonempty (hψ_cont w).continuousOn
  have hconj_eq : ∀ w : EuclideanSpace ℝ E,
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) w =
        ((ψ w (hmax w).choose : ℝ) : EReal) := fun w ↦ by
    obtain ⟨hx₀, hx₀_max⟩ := (hmax w).choose_spec
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ E)) fun x ↦ ?_
      by_cases hx : x ∈ hypercubeSet E
      · rw [dsG_of_mem hx, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hx₀_max hx
      · rw [dsG_of_notMem hx]; simp
    · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)
        (hmax w).choose w
      rwa [dsG_of_mem hx₀, innerₗ_apply_apply, ← EReal.coe_sub] at hle
  refine ⟨fun w ↦ by rw [hconj_eq w]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
  have htoReal : (fun w ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) w).toReal) =
      fun w ↦ ψ w (hmax w).choose := by
    ext w; rw [hconj_eq w, EReal.toReal_coe]
  rw [htoReal]
  refine (LipschitzWith.of_dist_le_mul (K := (Real.sqrt (Fintype.card E)).toNNReal)
    fun w₁ w₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hbound : ∀ u v : EuclideanSpace ℝ E,
      ψ u (hmax u).choose - ψ v (hmax v).choose ≤ Real.sqrt (Fintype.card E) * ‖u - v‖ := by
    intro u v
    let xᵤ := (hmax u).choose
    have hxᵤ : xᵤ ∈ hypercubeSet E := (hmax u).choose_spec.1
    have hv_le : ψ v xᵤ ≤ ψ v (hmax v).choose := (hmax v).choose_spec.2 hxᵤ
    have hnorm_xᵤ : ‖xᵤ‖ ≤ Real.sqrt (Fintype.card E) := by
      simpa only [sub_zero] using
        norm_sub_le_sqrt_card_of_mem_hypercubeSet hxᵤ zero_mem_hypercubeSet
    have hdiff : ψ u xᵤ - ψ v xᵤ = ⟪xᵤ, u - v⟫ := by
      dsimp only [ψ]; rw [inner_sub_right]; ring
    calc
      ψ u xᵤ - ψ v (hmax v).choose ≤ ψ u xᵤ - ψ v xᵤ := by linarith
      _ = ⟪xᵤ, u - v⟫ := hdiff
      _ ≤ ‖xᵤ‖ * ‖u - v‖ := real_inner_le_norm _ _
      _ ≤ Real.sqrt (Fintype.card E) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right hnorm_xᵤ (norm_nonneg _)
  refine abs_sub_le_iff.2 ⟨hbound w₁ w₂, ?_⟩
  simpa only [norm_sub_rev] using hbound w₂ w₁

/-- For normalized submodular `H` and `0 ≤ ρ`, `∂ (dsH H ρ)(x)` is nonempty and compact. -/
theorem subdifferential_dsH_nonempty_and_isCompact [DecidableEq E] {H : Finset E → ℝ}
    (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ E) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x).Nonempty ∧
      IsCompact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x) := by
  have himg : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x =
      (fun w ↦ w + ρ • x) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
          (fun z : EuclideanSpace ℝ E ↦ ((lovaszExtension H z.ofLp : ℝ) : EReal)) x := by
    ext y
    have heq : dsH H ρ = fun z ↦
        ((lovaszExtension H z.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) :=
      funext (dsH_def H ρ)
    rw [heq, subdifferential_add_half_sq_iff hρ (inGamma0_lovaszExtension hH0 hH).convex_epigraph]
    constructor
    · intro hy; exact ⟨y - ρ • x, hy, sub_add_cancel y (ρ • x)⟩
    · rintro ⟨w, hw, rfl⟩; simpa only [add_sub_cancel_right] using hw
  rw [himg]
  exact ⟨(subdifferential_lovaszExtension_nonempty hH0 hH x).image _,
    (isCompact_subdifferential_lovaszExtension hH0 hH x).image
      (continuous_id.add continuous_const)⟩

/-- **Unconditional attainment of the CDCA dual subproblem (`eq:CDCA-y`) for
`(dsG G ρ, dsH H ρ)`**: for every `x : EuclideanSpace ℝ E`, `cdcaPhi (dsG G ρ) x` attains its
minimum over `∂ (dsH H ρ)(x)`. -/
theorem exists_isMinOn_cdcaPhi_dsG_dsH [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : EuclideanSpace ℝ E) :
    ∃ yHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x,
      IsMinOn (cdcaPhi (dsG G ρ) x)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x) yHat := by
  obtain ⟨hfin, hcont_conj⟩ := fenchelConjugate_dsG_finite_and_continuous hG0 hG ρ
  obtain ⟨hne, hcomp⟩ := subdifferential_dsH_nonempty_and_isCompact hH0 hH hρ x
  let φReal : EuclideanSpace ℝ E → ℝ := fun w ↦
    ⟪w, x⟫ - (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) w).toReal
  have hφ_cont : Continuous φReal := (continuous_id.inner continuous_const).sub hcont_conj
  obtain ⟨yHat, hyHat, hmin_real⟩ := hcomp.exists_isMinOn hne hφ_cont.continuousOn
  refine ⟨yHat, hyHat, fun y hy ↦ ?_⟩
  change cdcaPhi (dsG G ρ) x yHat ≤ cdcaPhi (dsG G ρ) x y
  have hcoe : ∀ w : EuclideanSpace ℝ E, cdcaPhi (dsG G ρ) x w = (φReal w : EReal) := fun w ↦ by
    rw [cdcaPhi_def, ← EReal.coe_toReal (hfin w).2 (hfin w).1, ← EReal.coe_sub]
  rw [hcoe yHat, hcoe y, EReal.coe_le_coe_iff]
  exact hmin_real hy

end DCDualSubproblemAttainment

/-! ### Concave `ε`-superdifferential, approximate FW (`eq:FW-concave`), and Corollary 4.1 -/

section ApproxFrankWolfe

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The concave `ε`-superdifferential `∂_ε^{\mathrm{conc}} φ(w)` (`preliminaries.tex:100`):
`s ∈ ∂_ε^{\mathrm{conc}} φ(w) ↔ -s ∈ ∂_ε (-φ)(w)`. -/
def concaveEpsSuperdifferential (φ : H → EReal) (ε : ℝ) (w : H) : Set H :=
  {s : H | -s ∈ TauCeti.epsSubdifferential (innerₗ H) (fun u ↦ -φ u) ε w}

/-- Definitional formula for `concaveEpsSuperdifferential`. -/
theorem concaveEpsSuperdifferential_def (φ : H → EReal) (ε : ℝ) (w : H) :
    concaveEpsSuperdifferential φ ε w =
      {s : H | -s ∈ TauCeti.epsSubdifferential (innerₗ H) (fun u ↦ -φ u) ε w} := by
  rfl

@[simp, grind =]
theorem mem_concaveEpsSuperdifferential_iff {φ : H → EReal} {ε : ℝ} {w s : H} :
    s ∈ concaveEpsSuperdifferential φ ε w ↔
      -s ∈ TauCeti.epsSubdifferential (innerₗ H) (fun u ↦ -φ u) ε w := by
  rfl

/-- Explicit concave `ε`-supergradient overestimator characterization (`preliminaries.tex:100`):
when `φ` never takes `⊤`, `s ∈ concaveEpsSuperdifferential φ ε w` iff `φ w` is finite and
`φ u ≤ φ w + (⟪s, u - w⟫ + ε)` for every `u : H`. -/
theorem mem_concaveEpsSuperdifferential_iff_forall_le {φ : H → EReal}
    (htop : ∀ u : H, φ u ≠ ⊤) {ε : ℝ} {w s : H} :
    s ∈ concaveEpsSuperdifferential φ ε w ↔
      φ w ≠ ⊥ ∧ φ w ≠ ⊤ ∧ ∀ u : H, φ u ≤ φ w + ((⟪s, u - w⟫ + ε : ℝ) : EReal) := by
  have hneg_bot : ∀ u : H, -φ u ≠ ⊥ := fun u ↦ by simp [htop u]
  rw [mem_concaveEpsSuperdifferential_iff]
  by_cases hw_bot : φ w = ⊥
  · have hempty : TauCeti.epsSubdifferential (innerₗ H) (fun u ↦ -φ u) ε w = ∅ :=
      TauCeti.epsSubdifferential_eq_empty_of_eq_top (innerₗ H) (by simp [hw_bot])
    simp [hempty, hw_bot]
  · have hneg_w_top : -φ w ≠ ⊤ := by simp [hw_bot]
    rw [TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ H) hneg_bot hneg_w_top]
    simp only [ne_eq, htop w, not_false_eq_true, hw_bot, true_and]
    constructor
    · intro h u
      rcases eq_or_ne (φ u) ⊥ with hu_bot | hu_bot
      · rw [hu_bot]; exact bot_le
      · have hneg_u_top : -φ u ≠ ⊤ := by simp [hu_bot]
        have hu := h u hneg_u_top
        rw [ereal_neg_toReal, ereal_neg_toReal, innerₗ_apply_apply, inner_neg_right,
          real_inner_comm] at hu
        rw [← EReal.coe_toReal (htop u) hu_bot, ← EReal.coe_toReal (htop w) hw_bot,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
    · intro h u hneg_u_top
      have hu_bot : φ u ≠ ⊥ := by intro hb; simp [hb] at hneg_u_top
      have hu := h u
      rw [← EReal.coe_toReal (htop u) hu_bot, ← EReal.coe_toReal (htop w) hw_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
      rw [ereal_neg_toReal, ereal_neg_toReal, innerₗ_apply_apply, inner_neg_right,
        real_inner_comm]
      linarith

/-- **Exact superdifferential identity (`DSviaCDCA.tex:19`)**: for any `g : H → EReal` and
`x w z : H`, `x - z ∈ ∂_ε^{\mathrm{conc}} (cdcaPhi g x)(w) ↔ z ∈ ∂_ε g⋆(w)`. -/
theorem sub_mem_concaveEpsSuperdifferential_cdcaPhi_iff {g : H → EReal} {ε : ℝ} {x w z : H} :
    x - z ∈ concaveEpsSuperdifferential (cdcaPhi g x) ε w ↔
      z ∈ TauCeti.epsSubdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) ε w := by
  rw [mem_concaveEpsSuperdifferential_iff, neg_sub]
  have hfn : (fun u : H ↦ -cdcaPhi g x u) =
      fun u ↦ TauCeti.fenchelConjugate (innerₗ H) g u + ((innerₗ H u (-x) + 0 : ℝ) : EReal) := by
    ext u
    rw [neg_cdcaPhi_eq, innerₗ_apply_apply, inner_neg_right, add_zero, sub_eq_add_neg,
      EReal.coe_neg]
  rw [hfn, TauCeti.mem_epsSubdifferential_add_affine_iff (innerₗ H) (-x) 0, sub_neg_eq_add,
    sub_add_cancel]

/-- Set-level inclusion `x - ∂_ε g⋆(w) ⊆ ∂_ε^{\mathrm{conc}} (cdcaPhi g x)(w)` (`eq:FW-concave`). -/
theorem sub_epsSubdifferential_subset_concaveEpsSuperdifferential_cdcaPhi
    (g : H → EReal) (ε : ℝ) (x w : H) :
    (fun z ↦ x - z) '' TauCeti.epsSubdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) g) ε w ⊆
      concaveEpsSuperdifferential (cdcaPhi g x) ε w := by
  rintro _ ⟨z, hz, rfl⟩
  exact sub_mem_concaveEpsSuperdifferential_cdcaPhi_iff.2 hz

/-- The Frank–Wolfe stationarity gap `gap(w) = sup_{u ∈ S} ⟪s, w - u⟫` (`DSviaCDCA.tex:26`). -/
def fwGap (S : Set H) (s w : H) : ℝ :=
  sSup ((fun u : H ↦ ⟪s, w - u⟫) '' S)

/-- Definitional formula for `fwGap`. -/
theorem fwGap_def (S : Set H) (s w : H) :
    fwGap S s w = sSup ((fun u : H ↦ ⟪s, w - u⟫) '' S) := by
  rfl

/-- If `v ∈ S` minimizes `u ↦ ⟪s, u⟫` on `S`, then `⟪s, w - v⟫` is the attained maximum in
`fwGap S s w`, so `fwGap S s w = ⟪s, w - v⟫`. -/
theorem isGreatest_and_fwGap_eq_of_isMinOn {S : Set H} {s w v : H} (hv : v ∈ S)
    (hmin : IsMinOn (fun u : H ↦ ⟪s, u⟫) S v) :
    IsGreatest ((fun u : H ↦ ⟪s, w - u⟫) '' S) ⟪s, w - v⟫ ∧ fwGap S s w = ⟪s, w - v⟫ := by
  have hgr : IsGreatest ((fun u : H ↦ ⟪s, w - u⟫) '' S) ⟪s, w - v⟫ := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hvu : ⟪s, v⟫ ≤ ⟪s, u⟫ := hmin hu
    dsimp only
    rw [inner_sub_right, inner_sub_right]
    linarith
  exact ⟨hgr, hgr.csSup_eq⟩

/-- **Approximate Frank–Wolfe sequence with greedy unit step `γ_t = 1` (`eq:FW-concave`)** for
minimizing `cdcaPhi g x` over `∂h(x)`: starts at `wSeq 0 ∈ ∂h(x)`, picks `sSeq t ∈ ∂_ε φ_k(wSeq t)`,
and updates `wSeq (t + 1) = v^t ∈ argmin_{u ∈ ∂h(x)} ⟪sSeq t, u⟫`. -/
structure IsApproxFWConcaveSeq (g h : H → EReal) (x : H) (ε : ℝ) (wSeq sSeq : ℕ → H) : Prop where
  eps_nonneg : 0 ≤ ε
  init_mem : wSeq 0 ∈ TauCeti.subdifferential (innerₗ H) h x
  supergrad_mem : ∀ t : ℕ, sSeq t ∈ concaveEpsSuperdifferential (cdcaPhi g x) ε (wSeq t)
  next_mem : ∀ t : ℕ, wSeq (t + 1) ∈ TauCeti.subdifferential (innerₗ H) h x
  next_isMinOn : ∀ t : ℕ, IsMinOn (fun u : H ↦ ⟪sSeq t, u⟫)
    (TauCeti.subdifferential (innerₗ H) h x) (wSeq (t + 1))

/-- Every iterate `wSeq t` of `IsApproxFWConcaveSeq` belongs to `∂h(x)`. -/
theorem IsApproxFWConcaveSeq.mem_subdifferential {g h : H → EReal} {x : H} {ε : ℝ}
    {wSeq sSeq : ℕ → H} (hfw : IsApproxFWConcaveSeq g h x ε wSeq sSeq) :
    ∀ t : ℕ, wSeq t ∈ TauCeti.subdifferential (innerₗ H) h x
  | 0 => hfw.init_mem
  | t + 1 => hfw.next_mem t

/-- **DCA component `g' = δ_{∂h(x)} ∈ Γ₀` (`appendix-proofs.tex:349`)**: whenever `∂h(x)` is
nonempty, `TauCeti.erealIndicator (∂h(x))` belongs to `Γ₀`. -/
theorem inGamma0_erealIndicator_subdifferential (h : H → EReal) {x : H}
    (hne : (TauCeti.subdifferential (innerₗ H) h x).Nonempty) :
    TauCeti.InGamma0 (TauCeti.erealIndicator (TauCeti.subdifferential (innerₗ H) h x)) := by
  rw [TauCeti.inGamma0_iff, TauCeti.isProper_erealIndicator_iff,
    TauCeti.convex_epigraph_erealIndicator_iff, TauCeti.lowerSemicontinuous_erealIndicator_iff]
  refine ⟨hne, TauCeti.convex_subdifferential (innerₗ H) h x, ?_⟩
  refine TauCeti.isClosed_subdifferential (innerₗ H) (fun z ↦ ?_) h x
  have hfn : ⇑(innerₗ H z) = fun y : H ↦ ⟪z, y⟫ := funext fun _ ↦ rfl
  rw [hfn]
  exact continuous_const.inner continuous_id

omit [InnerProductSpace ℝ H] in
private lemma lowerSemicontinuous_add_coe_real {φ : H → EReal} (hbot : ∀ w, φ w ≠ ⊥)
    (hlsc : LowerSemicontinuous φ) {ψ : H → ℝ} (hψ : Continuous ψ) :
    LowerSemicontinuous (fun w ↦ φ w + (ψ w : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  induction y with
  | top =>
    rw [show (fun w ↦ φ w + (ψ w : EReal)) ⁻¹' Set.Ioi (⊤ : EReal) = ∅ from
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_top_lt (Set.mem_Ioi.1 (Set.mem_preimage.1 h))]
    exact isOpen_empty
  | bot =>
    rw [show (fun w ↦ φ w + (ψ w : EReal)) ⁻¹' Set.Ioi (⊥ : EReal) = Set.univ from
      Set.eq_univ_of_forall fun z ↦ Set.mem_Ioi.2 (bot_lt_iff_ne_bot.2 fun h ↦
        (EReal.add_eq_bot_iff.1 h).elim (hbot z) (EReal.coe_ne_bot _))]
    exact isOpen_univ
  | coe r =>
    rw [isOpen_iff_eventually]; intro w hw; simp only [Set.mem_preimage, Set.mem_Ioi] at hw
    have hlt_φ : ((r - ψ w : ℝ) : EReal) < φ w := by
      rcases eq_or_ne (φ w) ⊤ with htop | htop
      · exact htop ▸ EReal.coe_lt_top _
      · rw [← EReal.coe_toReal htop (hbot w), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hw
        rw [← EReal.coe_toReal htop (hbot w), EReal.coe_lt_coe_iff]; linarith
    obtain ⟨q, hq_lo, hq_hi⟩ := EReal.lt_iff_exists_real_btwn.1 hlt_φ
    have hrq : r - q < ψ w := by linarith [EReal.coe_lt_coe_iff.1 hq_lo]
    filter_upwards [(hlsc.isOpen_preimage (q : EReal)).mem_nhds hq_hi,
      hψ.continuousAt.eventually (lt_mem_nhds hrq)] with z hz₁ hz₂
    simp only [Set.mem_preimage, Set.mem_Ioi] at hz₁ ⊢
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.top_add_coe]; exact EReal.coe_lt_top r
    · rw [← EReal.coe_toReal hzt (hbot z), EReal.coe_lt_coe_iff] at hz₁
      rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

/-- **DCA component `h' = -φ_k ∈ Γ₀` (`appendix-proofs.tex:349`)**: when `g ∈ Γ₀`, `∂h(x)` is
nonempty, and `g - h` is bounded below on `dom g`, `w ↦ -cdcaPhi g x w` belongs to `Γ₀`. -/
theorem inGamma0_neg_cdcaPhi {g h : H → EReal} (hg : TauCeti.InGamma0 g) {fStar : ℝ}
    (hlb : ∀ z : H, g z ≠ ⊤ → (fStar : EReal) ≤ g z - h z) {x : H}
    (hne : (TauCeti.subdifferential (innerₗ H) h x).Nonempty) :
    TauCeti.InGamma0 (fun w : H ↦ -cdcaPhi g x w) := by
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨_, hgw₀_top, -, -⟩ :=
    fenchelConjugate_ne_top_and_le_cdcaPhi_of_bddBelow hg.isProper hlb hw₀
  have hgw_bot : ∀ w : H, TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊥ :=
    hg.isProper.fenchelConjugate_ne_bot (innerₗ H)
  have hfn : (fun w : H ↦ -cdcaPhi g x w) =
      fun w ↦ TauCeti.fenchelConjugate (innerₗ H) g w + ((innerₗ H w (-x) + 0 : ℝ) : EReal) := by
    ext w
    rw [neg_cdcaPhi_eq, innerₗ_apply_apply, inner_neg_right, add_zero, sub_eq_add_neg,
      EReal.coe_neg]
  rw [hfn, TauCeti.inGamma0_iff]
  refine ⟨TauCeti.isProper_iff.2 ⟨fun w ↦ EReal.add_ne_bot_iff.2 ⟨hgw_bot w, EReal.coe_ne_bot _⟩,
      w₀, EReal.add_ne_top hgw₀_top (EReal.coe_ne_top _)⟩,
    (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) (-x) 0).2
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g), ?_⟩
  refine lowerSemicontinuous_add_coe_real hgw_bot
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g) ?_
  have hlin : (fun w : H ↦ innerₗ H w (-x) + 0) = fun w ↦ ⟪w, -x⟫ + 0 := funext fun _ ↦ rfl
  rw [hlin]
  exact (continuous_id.inner continuous_const).add continuous_const

/-- **Corollary 4.1 (`corr:FWconvergence`, existence form, `DSviaCDCA.tex:30-35`,
`appendix-proofs.tex:342-357`)**: via the DCA reduction `g' = δ_{∂h(x)}` and `h' = -φ_k`, for every
`0 < T` there exists `t < T` whose Frank–Wolfe gap satisfies
`fwGap (∂h(x)) (sSeq t) (wSeq t) ≤ ((cdcaPhi g x (wSeq 0)).toReal - sInf ...) / T + ε`. -/
theorem corr_fwConvergence_exists {g h : H → EReal} (hg : TauCeti.InGamma0 g) {fStar : ℝ}
    (hlb : ∀ z : H, g z ≠ ⊤ → (fStar : EReal) ≤ g z - h z) {x : H} {ε : ℝ}
    {wSeq sSeq : ℕ → H} (hfw : IsApproxFWConcaveSeq g h x ε wSeq sSeq) {T : ℕ} (hT : 0 < T) :
    ∃ t < T,
      fwGap (TauCeti.subdifferential (innerₗ H) h x) (sSeq t) (wSeq t) ≤
        ((cdcaPhi g x (wSeq 0)).toReal -
          sInf ((fun w : H ↦ (cdcaPhi g x w).toReal) ''
            TauCeti.subdifferential (innerₗ H) h x)) / (T : ℝ) + ε := by
  let S : Set H := TauCeti.subdifferential (innerₗ H) h x
  let g' : H → EReal := TauCeti.erealIndicator S
  let h' : H → EReal := fun w ↦ -cdcaPhi g x w
  have hmem : ∀ t : ℕ, wSeq t ∈ S := hfw.mem_subdifferential
  have hphi_bdd : BddBelow ((fun w : H ↦ (cdcaPhi g x w).toReal) '' S) := by
    refine ⟨(h x).toReal + fStar, ?_⟩; rintro _ ⟨w, hw, rfl⟩
    exact (fenchelConjugate_ne_top_and_le_cdcaPhi_of_bddBelow hg.isProper hlb hw).2.2.2
  have hstep : ∀ t : ℕ, fwGap S (sSeq t) (wSeq t) - ε ≤
      (cdcaPhi g x (wSeq t)).toReal - (cdcaPhi g x (wSeq (t + 1))).toReal := fun t ↦ by
    have hs_h' : -sSeq t ∈ TauCeti.epsSubdifferential (innerₗ H) h' ε (wSeq t) :=
      hfw.supergrad_mem t
    have hwNext_top : h' (wSeq (t + 1)) ≠ ⊤ := by
      obtain ⟨hbot, htop, -, -⟩ :=
        fenchelConjugate_ne_top_and_le_cdcaPhi_of_bddBelow hg.isProper hlb (hmem (t + 1))
      dsimp only [h']; rw [neg_cdcaPhi_eq, ← EReal.coe_toReal htop hbot, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hh'_ub := dcStepGap_le_of_mem_epsSubdifferential hs_h' hwNext_top
    have hg'_eq : dcStepGap g' (wSeq t) (wSeq (t + 1)) (-sSeq t) = fwGap S (sSeq t) (wSeq t) := by
      rw [dcStepGap_def]; dsimp only [g']
      rw [TauCeti.erealIndicator_of_mem (hmem t), TauCeti.erealIndicator_of_mem (hmem (t + 1)),
        EReal.toReal_zero, sub_self, zero_sub, inner_neg_left, neg_neg,
        (isGreatest_and_fwGap_eq_of_isMinOn (hmem (t + 1)) (hfw.next_isMinOn t)).2]
    have hdiff := dcStepGap_sub_dcStepGap g' h' (wSeq t) (wSeq (t + 1)) (-sSeq t)
    rw [hg'_eq] at hdiff; dsimp only [g', h'] at hdiff
    rw [TauCeti.erealIndicator_of_mem (hmem t), TauCeti.erealIndicator_of_mem (hmem (t + 1)),
      EReal.toReal_zero, ereal_neg_toReal, ereal_neg_toReal] at hdiff; linarith
  let gapFn : ℕ → ℝ := fun t ↦ fwGap S (sSeq t) (wSeq t)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    Finset.exists_min_image (Finset.range T) gapFn (Finset.nonempty_range_iff.2 hT.ne')
  have hsum : (T : ℝ) * (gapFn t₀ - ε) ≤
      (cdcaPhi g x (wSeq 0)).toReal - (cdcaPhi g x (wSeq T)).toReal := by
    calc (T : ℝ) * (gapFn t₀ - ε) = ∑ _t ∈ Finset.range T, (gapFn t₀ - ε) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, (gapFn t - ε) :=
          Finset.sum_le_sum fun t ht ↦ sub_le_sub_right (ht₀_min t ht) ε
      _ ≤ ∑ t ∈ Finset.range T,
          ((cdcaPhi g x (wSeq t)).toReal - (cdcaPhi g x (wSeq (t + 1))).toReal) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (cdcaPhi g x (wSeq 0)).toReal - (cdcaPhi g x (wSeq T)).toReal :=
          Finset.sum_range_sub' (fun t ↦ (cdcaPhi g x (wSeq t)).toReal) T
  have hsInf_le : sInf ((fun w : H ↦ (cdcaPhi g x w).toReal) '' S) ≤
      (cdcaPhi g x (wSeq T)).toReal := csInf_le hphi_bdd ⟨wSeq T, hmem T, rfl⟩
  refine ⟨t₀, Finset.mem_range.1 ht₀_mem, ?_⟩
  have hdiv : gapFn t₀ - ε ≤
      ((cdcaPhi g x (wSeq 0)).toReal -
        sInf ((fun w : H ↦ (cdcaPhi g x w).toReal) '' S)) / (T : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.2 hT), mul_comm]; linarith
  dsimp only [gapFn] at hdiv; linarith

/-- **Corollary 4.1 (`corr:FWconvergence`, `Finset.inf'` form, `DSviaCDCA.tex:30-35`)**:
`min_{t ∈ {0, …, T - 1}} gap(w^t) ≤ (φ_k(w^0) - inf_{w ∈ ∂h(x^k)} φ_k(w)) / T + ε`. -/
theorem corr_fwConvergence {g h : H → EReal} (hg : TauCeti.InGamma0 g) {fStar : ℝ}
    (hlb : ∀ z : H, g z ≠ ⊤ → (fStar : EReal) ≤ g z - h z) {x : H} {ε : ℝ}
    {wSeq sSeq : ℕ → H} (hfw : IsApproxFWConcaveSeq g h x ε wSeq sSeq) {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
        (fun t ↦ fwGap (TauCeti.subdifferential (innerₗ H) h x) (sSeq t) (wSeq t)) ≤
      ((cdcaPhi g x (wSeq 0)).toReal -
        sInf ((fun w : H ↦ (cdcaPhi g x w).toReal) ''
          TauCeti.subdifferential (innerₗ H) h x)) / (T : ℝ) + ε := by
  obtain ⟨t, ht, hle⟩ := corr_fwConvergence_exists hg hlb hfw hT
  exact (Finset.inf'_le _ (Finset.mem_range.2 ht)).trans hle

/-- **DCA primal update identity for `g' = δ_S` (`appendix-proofs.tex:347`)**: for `v ∈ S`,
`v` minimizes `u ↦ ⟪s, u⟫` over `S` iff `-s ∈ ∂ (δ_S)(v)` (and hence `v ∈ ∂ (δ_S)⋆(-s)`). -/
theorem isMinOn_inner_iff_neg_mem_subdifferential_erealIndicator {S : Set H} {s v : H}
    (hv : v ∈ S) :
    IsMinOn (fun u : H ↦ ⟪s, u⟫) S v ↔
      -s ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealIndicator S) v ∧
        v ∈ TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) (TauCeti.erealIndicator S)) (-s) := by
  have hflip : (innerₗ H).flip = innerₗ H := LinearMap.ext₂ fun _ _ ↦ by simp
  constructor
  · intro hmin
    have hsub : -s ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealIndicator S) v := by
      rw [TauCeti.mem_subdifferential_iff, TauCeti.erealIndicator_of_mem hv]
      refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun u ↦ ?_⟩
      by_cases hu : u ∈ S
      · rw [TauCeti.erealIndicator_of_mem hu, zero_add, innerₗ_apply_apply, inner_neg_right,
          inner_sub_left, EReal.coe_nonpos]
        have hvu : ⟪s, v⟫ ≤ ⟪s, u⟫ := hmin hu
        linarith [real_inner_comm s u, real_inner_comm s v]
      · rw [TauCeti.erealIndicator_of_notMem hu]; exact le_top
    exact ⟨hsub, by
      simpa only [hflip] using
        TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hsub⟩
  · rintro ⟨hsub, -⟩ u hu
    have hineq := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsub u
    rw [TauCeti.erealIndicator_of_mem hv, TauCeti.erealIndicator_of_mem hu, zero_add,
      innerₗ_apply_apply, inner_neg_right, inner_sub_left, EReal.coe_nonpos] at hineq
    change ⟪s, v⟫ ≤ ⟪s, u⟫
    linarith [real_inner_comm s u, real_inner_comm s v]

end ApproxFrankWolfe

/-- **Corollary 4.1 specialized to `(dsG G ρ, dsH H ρ)`**: since `dsG G ρ - dsH H ρ` is bounded
below on `hypercubeSet E` by `sInf (Set.range (G - H))`, `corr_fwConvergence` applies
unconditionally without an external lower-bound hypothesis. -/
theorem corr_fwConvergence_dsG_dsH {E : Type*} [Fintype E] [DecidableEq E]
    {G H : Finset E → ℝ} (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G)
    (hH0 : H ∅ = 0) {ρ ε : ℝ} (hρ : 0 ≤ ρ) {x : EuclideanSpace ℝ E}
    {wSeq sSeq : ℕ → EuclideanSpace ℝ E}
    (hfw : IsApproxFWConcaveSeq (dsG G ρ) (dsH H ρ) x ε wSeq sSeq) {T : ℕ} (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
        (fun t ↦ fwGap (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x)
          (sSeq t) (wSeq t)) ≤
      ((cdcaPhi (dsG G ρ) x (wSeq 0)).toReal -
        sInf ((fun w ↦ (cdcaPhi (dsG G ρ) x w).toReal) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x)) / (T : ℝ) + ε := by
  let F : Finset E → ℝ := fun S ↦ G S - H S
  have hF0 : F ∅ = 0 := by simp [F, hG0, hH0]
  refine corr_fwConvergence (inGamma0_dsG hG0 hG hρ) (fStar := sInf (Set.range F)) (fun z hz ↦ ?_)
    hfw hT
  have hz_cube : z ∈ hypercubeSet E := dsG_ne_top_iff.1 hz
  rw [dsG_of_mem hz_cube, dsH_eq_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hsub : lovaszExtension G z.ofLp + ρ / 2 * ‖z‖ ^ 2 -
      (lovaszExtension H z.ofLp + ρ / 2 * ‖z‖ ^ 2) = lovaszExtension F z.ofLp := by
    rw [lovaszExtension_sub_left]; ring
  rw [hsub]
  exact sInf_range_le_lovaszExtension hF0 (mem_hypercubeSet_iff.1 hz_cube)

/-! ### Proposition 4.2: Exact Frank–Wolfe Linear Oracle over `∂ h_L(x)` and `∂ (dsH H ρ)(x)` -/

section FrankWolfeLMO

/-- **Decreasing level-set partition (`prop:FWLO`, `DSviaCDCA.tex:43-45`)**: `a_0 > ⋯ > a_{m-1}`
are the distinct values of `x : E → ℝ` attained on nonempty subsets `A_0, …, A_{m-1}` covering
`E`. -/
structure IsDecreasingLevelPartition {E : Type*} [Fintype E] [DecidableEq E] (x : E → ℝ)
    {m : ℕ} (a : Fin m → ℝ) (A : Fin m → Finset E) : Prop where
  strictAnti_val : StrictAnti a
  nonempty_block : ∀ i : Fin m, (A i).Nonempty
  biUnion_eq_univ : Finset.univ.biUnion A = Finset.univ
  val_eq : ∀ i : Fin m, ∀ e ∈ A i, x e = a i

/-- Cumulative union `C_k = ⋃_{i < k} A_i` of the first `k` level sets (`DSviaCDCA.tex:45`). -/
def levelPrefix {E : Type*} [DecidableEq E] {m : ℕ} (A : Fin m → Finset E)
    (k : Fin (m + 1)) : Finset E :=
  (Finset.univ.filter fun i : Fin m ↦ i.val < k.val).biUnion A

/-- Definitional formula for `levelPrefix`. -/
theorem levelPrefix_def {E : Type*} [DecidableEq E] {m : ℕ} (A : Fin m → Finset E)
    (k : Fin (m + 1)) :
    levelPrefix A k = (Finset.univ.filter fun i : Fin m ↦ i.val < k.val).biUnion A := by
  rfl

variable {E : Type*} [Fintype E]

/-- Every vector `x : E → ℝ` admits a canonical `IsDecreasingLevelPartition`. -/
theorem exists_isDecreasingLevelPartition [DecidableEq E] (x : E → ℝ) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (A : Fin m → Finset E), IsDecreasingLevelPartition x a A := by
  let vals : Finset ℝ := Finset.univ.image x
  let m : ℕ := vals.card
  let iso : Fin m ≃o vals := vals.orderIsoOfFin rfl
  let rev : Fin m ≃ Fin m := Fin.revPerm
  let a : Fin m → ℝ := fun i ↦ (iso (rev i)).1
  let A : Fin m → Finset E := fun i ↦ Finset.univ.filter fun e ↦ x e = a i
  refine ⟨m, a, A, ?_⟩
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_, fun i e he ↦ (Finset.mem_filter.1 he).2⟩
  · exact iso.strictMono (Fin.rev_lt_rev.2 hij)
  · obtain ⟨e, _, hxe⟩ := Finset.mem_image.1 (iso (rev i)).2
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, hxe⟩⟩
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
    have hx_mem : x e ∈ vals := Finset.mem_image_of_mem x (Finset.mem_univ e)
    let j : Fin m := rev (iso.symm ⟨x e, hx_mem⟩)
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩⟩
    simp [a, j, rev]

private lemma disjoint_of_isDecreasingLevelPartition [DecidableEq E] {x : E → ℝ} {m : ℕ}
    {a : Fin m → ℝ} {A : Fin m → Finset E} (hpart : IsDecreasingLevelPartition x a A)
    {i j : Fin m} (hij : i ≠ j) : Disjoint (A i) (A j) := by
  rw [Finset.disjoint_left]
  intro e hei hej
  have h1 := hpart.val_eq i e hei
  have h2 := hpart.val_eq j e hej
  exact hpart.strictAnti_val.injective.ne hij (h1.symm.trans h2)

/-- Under `IsDecreasingLevelPartition x a A` and `Antitone (x ∘ σ)`, every cumulative level set
`levelPrefix A k` coincides with the greedy prefix `chainPrefix σ` of cardinality `|C_k|`
(`S^σ_{|C_i|} = C_i` in `appendix-proofs.tex:370`). -/
theorem chainPrefix_levelPrefix_eq [DecidableEq E] {x : E → ℝ} {m : ℕ} {a : Fin m → ℝ}
    {A : Fin m → Finset E} (hpart : IsDecreasingLevelPartition x a A)
    {σ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x ∘ σ)) (k : Fin (m + 1)) :
    chainPrefix σ ⟨(levelPrefix A k).card,
      Nat.lt_succ_of_le (Finset.card_le_univ (levelPrefix A k))⟩ = levelPrefix A k := by
  set c : Fin (Fintype.card E + 1) :=
    ⟨(levelPrefix A k).card, Nat.lt_succ_of_le (Finset.card_le_univ (levelPrefix A k))⟩
  have hcard_eq : (chainPrefix σ c).card = (levelPrefix A k).card := card_chainPrefix σ c
  suffices hsub : levelPrefix A k ⊆ chainPrefix σ c from
    (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm
  intro e₁ he₁
  by_contra hnot₁
  have hex : ∃ e₂ ∈ chainPrefix σ c, e₂ ∉ levelPrefix A k := by
    by_contra hall
    push Not at hall
    have heq : chainPrefix σ c = levelPrefix A k :=
      Finset.eq_of_subset_of_card_le hall hcard_eq.ge
    exact hnot₁ (heq ▸ he₁)
  obtain ⟨e₂, he₂_in, he₂_out⟩ := hex
  rw [levelPrefix_def, Finset.mem_biUnion] at he₁
  obtain ⟨i, hi_filt, he₁i⟩ := he₁
  have hik : i.val < k.val := (Finset.mem_filter.1 hi_filt).2
  have he₂_univ : e₂ ∈ Finset.univ.biUnion A := hpart.biUnion_eq_univ.symm ▸ Finset.mem_univ e₂
  obtain ⟨j, _, he₂j⟩ := Finset.mem_biUnion.1 he₂_univ
  have hk_le_j : k.val ≤ j.val := by
    by_contra hlt
    exact he₂_out (Finset.mem_biUnion.2
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, Nat.lt_of_not_le hlt⟩, he₂j⟩)
  have hij : i < j := Fin.lt_def.2 (lt_of_lt_of_le hik hk_le_j)
  have hx_gt : x e₂ < x e₁ := by
    rw [hpart.val_eq i e₁ he₁i, hpart.val_eq j e₂ he₂j]
    exact hpart.strictAnti_val hij
  have hidx_lt : σ.symm e₁ < σ.symm e₂ := by
    by_contra hge
    have hle := hxσ (le_of_not_gt hge)
    simp only [Function.comp_apply, σ.apply_symm_apply] at hle
    linarith
  rw [mem_chainPrefix_iff] at he₂_in
  exact hnot₁ (mem_chainPrefix_iff.2 (lt_trans (Fin.lt_def.1 hidx_lt) he₂_in))

/-- **Equivalence of lexicographic tie-breaking and blockwise decreasing order on `C_i \ C_{i-1}`
(`DSviaCDCA.tex:45`)**: for `Antitone (x ∘ σ)` under `IsDecreasingLevelPartition x a A`, breaking
ties in nonincreasing order of `s` is equivalent to `s ∘ σ` being nonincreasing on every index
interval `[|C_{i-1}|, |C_i|)`. -/
theorem tieBreak_iff_blockAntitone_of_levelPartition [DecidableEq E] {x s : E → ℝ} {m : ℕ}
    {a : Fin m → ℝ} {A : Fin m → Finset E} (hpart : IsDecreasingLevelPartition x a A)
    {σ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x ∘ σ)) :
    (∀ p q : Fin (Fintype.card E), p ≤ q → x (σ p) = x (σ q) → s (σ q) ≤ s (σ p)) ↔
      ∀ (i : Fin m) (p q : Fin (Fintype.card E)),
        (levelPrefix A i.castSucc).card ≤ p.val → p ≤ q →
          q.val < (levelPrefix A i.succ).card → s (σ q) ≤ s (σ p) := by
  have hmem_block : ∀ (i : Fin m) (p : Fin (Fintype.card E)),
      σ p ∈ A i ↔
        (levelPrefix A i.castSucc).card ≤ p.val ∧ p.val < (levelPrefix A i.succ).card := by
    intro i p
    have hpref0 := chainPrefix_levelPrefix_eq hpart hxσ i.castSucc
    have hpref1 := chainPrefix_levelPrefix_eq hpart hxσ i.succ
    have hdiff : levelPrefix A i.succ \ levelPrefix A i.castSucc = A i := by
      ext e
      simp only [levelPrefix_def, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ, not_exists, not_and]
      constructor
      · rintro ⟨⟨j, hj_lt, hej⟩, hnot⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj_lt with hj | hjeq
        · exact (hnot j hj hej).elim
        · exact Fin.ext hjeq ▸ hej
      · intro hei
        refine ⟨⟨i, Nat.lt_succ_self i.val, hei⟩, fun j hj hej ↦ ?_⟩
        exact Finset.disjoint_left.1
          (disjoint_of_isDecreasingLevelPartition hpart (Fin.ne_of_gt (Fin.lt_def.2 hj))) hei hej
    conv_lhs =>
      rw [← hdiff, ← hpref1, ← hpref0, Finset.mem_sdiff, mem_chainPrefix_iff, mem_chainPrefix_iff,
        σ.symm_apply_apply, not_lt, and_comm]
  constructor
  · intro htie i p q hp hpq hq
    have hpA : σ p ∈ A i := (hmem_block i p).2 ⟨hp, lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hpq) hq⟩
    have hqA : σ q ∈ A i := (hmem_block i q).2 ⟨le_trans hp (Fin.le_iff_val_le_val.1 hpq), hq⟩
    exact htie p q hpq ((hpart.val_eq i _ hpA).trans (hpart.val_eq i _ hqA).symm)
  · intro hblock p q hpq hxeq
    have hp_univ : σ p ∈ Finset.univ.biUnion A := hpart.biUnion_eq_univ.symm ▸ Finset.mem_univ _
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.1 hp_univ
    have hq_univ : σ q ∈ Finset.univ.biUnion A := hpart.biUnion_eq_univ.symm ▸ Finset.mem_univ _
    obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.1 hq_univ
    have hij : i = j := hpart.strictAnti_val.injective
      ((hpart.val_eq i _ hpi).symm.trans (hxeq.trans (hpart.val_eq j _ hqj)))
    subst hij
    exact hblock i p q ((hmem_block i p).1 hpi).1 hpq ((hmem_block i q).1 hqj).2

/-- **Proposition 4.2, lexicographic tie-breaking form (`prop:FWLO`, `DSviaCDCA.tex:42-47`)**:
for normalized submodular `H`, if `σ` orders `x.ofLp` nonincreasingly and breaks ties in
nonincreasing order of `s.ofLp`, then `WithLp.toLp 2 (greedyVec H σ)` maximizes `⟪s, w⟫` over
`w ∈ ∂ h_L(x)`. -/
theorem prop_fwLO_tieBreak [DecidableEq E] {H : Finset E → ℝ} (hH0 : H ∅ = 0)
    (hH : TauCeti.IsSubmodular H) (x s : EuclideanSpace ℝ E)
    {σ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x.ofLp ∘ σ))
    (hsσ : ∀ p q, p ≤ q → x.ofLp (σ p) = x.ofLp (σ q) → s.ofLp (σ q) ≤ s.ofLp (σ p)) :
    IsGreatest ((fun w : EuclideanSpace ℝ E ↦ ⟪s, w⟫) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
          (fun z : EuclideanSpace ℝ E ↦ ((lovaszExtension H z.ofLp : ℝ) : EReal)) x)
      ⟪s, WithLp.toLp 2 (greedyVec H σ)⟫ := by
  have hgr := isGreatest_subdifferential_greedyVec_of_tieBreak hH0 hH hxσ hsσ
  have hx : WithLp.toLp 2 x.ofLp = x := by rfl
  have hs : WithLp.toLp 2 s.ofLp = s := by rfl
  rw [hx, hs] at hgr
  rwa [euclideanSpace_inner_eq_sum, WithLp.ofLp_toLp]

/-- **Proposition 4.2, level-set partition form (`prop:FWLO`, `DSviaCDCA.tex:42-47`,
`appendix-proofs.tex:359-371`)**: under `IsDecreasingLevelPartition x.ofLp a A`, if `σ` orders
`x.ofLp` nonincreasingly and orders `s.ofLp` nonincreasingly on each block `[|C_{i-1}|, |C_i|)`,
then `WithLp.toLp 2 (greedyVec H σ)` maximizes `⟪s, w⟫` over `w ∈ ∂ h_L(x)`. -/
theorem prop_fwLO_partition [DecidableEq E] {H : Finset E → ℝ} (hH0 : H ∅ = 0)
    (hH : TauCeti.IsSubmodular H) (x s : EuclideanSpace ℝ E)
    {m : ℕ} {a : Fin m → ℝ} {A : Fin m → Finset E}
    (hpart : IsDecreasingLevelPartition x.ofLp a A)
    {σ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x.ofLp ∘ σ))
    (hblock : ∀ (i : Fin m) (p q : Fin (Fintype.card E)),
      (levelPrefix A i.castSucc).card ≤ p.val → p ≤ q →
        q.val < (levelPrefix A i.succ).card → s.ofLp (σ q) ≤ s.ofLp (σ p)) :
    IsGreatest ((fun w : EuclideanSpace ℝ E ↦ ⟪s, w⟫) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
          (fun z : EuclideanSpace ℝ E ↦ ((lovaszExtension H z.ofLp : ℝ) : EReal)) x)
      ⟪s, WithLp.toLp 2 (greedyVec H σ)⟫ :=
  prop_fwLO_tieBreak hH0 hH x s hxσ
    ((tieBreak_iff_blockAntitone_of_levelPartition hpart hxσ).2 hblock)

/-- **Exact Frank–Wolfe LMO minimizer over `∂ (dsH H ρ)(x)` (`eq:FW-LO`, `DSviaCDCA.tex:20`)**:
if `σ` sorts `x.ofLp` nonincreasingly and breaks ties in nondecreasing order of `s.ofLp`
(equivalently nonincreasing order of `(-s).ofLp`), then `v = WithLp.toLp 2 (greedyVec H σ) + ρ • x`
minimizes `⟪s, u⟫` over `u ∈ ∂ (dsH H ρ)(x)`. -/
theorem isLeast_subdifferential_dsH_greedyVec [DecidableEq E] {H : Finset E → ℝ}
    (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x s : EuclideanSpace ℝ E) {σ : Fin (Fintype.card E) ≃ E} (hxσ : Antitone (x.ofLp ∘ σ))
    (hsσ : ∀ p q, p ≤ q → x.ofLp (σ p) = x.ofLp (σ q) → s.ofLp (σ p) ≤ s.ofLp (σ q)) :
    let v : EuclideanSpace ℝ E := WithLp.toLp 2 (greedyVec H σ) + ρ • x
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x ∧
      IsMinOn (fun u : EuclideanSpace ℝ E ↦ ⟪s, u⟫)
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x) v ∧
      IsLeast ((fun u : EuclideanSpace ℝ E ↦ ⟪s, u⟫) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x)
        ⟪s, v⟫ := by
  intro v
  have hv_mem : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x :=
    greedyVec_add_smul_mem_subdifferential_dsH hH0 hH hρ x hxσ
  have hneg_tie : ∀ p q, p ≤ q → x.ofLp (σ p) = x.ofLp (σ q) →
      (-s).ofLp (σ q) ≤ (-s).ofLp (σ p) := fun p q hpq hxeq ↦
    neg_le_neg (hsσ p q hpq hxeq)
  have hmax := prop_fwLO_tieBreak hH0 hH x (-s) hxσ hneg_tie
  have hmin : IsMinOn (fun u : EuclideanSpace ℝ E ↦ ⟪s, u⟫)
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x) v := by
    intro u hu
    have heq : dsH H ρ = fun z ↦
        ((lovaszExtension H z.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) :=
      funext (dsH_def H ρ)
    have hu_sub : u - ρ • x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
        (fun z : EuclideanSpace ℝ E ↦ ((lovaszExtension H z.ofLp : ℝ) : EReal)) x := by
      rwa [heq, subdifferential_add_half_sq_iff hρ
        (inGamma0_lovaszExtension hH0 hH).convex_epigraph] at hu
    have hle := hmax.2 ⟨u - ρ • x, hu_sub, rfl⟩
    dsimp only at hle
    rw [inner_neg_left, inner_neg_left, inner_sub_right] at hle
    change ⟪s, v⟫ ≤ ⟪s, u⟫
    dsimp only [v]
    rw [inner_add_right]
    linarith
  refine ⟨hv_mem, hmin, ⟨⟨v, hv_mem, rfl⟩, ?_⟩⟩
  rintro _ ⟨u, hu, rfl⟩; exact hmin hu

/-- **Explicit greedy-LMO construction of `IsApproxFWConcaveSeq` on `(dsG G ρ, dsH H ρ)`
(`eq:FW-concave` + `prop:FWLO`, `DSviaCDCA.tex:17-55`)**: for normalized submodular `G, H`,
`0 ≤ ρ`, `0 ≤ ε`, any primal point `x : EuclideanSpace ℝ E`, and any initial subgradient
`w₀ ∈ ∂ (dsH H ρ)(x)`, iterating `z_t ∈ ∂_ε (dsG G ρ)⋆(w^t)`, `s^t = x - z_t ∈ ∂_ε φ_k(w^t)`, and
tie-breaking greedy linear minimization `w^{t+1} = greedyVec H σ_t + ρ • x` produces a valid
`IsApproxFWConcaveSeq (dsG G ρ) (dsH H ρ) x ε wSeq sSeq` starting at `w₀`. -/
theorem exists_isApproxFWConcaveSeq_dsG_dsH [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (x : EuclideanSpace ℝ E)
    {w₀ : EuclideanSpace ℝ E}
    (hw₀ : w₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x) :
    ∃ wSeq sSeq : ℕ → EuclideanSpace ℝ E,
      wSeq 0 = w₀ ∧ IsApproxFWConcaveSeq (dsG G ρ) (dsH H ρ) x ε wSeq sSeq := by
  have hone : ∀ w : EuclideanSpace ℝ E, ∃ s wNext : EuclideanSpace ℝ E,
      s ∈ concaveEpsSuperdifferential (cdcaPhi (dsG G ρ) x) ε w ∧
        wNext ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x ∧
        IsMinOn (fun u ↦ ⟪s, u⟫)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x) wNext := fun w ↦ by
    have hdom : w ∈ domSubdiff
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) := by
      rw [domSubdiff_fenchelConjugate_dsG_eq hG0 hG ρ]; exact Set.mem_univ w
    obtain ⟨z, hz_exact⟩ := mem_domSubdiff_iff.1 hdom
    have hz : z ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) ε w :=
      TauCeti.subdifferential_subset_epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) hε hz_exact
    let s : EuclideanSpace ℝ E := x - z
    have hs : s ∈ concaveEpsSuperdifferential (cdcaPhi (dsG G ρ) x) ε w :=
      sub_mem_concaveEpsSuperdifferential_cdcaPhi_iff.2 hz
    obtain ⟨σ, hxσ, htie⟩ := exists_equiv_antitone_tieBreak x.ofLp (-s).ofLp
    have hsσ : ∀ p q, p ≤ q → x.ofLp (σ p) = x.ofLp (σ q) → s.ofLp (σ p) ≤ s.ofLp (σ q) :=
      fun p q hpq hxeq ↦ neg_le_neg_iff.1 (htie p q hpq hxeq)
    obtain ⟨hv_mem, hv_min, -⟩ := isLeast_subdifferential_dsH_greedyVec hH0 hH hρ x s hxσ hsσ
    exact ⟨s, WithLp.toLp 2 (greedyVec H σ) + ρ • x, hs, hv_mem, hv_min⟩
  let wSeq : ℕ → EuclideanSpace ℝ E := Nat.rec w₀ fun _ w ↦ (hone w).choose_spec.choose
  refine ⟨wSeq, fun t ↦ (hone (wSeq t)).choose, rfl,
    ⟨hε, hw₀, fun t ↦ (hone (wSeq t)).choose_spec.choose_spec.1,
      fun t ↦ (hone (wSeq t)).choose_spec.choose_spec.2.1,
      fun t ↦ (hone (wSeq t)).choose_spec.choose_spec.2.2⟩⟩

/-- **Unconditional greedy-LMO Frank–Wolfe trajectory and `O(1 / T)` gap bound on
`(dsG G ρ, dsH H ρ)` (`corr:FWconvergence` + `prop:FWLO`, `DSviaCDCA.tex:30-55`)**: for normalized
submodular `G, H`, `0 ≤ ρ`, `0 ≤ ε`, any `x : EuclideanSpace ℝ E`, and `0 < T`, there exist
approximate Frank–Wolfe sequences `(wSeq, sSeq)` satisfying
`IsApproxFWConcaveSeq (dsG G ρ) (dsH H ρ) x ε wSeq sSeq` and achieving the `O(1 / T) + ε` gap
bound. -/
theorem exists_isApproxFWConcaveSeq_and_fwGap_le_dsG_dsH [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (x : EuclideanSpace ℝ E) {T : ℕ} (hT : 0 < T) :
    ∃ wSeq sSeq : ℕ → EuclideanSpace ℝ E,
      IsApproxFWConcaveSeq (dsG G ρ) (dsH H ρ) x ε wSeq sSeq ∧
        (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
            (fun t ↦ fwGap (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x)
              (sSeq t) (wSeq t)) ≤
          ((cdcaPhi (dsG G ρ) x (wSeq 0)).toReal -
            sInf ((fun w ↦ (cdcaPhi (dsG G ρ) x w).toReal) ''
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x)) /
            (T : ℝ) + ε := by
  obtain ⟨w₀, hw₀⟩ := (subdifferential_dsH_nonempty_and_isCompact hH0 hH hρ x).1
  obtain ⟨wSeq, sSeq, -, hfw⟩ := exists_isApproxFWConcaveSeq_dsG_dsH hG0 hG hH0 hH hρ hε x hw₀
  exact ⟨wSeq, sSeq, hfw, corr_fwConvergence_dsG_dsH hG0 hG hH0 hρ hfw hT⟩

end FrankWolfeLMO

/-! ### Lemma D.1 (`lem:strongCriticalityCDCA`) and Theorem 4.3 (`thm:ConvCDCA`) -/

section CDCAStrongCriticalityAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma D.1, unconditional converse (`lem:strongCriticalityCDCA`,
`appendix-proofs.tex:376-392`)**: for `g ∈ Γ₀`, if `yHat` minimizes `cdcaPhi g xHat` over
`∂h(xHat)` and `xHat ∈ ∂_ε g⋆(yHat)`, then `IsStrongCriticalPoint g h ε xHat` holds. -/
theorem strongCriticalityCDCA_of_isMinOn [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {ε : ℝ} {xHat yHat : H}
    (hxHat_dual : xHat ∈ TauCeti.epsSubdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) g) ε yHat)
    (hmin : IsMinOn (cdcaPhi g xHat) (TauCeti.subdifferential (innerₗ H) h xHat) yHat) :
    IsStrongCriticalPoint g h ε xHat :=
  isStrongCriticalPoint_of_mem_epsSubdifferential_fenchelConjugate hg hxHat_dual hmin

/-- **Lemma D.1 at a fixed dual minimizer `yHat ∈ ∂h(xHat)` (`lem:strongCriticalityCDCA`)**:
`IsStrongCriticalPoint g h ε xHat ↔ xHat ∈ ∂_ε g⋆(yHat)`. -/
theorem strongCriticalityCDCA_iff_of_isMinOn [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {ε : ℝ} {xHat yHat : H}
    (hyHat : yHat ∈ TauCeti.subdifferential (innerₗ H) h xHat)
    (hmin : IsMinOn (cdcaPhi g xHat) (TauCeti.subdifferential (innerₗ H) h xHat) yHat) :
    IsStrongCriticalPoint g h ε xHat ↔
      xHat ∈ TauCeti.epsSubdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) g) ε yHat :=
  isStrongCriticalPoint_iff_mem_epsSubdifferential_fenchelConjugate_of_isMinOn hg hyHat hmin

/-- **Lemma D.1, conditional two-way equivalence (`lem:strongCriticalityCDCA`,
`appendix-proofs.tex:376-379`)**: whenever `cdcaPhi g xHat` attains a minimum over `∂h(xHat)`,
`xHat` is an `ε`-strong critical point of `(g, h)` iff there exists `yHat ∈ argmin_{∂h(xHat)} φ`
with `xHat ∈ ∂_ε g⋆(yHat)`. -/
theorem strongCriticalityCDCA_iff [CompleteSpace H] {g h : H → EReal}
    (hg : TauCeti.InGamma0 g) {ε : ℝ} {xHat : H}
    (harg : ∃ yHat ∈ TauCeti.subdifferential (innerₗ H) h xHat,
      IsMinOn (cdcaPhi g xHat) (TauCeti.subdifferential (innerₗ H) h xHat) yHat) :
    IsStrongCriticalPoint g h ε xHat ↔
      ∃ yHat ∈ TauCeti.subdifferential (innerₗ H) h xHat,
        IsMinOn (cdcaPhi g xHat) (TauCeti.subdifferential (innerₗ H) h xHat) yHat ∧
        xHat ∈ TauCeti.epsSubdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) g) ε yHat := by
  rw [isStrongCriticalPoint_iff_exists_mem_epsSubdifferential_fenchelConjugate hg harg]
  exact exists_congr fun yHat ↦ and_congr_right fun _ ↦ and_comm

/-- **Theorem 4.3 (`thm:ConvCDCA`, `DSviaCDCA.tex:64-69`, `appendix-proofs.tex:394-399`)**:
for `g ∈ Γ₀`, if `yk ∈ ∂h(xk)` minimizes `cdcaPhi g xk` over `∂h(xk)`, `xNext ∈ ∂_{εx} g⋆(yk)`
(not necessarily solving `eq:CDCA-x`), `g xk ≠ ⊤`, `h xNext ≠ ⊤`, and
`(g xk).toReal - (h xk).toReal - ((g xNext).toReal - (h xNext).toReal) ≤ ε`, then `xk` is an
`(ε + εx)`-strong critical point of `(g, h)`. -/
theorem thm_convCDCA [CompleteSpace H] {g h : H → EReal} (hg : TauCeti.InGamma0 g)
    {ε εx : ℝ} {xk yk xNext : H}
    (hyk : yk ∈ TauCeti.subdifferential (innerₗ H) h xk)
    (hmin : IsMinOn (cdcaPhi g xk) (TauCeti.subdifferential (innerₗ H) h xk) yk)
    (hxNext : xNext ∈ TauCeti.epsSubdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) g) εx yk)
    (hxk_g : g xk ≠ ⊤) (hxNext_h : h xNext ≠ ⊤)
    (hdesc : ((g xk).toReal - (h xk).toReal) - ((g xNext).toReal - (h xNext).toReal) ≤ ε) :
    IsStrongCriticalPoint g h (ε + εx) xk := by
  have hyk_h0 : yk ∈ TauCeti.epsSubdifferential (innerₗ H) h 0 xk := by
    rwa [TauCeti.epsSubdifferential_zero]
  have hyk_gNext : yk ∈ TauCeti.epsSubdifferential (innerₗ H) g εx xNext :=
    (mem_epsSubdifferential_iff_mem_epsSubdifferential_fenchelConjugate hg).2 hxNext
  have hyk_gk : yk ∈ TauCeti.epsSubdifferential (innerₗ H) g (ε + εx) xk := by
    simpa only [add_zero] using
      (isCriticalPoint_of_dcStep_descent_le hyk_h0 hyk_gNext hxk_g hxNext_h hdesc).2.2.1
  exact strongCriticalityCDCA_of_isMinOn hg
    ((mem_epsSubdifferential_iff_mem_epsSubdifferential_fenchelConjugate hg).1 hyk_gk) hmin

end CDCAStrongCriticalityAndConvergence

section DSDualStrongCriticality

variable {E : Type*} [Fintype E]

/-- **Lemma D.1, unconditional two-way equivalence for `(dsG G ρ, dsH H ρ)`**: since
`exists_isMinOn_cdcaPhi_dsG_dsH` guarantees attainment of `argmin` on `∂ (dsH H ρ)(xHat)`,
`IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) ε xHat` holds iff some minimizer `yHat` of `cdcaPhi` on
`∂ (dsH H ρ)(xHat)` satisfies `xHat ∈ ∂_ε (dsG G ρ)⋆(yHat)`. -/
theorem strongCriticalityCDCA_dsG_dsH_iff [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) {xHat : EuclideanSpace ℝ E} :
    IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) ε xHat ↔
      ∃ yHat ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) xHat,
        IsMinOn (cdcaPhi (dsG G ρ) xHat)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) xHat) yHat ∧
        xHat ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) ε yHat :=
  strongCriticalityCDCA_iff (inGamma0_dsG hG0 hG hρ)
    (exists_isMinOn_cdcaPhi_dsG_dsH hG0 hG hH0 hH hρ xHat)

/-- **Theorem 4.3 specialized to `(dsG G ρ, dsH H ρ)`**: for `xk ∈ hypercubeSet E`, if `yk`
minimizes `cdcaPhi (dsG G ρ) xk` over `∂ (dsH H ρ)(xk)`, `xNext ∈ ∂_{εx} (dsG G ρ)⋆(yk)`, and
`(dsF G H xk).toReal - (dsF G H xNext).toReal ≤ ε`, then
`IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) (ε + εx) xk`. -/
theorem thm_convCDCA_dsG_dsH [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ ε εx : ℝ} (hρ : 0 ≤ ρ)
    {xk yk xNext : EuclideanSpace ℝ E} (hxk : xk ∈ hypercubeSet E)
    (hyk : yk ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) xk)
    (hmin : IsMinOn (cdcaPhi (dsG G ρ) xk)
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) xk) yk)
    (hxNext : xNext ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx yk)
    (hdesc : (dsF G H xk).toReal - (dsF G H xNext).toReal ≤ ε) :
    IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) (ε + εx) xk := by
  have hxNext_cube : xNext ∈ hypercubeSet E :=
    ((mem_epsSubdifferential_fenchelConjugate_dsG_iff hG0 hG hρ).1 hxNext).1
  rw [dsF_toReal_eq_sub ρ hxk, dsF_toReal_eq_sub ρ hxNext_cube] at hdesc
  exact thm_convCDCA (inGamma0_dsG hG0 hG hρ) hyk hmin hxNext (dsG_ne_top_iff.2 hxk)
    (dsH_ne_top H ρ xNext) hdesc

end DSDualStrongCriticality

/-! ### Corollary 4.4 (`corr:LocMinCDCA`) and modular-`H` criticality equivalence -/

section DiscreteStrongLocalMinimality

variable {E : Type*} [Fintype E]

private lemma antitone_indicatorLp_of_subset [DecidableEq E] {S T : Finset E} (hST : S ⊆ T) :
    ∃ σ : Fin (Fintype.card E) ≃ E,
      Antitone ((indicatorLp T).ofLp ∘ σ) ∧ Antitone ((indicatorLp S).ofLp ∘ σ) := by
  obtain ⟨σ, hTσ, htie⟩ := exists_equiv_antitone_tieBreak (indicatorLp T).ofLp (indicatorLp S).ofLp
  refine ⟨σ, hTσ, fun i j hij ↦ ?_⟩; simp only [Function.comp_apply]
  by_cases hj : σ j ∈ S
  · have hjT : σ j ∈ T := hST hj
    have hleT := hTσ hij
    have hiT : σ i ∈ T := by by_contra hnot; simp [hjT, hnot] at hleT; linarith
    exact htie i j hij (by simp [hiT, hjT])
  · simp only [indicatorLp_ofLp, hj, ↓reduceIte]; by_cases hi : σ i ∈ S <;> simp [hi]

/-- **Common nonincreasing ordering of nested `{0, 1}`-indicators (`appendix-proofs.tex:407`)**:
whenever `X ⊆ XHat` or `XHat ⊆ X`, `indicatorLp XHat` and `indicatorLp X` share a common
nonincreasing ordering `σ : Fin |E| ≃ E`, hence `∂ h_L(1_{XHat}) ∩ ∂ h_L(1_X)` is nonempty. -/
theorem exists_common_antitone_indicatorLp [DecidableEq E] {XHat X : Finset E}
    (hcmp : X ⊆ XHat ∨ XHat ⊆ X) :
    ∃ σ : Fin (Fintype.card E) ≃ E,
      Antitone ((indicatorLp XHat).ofLp ∘ σ) ∧ Antitone ((indicatorLp X).ofLp ∘ σ) := by
  rcases hcmp with hsub | hsup
  · exact antitone_indicatorLp_of_subset hsub
  · obtain ⟨σ, hX, hHat⟩ := antitone_indicatorLp_of_subset hsup; exact ⟨σ, hHat, hX⟩

/-- **Corollary 4.4 (`corr:LocMinCDCA`, `DSviaCDCA.tex:87-92`, `appendix-proofs.tex:401-416`)**:
for normalized submodular `G, H : Finset E → ℝ` and `0 ≤ ρ`, if `indicatorLp XHat` is an
`ε`-strong critical point of `(dsG G ρ, dsH H ρ)`, then `0 ≤ ε` and `XHat` is an `ε'`-strong
local minimum of `S ↦ G S - H S` with `ε' = epsRegBound ρ (Real.sqrt (Fintype.card E)) ε`
(equal to `√(2 ρ |E| ε)` when `ε ≤ ρ |E| / 2` and `ρ |E| / 2 + ε` otherwise). -/
theorem corr_locMinCDCA [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) {XHat : Finset E}
    (hcrit : IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) ε (indicatorLp XHat)) :
    0 ≤ ε ∧
      IsEpsStrongLocalMin (fun S ↦ G S - H S)
        (epsRegBound ρ (Real.sqrt (Fintype.card E)) ε) XHat := by
  let xHat : EuclideanSpace ℝ E := indicatorLp XHat
  let ε' : ℝ := epsRegBound ρ (Real.sqrt (Fintype.card E)) ε
  obtain ⟨y_any, hy_any⟩ := (subdifferential_dsH_nonempty_and_isCompact hH0 hH hρ xHat).1
  have hε : 0 ≤ ε := TauCeti.nonneg_of_mem_epsSubdifferential
    (innerₗ (EuclideanSpace ℝ E)) (hcrit hy_any)
  have hcmp_bound : ∀ X : Finset E, X ⊆ XHat ∨ XHat ⊆ X →
      G XHat - H XHat ≤ (G X - H X) + ε' := fun X hcmp ↦ by
    let x : EuclideanSpace ℝ E := indicatorLp X
    obtain ⟨σ, hHatσ, hXσ⟩ := exists_common_antitone_indicatorLp hcmp
    let y₀ : EuclideanSpace ℝ E := WithLp.toLp 2 (greedyVec H σ)
    let hL : EuclideanSpace ℝ E → EReal := fun z ↦ ((lovaszExtension H z.ofLp : ℝ) : EReal)
    have hy₀_X : y₀ ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) hL 0 x := by
      rw [TauCeti.epsSubdifferential_zero]
      exact greedyVec_mem_subdifferential_lovaszExtension hH0 hH x hXσ
    have hy_dsH := greedyVec_add_smul_mem_subdifferential_dsH hH0 hH hρ xHat hHatσ
    have hy₀_dsG0 : y₀ ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
        (dsG0 G) ε' xHat := by
      dsimp only [xHat, ε'] at hy_dsH ⊢
      simpa only [add_sub_cancel_right] using
        mem_epsSubdifferential_dsG0_of_dsG hG0 hG hρ (hcrit hy_dsH)
    have hineq := localOptCondition_inter (g := dsG0 G) (h := hL) (add_zero ε')
      ⟨y₀, hy₀_dsG0, hy₀_X⟩ (EReal.coe_ne_top _)
      (dsG0_ne_top_iff.2 (indicatorLp_mem_hypercubeSet X))
    dsimp only [xHat, x, hL] at hineq
    rw [dsG0_of_mem (indicatorLp_mem_hypercubeSet XHat),
      dsG0_of_mem (indicatorLp_mem_hypercubeSet X), EReal.toReal_coe, EReal.toReal_coe,
      EReal.toReal_coe, EReal.toReal_coe, lovaszExtension_indicatorLp_of_map_empty hG0 XHat,
      lovaszExtension_indicatorLp_of_map_empty hH0 XHat,
      lovaszExtension_indicatorLp_of_map_empty hG0 X,
      lovaszExtension_indicatorLp_of_map_empty hH0 X] at hineq
    exact hineq
  exact ⟨hε, isEpsStrongLocalMin_iff.2
    ⟨fun X hYX ↦ hcmp_bound X (.inl hYX), fun X hXY ↦ hcmp_bound X (.inr hXY)⟩⟩

/-- Explicit piecewise formula version of Corollary 4.4 (`DSviaCDCA.tex:90`). -/
theorem corr_locMinCDCA_piecewise [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) {XHat : Finset E}
    (hcrit : IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) ε (indicatorLp XHat)) :
    IsEpsStrongLocalMin (fun S ↦ G S - H S)
      (if ε ≤ ρ * (Fintype.card E : ℝ) / 2 then
        Real.sqrt (2 * ρ * (Fintype.card E : ℝ) * ε)
      else ρ * (Fintype.card E : ℝ) / 2 + ε) XHat := by
  obtain ⟨hε, hloc⟩ := corr_locMinCDCA hG0 hG hH0 hH hρ hcrit
  rwa [epsRegBound_sqrt_nat hρ hε (Fintype.card E)] at hloc

/-- **Iteration bound for CDCA with integral iterates (`DSviaCDCA.tex:101-102`)**: if approximate
CDCA generates integral iterates `x^k = indicatorLp (XSeq k)` and `0 < ε`, then within any
`K > (F(XSeq 0) - F⋆) / ε` iterations some `XSeq k` (`k < K`) is an `ε'`-strong local minimum of
`G - H` with `ε' = epsRegBound ρ √|E| (ε + εx)`. -/
theorem cdca_integral_exists_lt_strongLocalMin [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε εx : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (XSeq : ℕ → Finset E)
    (ySeq : ℕ → EuclideanSpace ℝ E)
    (hy : ∀ k : ℕ, ySeq k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
      (dsH H ρ) (indicatorLp (XSeq k)))
    (hmin : ∀ k : ℕ, IsMinOn (cdcaPhi (dsG G ρ) (indicatorLp (XSeq k)))
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) (indicatorLp (XSeq k)))
      (ySeq k))
    (hxNext : ∀ k : ℕ, indicatorLp (XSeq (k + 1)) ∈
      TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx (ySeq k))
    {K : ℕ}
    (hK_gt : ((G (XSeq 0) - H (XSeq 0)) - sInf (Set.range fun S ↦ G S - H S)) / ε < (K : ℝ)) :
    ∃ k < K,
      IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) (ε + εx) (indicatorLp (XSeq k)) ∧
        IsEpsStrongLocalMin (fun S ↦ G S - H S)
          (epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)) (XSeq k) := by
  let F : Finset E → ℝ := fun S ↦ G S - H S
  have hsInf : ∀ S, sInf (Set.range F) ≤ F S := fun S ↦
    csInf_le (Set.finite_range F).bddBelow ⟨S, rfl⟩
  have hK_pos_real : (0 : ℝ) < (K : ℝ) :=
    lt_of_le_of_lt (div_nonneg (sub_nonneg.2 (hsInf (XSeq 0))) hε.le) hK_gt
  have hK_pos : 0 < K := Nat.cast_pos.1 hK_pos_real
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.range K)
    (fun j ↦ F (XSeq j) - F (XSeq (j + 1))) (Finset.nonempty_range_iff.2 hK_pos.ne')
  have htel : (K : ℝ) * (F (XSeq k) - F (XSeq (k + 1))) ≤ F (XSeq 0) - F (XSeq K) := by
    calc (K : ℝ) * (F (XSeq k) - F (XSeq (k + 1)))
        = ∑ _j ∈ Finset.range K, (F (XSeq k) - F (XSeq (k + 1))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range K, (F (XSeq j) - F (XSeq (j + 1))) := Finset.sum_le_sum hk_min
      _ = F (XSeq 0) - F (XSeq K) := Finset.sum_range_sub' (fun j ↦ F (XSeq j)) K
  have hdrop : (dsF G H (indicatorLp (XSeq k))).toReal -
      (dsF G H (indicatorLp (XSeq (k + 1)))).toReal ≤ ε := by
    rw [dsF_toReal_eq_sub ρ (indicatorLp_mem_hypercubeSet (XSeq k)),
      dsF_toReal_eq_sub ρ (indicatorLp_mem_hypercubeSet (XSeq (k + 1))),
      dsG_toReal_sub_dsH_toReal_indicatorLp hG0 hH0 ρ (XSeq k),
      dsG_toReal_sub_dsH_toReal_indicatorLp hG0 hH0 ρ (XSeq (k + 1))]
    have hmul := (div_lt_iff₀ hε).1 hK_gt
    nlinarith [hsInf (XSeq K)]
  have hcrit := thm_convCDCA_dsG_dsH hG0 hG hρ (indicatorLp_mem_hypercubeSet (XSeq k))
    (hy k) (hmin k) (hxNext k) hdrop
  exact ⟨k, Finset.mem_range.1 hk_mem, hcrit, (corr_locMinCDCA hG0 hG hH0 hH hρ hcrit).2⟩

/-- **Singleton subdifferential of `dsH H ρ` when `H` is modular (`DSviaCDCA.tex:126`)**:
if `H S = ∑ e ∈ S, w e` for all `S` and `0 ≤ ρ`, then
`∂ (dsH H ρ)(x) = {WithLp.toLp 2 w + ρ • x}`. -/
theorem subdifferential_dsH_modular_eq_singleton {H : Finset E → ℝ} {w : E → ℝ}
    (hmod : ∀ S : Finset E, H S = ∑ e ∈ S, w e) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ E) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x =
      {WithLp.toLp 2 w + ρ • x} := by
  classical
  have hlov : ∀ z : EuclideanSpace ℝ E,
      lovaszExtension H z.ofLp = ⟪z, WithLp.toLp 2 w⟫ := fun z ↦ by
    obtain ⟨σ, hzσ⟩ := exists_equiv_antitone z.ofLp
    rw [lovaszExtension_eq_sum_greedyVec H hzσ, euclideanSpace_inner_eq_sum, WithLp.ofLp_toLp,
      ← Equiv.sum_comp σ (fun e ↦ z.ofLp e * greedyVec H σ e),
      ← Equiv.sum_comp σ (fun e ↦ z.ofLp e * w e)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [greedyVec_sigma, hmod, hmod, chainPrefix_succ,
      Finset.sum_insert (notMem_chainPrefix_castSucc σ i), add_sub_cancel_right]
  let wLp : EuclideanSpace ℝ E := WithLp.toLp 2 w
  have hconv : Convex ℝ
      {p : EuclideanSpace ℝ E × ℝ | ((lovaszExtension H p.1.ofLp : ℝ) : EReal) ≤ p.2} := by
    have hlin : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ E ↦ ⟪z, wLp⟫) :=
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [inner_add_left, real_inner_smul_left, smul_eq_mul, le_refl]⟩
    simp_rw [hlov]
    exact (TauCeti.inGamma0_coe_of_convexOn hlin
      (continuous_id.inner continuous_const)).convex_epigraph
  have heq : dsH H ρ = fun z ↦
      ((lovaszExtension H z.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) :=
    funext (dsH_def H ρ)
  ext y; rw [heq, subdifferential_add_half_sq_iff hρ hconv, Set.mem_singleton_iff]
  have hfn : (fun z : EuclideanSpace ℝ E ↦ ((lovaszExtension H z.ofLp : ℝ) : EReal)) =
      fun z ↦ (⟪z, wLp⟫ : EReal) := funext fun z ↦ by rw [hlov z]
  rw [hfn, TauCeti.mem_subdifferential_coe_iff]; constructor
  · intro hsub
    have htest := hsub (x + ((y - ρ • x) - wLp))
    rw [add_sub_cancel_left, innerₗ_apply_apply, inner_add_left] at htest
    have hid : ⟪(y - ρ • x) - wLp, y - ρ • x⟫ - ⟪(y - ρ • x) - wLp, wLp⟫ =
        ‖(y - ρ • x) - wLp‖ ^ 2 := by rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    have hzero : (y - ρ • x) - wLp = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
    exact eq_add_of_sub_eq (sub_eq_zero.1 hzero)
  · rintro rfl z; rw [add_sub_cancel_right, innerₗ_apply_apply, inner_sub_left]; linarith

/-- **Equivalence of `(ε, 0)`-criticality and `ε`-strong criticality when `H` is modular
(`DSviaCDCA.tex:126`, `appendix-proofs.tex:566`)**. -/
theorem isCriticalPoint_iff_isStrongCriticalPoint_dsH_modular {G H : Finset E → ℝ} {w : E → ℝ}
    (hmod : ∀ S : Finset E, H S = ∑ e ∈ S, w e) {ρ ε : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ E) :
    IsCriticalPoint (dsG G ρ) (dsH H ρ) ε 0 x ↔
      IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) ε x :=
  isCriticalPoint_iff_isStrongCriticalPoint_of_singleton
    (subdifferential_dsH_modular_eq_singleton hmod hρ x)

end DiscreteStrongLocalMinimality

/-! ### CDCAR (`eq:CDCAR`) and Corollary D.2 (`corr:CDCARconv`) -/

section CDCARConvergence

variable {E : Type*} [Fintype E]

/-- **Single iteration of approximate CDCAR (`eq:CDCAR`, `DSviaCDCA.tex:110-117`,
`appendix-proofs.tex:422-424`)**: from `x^k = indicatorLp Xk`, selects `yk ∈ argmin_{∂h(x^k)} φ_k`,
`xTildeNext ∈ ∂_{εx} g⋆(yk)` (`0 ≤ εx`), and rounds `XNext = roundSet (G - H) xTildeNext`. -/
structure IsApproxCDCARStep [DecidableEq E] (G H : Finset E → ℝ) (ρ εx : ℝ)
    (Xk : Finset E) (yk xTildeNext : EuclideanSpace ℝ E) (XNext : Finset E) : Prop where
  eps_nonneg : 0 ≤ εx
  dual_mem : yk ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
    (dsH H ρ) (indicatorLp Xk)
  dual_isMinOn : IsMinOn (cdcaPhi (dsG G ρ) (indicatorLp Xk))
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) (indicatorLp Xk)) yk
  primal_mem : xTildeNext ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx yk
  round_eq : XNext = roundSet (fun S ↦ G S - H S) xTildeNext

/-- **Infinite iterate sequence of approximate CDCAR (`eq:CDCAR`)**. -/
structure IsApproxCDCARSeq [DecidableEq E] (G H : Finset E → ℝ) (ρ εx : ℝ)
    (XSeq : ℕ → Finset E) (ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E) : Prop where
  eps_nonneg : 0 ≤ εx
  step : ∀ k : ℕ, IsApproxCDCARStep G H ρ εx (XSeq k) (ySeq k) (xTildeSeq k) (XSeq (k + 1))

/-- **Unconditional existence of approximate CDCAR sequences** from any initial set `X₀ : Finset E`
whenever `G, H` are normalized submodular, `0 ≤ ρ`, and `0 ≤ εx`. -/
theorem exists_isApproxCDCARSeq [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx : ℝ} (hρ : 0 ≤ ρ) (hεx : 0 ≤ εx) (X₀ : Finset E) :
    ∃ (XSeq : ℕ → Finset E) (ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E),
      XSeq 0 = X₀ ∧ IsApproxCDCARSeq G H ρ εx XSeq ySeq xTildeSeq := by
  have hone : ∀ X : Finset E, ∃ (y xTilde : EuclideanSpace ℝ E) (XNext : Finset E),
      IsApproxCDCARStep G H ρ εx X y xTilde XNext := fun X ↦ by
    obtain ⟨y, hy, hmin⟩ := exists_isMinOn_cdcaPhi_dsG_dsH hG0 hG hH0 hH hρ (indicatorLp X)
    have hdom : y ∈ domSubdiff
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) := by
      rw [domSubdiff_fenchelConjugate_dsG_eq hG0 hG ρ]; exact Set.mem_univ y
    obtain ⟨xTilde, hxTilde_exact⟩ := mem_domSubdiff_iff.1 hdom
    exact ⟨y, xTilde, roundSet (fun S ↦ G S - H S) xTilde, ⟨hεx, hy, hmin,
      TauCeti.subdifferential_subset_epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) hεx
        hxTilde_exact, rfl⟩⟩
  let XSeq : ℕ → Finset E := Nat.rec X₀ fun _ X ↦ (hone X).choose_spec.choose_spec.choose
  exact ⟨XSeq, fun k ↦ (hone (XSeq k)).choose, fun k ↦ (hone (XSeq k)).choose_spec.choose,
    rfl, ⟨hεx, fun k ↦ (hone (XSeq k)).choose_spec.choose_spec.choose_spec⟩⟩

/-- **DCAR descent property inherited by CDCAR (`them:convergence-round-app`(b),
`appendix-proofs.tex:301-303, 424`)**: for every `tx ∈ (0, 1]`, `F(Xk) - F(XNext)` dominates
`f(1_{Xk}) - f(xTildeNext) ≥ ρ (2 - tx) / 2 * ‖1_{Xk} - xTildeNext‖^2 - εx / tx`. -/
theorem cdcar_step_descent [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx tx : ℝ} (hρ : 0 ≤ ρ) (htx₀ : 0 < tx) (htx₁ : tx ≤ 1)
    {Xk XNext : Finset E} {yk xTildeNext : EuclideanSpace ℝ E}
    (hstep : IsApproxCDCARStep G H ρ εx Xk yk xTildeNext XNext) :
    xTildeNext ∈ hypercubeSet E ∧
      (dsF G H (indicatorLp Xk)).toReal - (dsF G H xTildeNext).toReal ≤
        (G Xk - H Xk) - (G XNext - H XNext) ∧
      ρ * (2 - tx) / 2 * ‖indicatorLp Xk - xTildeNext‖ ^ 2 - εx / tx ≤
        (dsF G H (indicatorLp Xk)).toReal - (dsF G H xTildeNext).toReal := by
  have hxTilde_cube : xTildeNext ∈ hypercubeSet E :=
    ((mem_epsSubdifferential_fenchelConjugate_dsG_iff hG0 hG hρ).1 hstep.primal_mem).1
  let F : Finset E → ℝ := fun S ↦ G S - H S
  have hF0 : F ∅ = 0 := by simp [F, hG0, hH0]
  have hround : F XNext ≤ (dsF G H xTildeNext).toReal := by
    rw [hstep.round_eq, dsF_of_mem hxTilde_cube, EReal.toReal_coe, ← lovaszExtension_sub_left]
    exact roundSet_le_lovaszExtension hF0 hxTilde_cube
  have hXk_eq : (dsF G H (indicatorLp Xk)).toReal = F Xk := by
    rw [dsF_toReal_eq_sub ρ (indicatorLp_mem_hypercubeSet Xk),
      dsG_toReal_sub_dsH_toReal_indicatorLp hG0 hH0 ρ Xk]
  have hdrop : (dsF G H (indicatorLp Xk)).toReal - (dsF G H xTildeNext).toReal ≤
      F Xk - F XNext := by linarith
  have hyk_g := (mem_epsSubdifferential_iff_mem_epsSubdifferential_fenchelConjugate
    (inGamma0_dsG hG0 hG hρ)).2 hstep.primal_mem
  have hg_lb := le_dcStepGap_of_mem_epsSubdifferential_stronglyConvex
    (isStronglyConvexEReal_dsG hG0 hG hρ) htx₀ htx₁ hyk_g
    (dsG_ne_top_iff.2 (indicatorLp_mem_hypercubeSet Xk))
  have hh_ub : dcStepGap (dsH H ρ) (indicatorLp Xk) xTildeNext yk ≤
      -ρ / 2 * ‖indicatorLp Xk - xTildeNext‖ ^ 2 := by
    have hsc := toReal_add_le_toReal_of_mem_subdifferential_stronglyConvex
      (isStronglyConvexEReal_dsH hH0 hH hρ) hstep.dual_mem (dsH_ne_top H ρ xTildeNext)
    rw [← neg_sub (indicatorLp Xk) xTildeNext, inner_neg_right, norm_neg] at hsc
    rw [dcStepGap_def]; linarith
  have hgap := dcStepGap_sub_dcStepGap (dsG G ρ) (dsH H ρ) (indicatorLp Xk) xTildeNext yk
  rw [← dsF_toReal_eq_sub ρ (indicatorLp_mem_hypercubeSet Xk),
    ← dsF_toReal_eq_sub ρ hxTilde_cube] at hgap
  refine ⟨hxTilde_cube, hdrop, ?_⟩
  have hcoef : ρ * (1 - tx) / 2 * ‖indicatorLp Xk - xTildeNext‖ ^ 2 -
      (-ρ / 2 * ‖indicatorLp Xk - xTildeNext‖ ^ 2) =
      ρ * (2 - tx) / 2 * ‖indicatorLp Xk - xTildeNext‖ ^ 2 := by ring
  linarith

/-- **Corollary D.2, single-step stopping guarantee (`corr:CDCARconv`,
`appendix-proofs.tex:422-431`)**: if an approximate CDCAR step satisfies
`(G Xk - H Xk) - (G XNext - H XNext) ≤ ε` (`0 ≤ ε`), then `indicatorLp Xk` is an
`(ε + εx)`-strong critical point of `(dsG G ρ, dsH H ρ)` and `Xk` is an `ε'`-strong local minimum
of `G - H` with `ε' = epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)`. -/
theorem corr_cdcarConv_step [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε εx : ℝ} (hρ : 0 ≤ ρ) {Xk XNext : Finset E} {yk xTildeNext : EuclideanSpace ℝ E}
    (hstep : IsApproxCDCARStep G H ρ εx Xk yk xTildeNext XNext)
    (hdesc : (G Xk - H Xk) - (G XNext - H XNext) ≤ ε) :
    IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) (ε + εx) (indicatorLp Xk) ∧
      IsEpsStrongLocalMin (fun S ↦ G S - H S)
        (epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)) Xk := by
  have hd := (cdcar_step_descent hG0 hG hH0 hH hρ zero_lt_one le_rfl hstep).2.1
  have hcrit := thm_convCDCA_dsG_dsH hG0 hG hρ (indicatorLp_mem_hypercubeSet Xk)
    hstep.dual_mem hstep.dual_isMinOn hstep.primal_mem (hd.trans hdesc)
  exact ⟨hcrit, (corr_locMinCDCA hG0 hG hH0 hH hρ hcrit).2⟩

/-- **Corollary D.2, `O(1/K)` convergence rate (`corr:CDCARconv` + `DSviaCDCA.tex:120`)**:
over `0 < K` iterations of approximate CDCAR, some iterate `k < K` achieves objective drop at most
`δ_K = ((G (XSeq 0) - H (XSeq 0)) - sInf (Set.range (G - H))) / K ≥ 0`, hence is both a
`(δ_K + εx)`-strong critical point and an `epsRegBound ρ √|E| (δ_K + εx)`-strong local minimum. -/
theorem corr_cdcarConv_rate [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx : ℝ} (hρ : 0 ≤ ρ) {XSeq : ℕ → Finset E} {ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E}
    (hseq : IsApproxCDCARSeq G H ρ εx XSeq ySeq xTildeSeq) {K : ℕ} (hK : 0 < K) :
    let F : Finset E → ℝ := fun S ↦ G S - H S
    let δK : ℝ := (F (XSeq 0) - sInf (Set.range F)) / (K : ℝ)
    0 ≤ δK ∧
      ∃ k < K,
        F (XSeq k) - F (XSeq (k + 1)) ≤ δK ∧
          IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) (δK + εx) (indicatorLp (XSeq k)) ∧
          IsEpsStrongLocalMin F
            (epsRegBound ρ (Real.sqrt (Fintype.card E)) (δK + εx)) (XSeq k) := by
  intro F δK
  have hsInf_le : ∀ S : Finset E, sInf (Set.range F) ≤ F S := fun S ↦
    csInf_le (Set.finite_range F).bddBelow ⟨S, rfl⟩
  have hδK_nonneg : 0 ≤ δK := div_nonneg (sub_nonneg.2 (hsInf_le (XSeq 0))) (Nat.cast_nonneg K)
  let drop : ℕ → ℝ := fun k ↦ F (XSeq k) - F (XSeq (k + 1))
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
    Finset.exists_min_image (Finset.range K) drop (Finset.nonempty_range_iff.2 hK.ne')
  have htel : (K : ℝ) * drop k₀ ≤ F (XSeq 0) - F (XSeq K) := by
    calc (K : ℝ) * drop k₀ = ∑ _k ∈ Finset.range K, drop k₀ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, drop k := Finset.sum_le_sum fun k hk ↦ hk₀_min k hk
      _ = F (XSeq 0) - F (XSeq K) := Finset.sum_range_sub' (fun k ↦ F (XSeq k)) K
  have hdrop_le : drop k₀ ≤ δK := by
    dsimp only [δK]; rw [le_div_iff₀ (Nat.cast_pos.2 hK), mul_comm]; linarith [hsInf_le (XSeq K)]
  have hconv := corr_cdcarConv_step hG0 hG hH0 hH hρ (hseq.step k₀) hdrop_le
  exact ⟨hδK_nonneg, k₀, Finset.mem_range.1 hk₀_mem, hdrop_le, hconv.1, hconv.2⟩

/-- **Corollary D.2, iteration complexity bound (`DSviaCDCA.tex:120`)**: for `0 < ε`, whenever
`K > (F(X^0) - F⋆) / ε`, approximate CDCAR reaches an `(ε + εx)`-strong critical point and an
`epsRegBound ρ √|E| (ε + εx)`-strong local minimum within the first `K` iterations (`k < K`). -/
theorem corr_cdcarConv_exists_lt [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ ε εx : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) {XSeq : ℕ → Finset E}
    {ySeq xTildeSeq : ℕ → EuclideanSpace ℝ E}
    (hseq : IsApproxCDCARSeq G H ρ εx XSeq ySeq xTildeSeq) {K : ℕ}
    (hK_gt : ((G (XSeq 0) - H (XSeq 0)) - sInf (Set.range fun S ↦ G S - H S)) / ε < (K : ℝ)) :
    ∃ k < K,
      (G (XSeq k) - H (XSeq k)) - (G (XSeq (k + 1)) - H (XSeq (k + 1))) ≤ ε ∧
        IsStrongCriticalPoint (dsG G ρ) (dsH H ρ) (ε + εx) (indicatorLp (XSeq k)) ∧
        IsEpsStrongLocalMin (fun S ↦ G S - H S)
          (epsRegBound ρ (Real.sqrt (Fintype.card E)) (ε + εx)) (XSeq k) := by
  let F : Finset E → ℝ := fun S ↦ G S - H S
  have h0_nonneg : 0 ≤ F (XSeq 0) - sInf (Set.range F) :=
    sub_nonneg.2 (csInf_le (Set.finite_range F).bddBelow ⟨XSeq 0, rfl⟩)
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (div_nonneg h0_nonneg hε.le) hK_gt
  obtain ⟨_, k, hk, hdrop, -, -⟩ := corr_cdcarConv_rate hG0 hG hH0 hH hρ hseq
    (Nat.cast_pos.1 hK_pos_real)
  have hdrop_ε : F (XSeq k) - F (XSeq (k + 1)) ≤ ε :=
    hdrop.trans ((div_le_iff₀ hK_pos_real).2 (by linarith [(div_lt_iff₀ hε).1 hK_gt]))
  have hconv := corr_cdcarConv_step hG0 hG hH0 hH hρ (hseq.step k) hdrop_ε
  exact ⟨k, hk, hdrop_ε, hconv.1, hconv.2⟩
end CDCARConvergence
end Papers.arxiv_2305_11046
end
end
