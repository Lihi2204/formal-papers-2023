module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical modeling of heat process in a
   cylindrical domain with nonlinear thermal coefficients and a heat source on the axis",
   arXiv:2311.03086v1, https://arxiv.org/abs/2311.03086. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03086.AlphaExistence

/-!
# Uniqueness of the Free-Boundary Parameter `α₀*` (Repaired Theorem 3)

Proves uniqueness of the root `α₀*` of `Φ(α₀, f₁^{α₀}, f₂^{α₀}) = M* α₀²` (`ealpha0`) on any
compact subinterval `[α₁, α₂] ⊆ (alpha01, alpha02)` satisfying the repaired contraction inequality
`2 α₁ M* - (D* B₁*(α₂) + B₂*(α₁, α₂)) > 0`, together with the global extension to all of
`(alpha01, alpha02)` under wing bounds on `(alpha01, α₁]` and `[α₂, alpha02)`, and uniqueness of
the integral solution triple `(f₁^{α₀*}, f₂^{α₀*}, α₀*)`.

## Main declarations

* `alpha0_root_eq_of_Icc`: Uniqueness of roots of `(ealpha0)` inside `[α₁, α₂] ⊆ (alpha01, alpha02)`
  under the repaired condition `2 α₁ M* > D* B₁* + B₂*`.
* `existsUnique_alpha0_root_Icc`: Combined existence and uniqueness on `[α₁, α₂]`.
* `alpha0_root_mem_Ioo_of_wings`: Exclusion of roots in `(alpha01, α₁]` and `[α₂, alpha02)`.
* `existsUnique_alpha0_root_global`: Global existence and uniqueness on `(alpha01, alpha02)`.
* `existsUnique_integral_system`: Uniqueness of `(α₀*, f₁, f₂)` solving `(e25)`, `(e26)`, `(e31)`.

## Source correspondence

Formalizes Section 3.2, Theorem 3 (`cotaM*`) of `BoBrKhNa-ArXiv-6-11-23.tex` (`arXiv:2311.03086v1`).

## Formalization notes

See `Papers/arxiv_2311_03086/README.md#formalization-notes` for why the printed condition
`(A2) < 1` is universally false (`1 < A₂`, proved in `A2_paper_gt_one`) and why `(B1)`, `(B2)`
omit cross-`α₀` terms.
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section Theorem3

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

/-- Uniqueness of roots of `Φ(α₀, f₁^{α₀}, f₂^{α₀}) = M* α₀²` on `[α₁, α₂] ⊆ (alpha01, alpha02)`
under `2 α₁ M* - (D* B₁*(α₂) + B₂*(α₁, α₂)) > 0`. -/
theorem alpha0_root_eq_of_Icc (tc : ThermalConstants) {α₁ α₂ α₀ α₀' : ℝ}
    (h1_gt : alpha01 tc c < α₁) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hM : 0 < 2 * α₁ * tc.MStar - (tc.DStar * B1Sharp tc c α₂ + B2Sharp tc c α₁ α₂))
    (hmem₀ : α₀ ∈ Set.Icc α₁ α₂) (hmem₁ : α₀' ∈ Set.Icc α₁ α₂)
    (hα₀ : 0 < α₀) (hlt₀ : α₀ < alpha02 tc c) (hgt₀ : alpha01 tc c < α₀)
    (hb₀ : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
    (hα₀' : 0 < α₀') (hlt₁ : α₀' < alpha02 tc c) (hgt₁ : alpha01 tc c < α₀')
    (hb₁ : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀' hα₀')
    (hroot₀ : Phi tc L₁ N₁ L₂ N₂ α₀
      (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt₀ hb₀))
      (Set.IciExtend (f2Sol tc hα₀ hgt₀ hb₀).1) = tc.MStar * α₀ ^ 2)
    (hroot₁ : Phi tc L₁ N₁ L₂ N₂ α₀'
      (Set.IccExtend hα₀'.le (f1Sol tc hα₀' hlt₁ hb₁))
      (Set.IciExtend (f2Sol tc hα₀' hgt₁ hb₁).1) = tc.MStar * α₀' ^ 2) :
    α₀ = α₀' := by
  have hlip := Phi_sol_lip_on_Icc tc h1_gt h2_lt hInt hmem₀ hmem₁
  have hΦ_eq :
      |Phi tc L₁ N₁ L₂ N₂ α₀
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt₀ hb₀))
          (Set.IciExtend (f2Sol tc hα₀ hgt₀ hb₀).1) -
        Phi tc L₁ N₁ L₂ N₂ α₀'
          (Set.IccExtend hα₀'.le (f1Sol tc hα₀' hlt₁ hb₁))
          (Set.IciExtend (f2Sol tc hα₀' hgt₁ hb₁).1)| =
        tc.MStar * |α₀ ^ 2 - α₀' ^ 2| := by
    rw [hroot₀, hroot₁, ← mul_sub, abs_mul, abs_of_pos tc.MStar_pos]
  have hsq : α₀ ^ 2 - α₀' ^ 2 = (α₀ + α₀') * (α₀ - α₀') := by ring
  have hsum : 2 * α₁ ≤ α₀ + α₀' := by linarith [hmem₀.1, hmem₁.1]
  have hlower : 2 * α₁ * tc.MStar * |α₀ - α₀'| ≤ tc.MStar * |α₀ ^ 2 - α₀' ^ 2| := by
    rw [hsq, abs_mul, abs_of_pos (by linarith : 0 < α₀ + α₀')]
    calc
      2 * α₁ * tc.MStar * |α₀ - α₀'| = tc.MStar * (2 * α₁) * |α₀ - α₀'| := by ring
      _ ≤ tc.MStar * (α₀ + α₀') * |α₀ - α₀'| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum tc.MStar_pos.le) (abs_nonneg _)
      _ = tc.MStar * ((α₀ + α₀') * |α₀ - α₀'|) := by ring
  have hΦ_lip : tc.MStar * |α₀ ^ 2 - α₀' ^ 2| ≤
      (tc.DStar * B1Sharp tc c α₂ + B2Sharp tc c α₁ α₂) * |α₀ - α₀'| := by
    rwa [← hΦ_eq]
  have hdiff_le :
      (2 * α₁ * tc.MStar - (tc.DStar * B1Sharp tc c α₂ + B2Sharp tc c α₁ α₂)) *
        |α₀ - α₀'| ≤ 0 := by
    linarith [hΦ_lip, hlower]
  have habs_le : |α₀ - α₀'| ≤ 0 := nonpos_of_mul_nonpos_right hdiff_le hM
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm habs_le (abs_nonneg _)))

/-- Combined existence and uniqueness of the root `α₀*` on `[α₁, α₂] ⊆ (alpha01, alpha02)`. -/
theorem existsUnique_alpha0_root_Icc (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ < α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft : tc.MStar * α₁ ^ 2 < Phi1 tc c α₁)
    (hright : Phi2 tc c α₂ < tc.MStar * α₂ ^ 2)
    (hM : 0 < 2 * α₁ * tc.MStar - (tc.DStar * B1Sharp tc c α₂ + B2Sharp tc c α₁ α₂)) :
    ∃ α₀Star ∈ Set.Ioo α₁ α₂,
      (∀ (hα₀ : 0 < α₀Star) (hlt : α₀Star < alpha02 tc c) (hgt : alpha01 tc c < α₀Star)
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀Star hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀Star
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
          (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) = tc.MStar * α₀Star ^ 2) ∧
      (∀ α₀, α₀ ∈ Set.Icc α₁ α₂ → ∀ (hα₀ : 0 < α₀) (hlt : α₀ < alpha02 tc c)
        (hgt : alpha01 tc c < α₀) (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
          (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) = tc.MStar * α₀ ^ 2 → α₀ = α₀Star) := by
  obtain ⟨α₀Star, hmemStar, hrootStar⟩ :=
    exists_alpha0_root tc hQ0 h1_gt h12 h2_lt hInt hleft hright
  have hαStar : 0 < α₀Star := lt_trans (alpha01_pos tc c) (h1_gt.trans hmemStar.1)
  have hltStar : α₀Star < alpha02 tc c := hmemStar.2.trans h2_lt
  have hgtStar : alpha01 tc c < α₀Star := h1_gt.trans hmemStar.1
  have hbStar := hInt.toFixed (Set.Ioo_subset_Icc_self hmemStar) hαStar
  refine ⟨α₀Star, hmemStar, hrootStar, fun α₀ hmem hα₀ hlt hgt hb hroot => ?_⟩
  exact alpha0_root_eq_of_Icc tc h1_gt h2_lt hInt hM hmem (Set.Ioo_subset_Icc_self hmemStar)
    hα₀ hlt hgt hb hαStar hltStar hgtStar hbStar hroot (hrootStar hαStar hltStar hgtStar hbStar)

/-- Wing exclusion: any root of `(ealpha0)` in `(alpha01, alpha02)` lies strictly inside
`(α₁, α₂)` when `M* x² < Phi1(x)` on `(alpha01, α₁]` and `Phi2(x) < M* x²` on `[α₂, alpha02)`. -/
theorem alpha0_root_mem_Ioo_of_wings (tc : ThermalConstants) {α₁ α₂ α₀ : ℝ}
    (hleft_wing : ∀ x ∈ Set.Ioc (alpha01 tc c) α₁, tc.MStar * x ^ 2 < Phi1 tc c x)
    (hright_wing : ∀ x ∈ Set.Ico α₂ (alpha02 tc c), Phi2 tc c x < tc.MStar * x ^ 2)
    (hmem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hmem.1))
    (hroot : Phi tc L₁ N₁ L₂ N₂ α₀
      (Set.IccExtend (lt_trans (alpha01_pos tc c) hmem.1).le
        (f1Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.2 hb))
      (Set.IciExtend
        (f2Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.1 hb).1) = tc.MStar * α₀ ^ 2) :
    α₀ ∈ Set.Ioo α₁ α₂ := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hle' : α₀ ≤ α₁ := not_lt.1 hle
    have h1 := hleft_wing α₀ ⟨hmem.1, hle'⟩
    have h2 := Phi1_le_Phi_sol tc hmem hb
    linarith
  · by_contra hle
    have hle' : α₂ ≤ α₀ := not_lt.1 hle
    have h1 := hright_wing α₀ ⟨hle', hmem.2⟩
    have h2 := Phi_sol_le_Phi2 tc hmem hb
    linarith

/-- **Repaired Theorem 3 (global version on `(alpha01, alpha02)`)**: existence and global
uniqueness of `α₀* ∈ (alpha01, alpha02)` solving `Φ(α₀, f₁^{α₀}, f₂^{α₀}) = M* α₀²`. -/
theorem existsUnique_alpha0_root_global (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ < α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft_wing : ∀ x ∈ Set.Ioc (alpha01 tc c) α₁, tc.MStar * x ^ 2 < Phi1 tc c x)
    (hright_wing : ∀ x ∈ Set.Ico α₂ (alpha02 tc c), Phi2 tc c x < tc.MStar * x ^ 2)
    (hM : 0 < 2 * α₁ * tc.MStar - (tc.DStar * B1Sharp tc c α₂ + B2Sharp tc c α₁ α₂)) :
    ∃ α₀Star ∈ Set.Ioo α₁ α₂,
      (∀ (hα₀ : 0 < α₀Star) (hlt : α₀Star < alpha02 tc c) (hgt : alpha01 tc c < α₀Star)
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀Star hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀Star
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
          (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) = tc.MStar * α₀Star ^ 2) ∧
      (∀ α₀ (hmem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c)) (hα₀ : 0 < α₀)
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hmem.2 hb))
          (Set.IciExtend (f2Sol tc hα₀ hmem.1 hb).1) = tc.MStar * α₀ ^ 2 → α₀ = α₀Star) := by
  have hleft : tc.MStar * α₁ ^ 2 < Phi1 tc c α₁ := hleft_wing α₁ ⟨h1_gt, le_rfl⟩
  have hright : Phi2 tc c α₂ < tc.MStar * α₂ ^ 2 := hright_wing α₂ ⟨le_rfl, h2_lt⟩
  obtain ⟨α₀Star, hmemStar, hrootStar, huniqIcc⟩ :=
    existsUnique_alpha0_root_Icc tc hQ0 h1_gt h12 h2_lt hInt hleft hright hM
  refine ⟨α₀Star, hmemStar, hrootStar, fun α₀ hmem _ hb hroot => ?_⟩
  have hmemIoo := alpha0_root_mem_Ioo_of_wings tc hleft_wing hright_wing hmem hb hroot
  exact huniqIcc α₀ (Set.Ioo_subset_Icc_self hmemIoo) (lt_trans (alpha01_pos tc c) hmem.1)
    hmem.2 hmem.1 hb hroot

/-- Uniqueness of the full integral solution `(α₀*, f₁, f₂)` to `(e25)`, `(e26)`, and `(e31)`
across `α₀ ∈ (alpha01, alpha02)`. -/
theorem existsUnique_integral_system (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ < α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft_wing : ∀ x ∈ Set.Ioc (alpha01 tc c) α₁, tc.MStar * x ^ 2 < Phi1 tc c x)
    (hright_wing : ∀ x ∈ Set.Ico α₂ (alpha02 tc c), Phi2 tc c x < tc.MStar * x ^ 2)
    (hM : 0 < 2 * α₁ * tc.MStar - (tc.DStar * B1Sharp tc c α₂ + B2Sharp tc c α₁ α₂)) :
    ∃ α₀Star ∈ Set.Ioo α₁ α₂,
      (∀ (hα₀ : 0 < α₀Star) (hlt : α₀Star < alpha02 tc c) (hgt : alpha01 tc c < α₀Star)
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀Star hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀Star
          (Set.IccExtend hα₀.le (f1Sol tc hα₀ hlt hb))
          (Set.IciExtend (f2Sol tc hα₀ hgt hb).1) = tc.MStar * α₀Star ^ 2) ∧
      (∀ α₀ (hmem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
        (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hmem.1))
        (f₁ : C0 α₀) (f₂ : Cb α₀) (_ : f₂ ∈ targetSubset α₀),
        (∀ η : Set.Icc (0 : ℝ) α₀,
          f₁ η = tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend
              (lt_trans (alpha01_pos tc c) hmem.1).le f₁) -
            F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend
              (lt_trans (alpha01_pos tc c) hmem.1).le f₁))) →
        (∀ ξ : Set.Ici α₀,
          f₂ ξ = -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂) /
            F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂)) →
        Phi tc L₁ N₁ L₂ N₂ α₀
          (Set.IccExtend (lt_trans (alpha01_pos tc c) hmem.1).le f₁)
          (Set.IciExtend f₂) = tc.MStar * α₀ ^ 2 →
        α₀ = α₀Star ∧
          f₁ = f1Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.2 hb ∧
          f₂ = (f2Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.1 hb).1) := by
  obtain ⟨α₀Star, hmemStar, hrootStar, huniqGlobal⟩ :=
    existsUnique_alpha0_root_global tc hQ0 h1_gt h12 h2_lt hInt hleft_wing hright_wing hM
  refine ⟨α₀Star, hmemStar, hrootStar, fun α₀ hmem hb f₁ f₂ hf₂mem hf₁ hf₂ hPhi => ?_⟩
  have hα₀ : 0 < α₀ := lt_trans (alpha01_pos tc c) hmem.1
  have h1eq : f₁ = f1Sol tc hα₀ hmem.2 hb := f1Sol_unique tc hα₀ hmem.2 hb hf₁
  have h2eq : f₂ = (f2Sol tc hα₀ hmem.1 hb).1 := f2Sol_unique tc hα₀ hmem.1 hb hf₂mem hf₂
  rw [h1eq, h2eq] at hPhi
  exact ⟨huniqGlobal α₀ hmem hα₀ hb hPhi, h1eq, h2eq⟩

end Theorem3

end Papers.arxiv_2311_03086

end
