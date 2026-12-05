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

public import Papers.arxiv_2311_03086.AlphaUniqueness
public import Papers.arxiv_2311_03086.SimilarityReduction

/-!
# Repaired Theorem 4: Existence and Uniqueness for the Cylindrical Stefan PDE

Unites the existence and uniqueness of `(f₁^{α₀*}, f₂^{α₀*}, α₀*)` solving the integral system
`(e25)`, `(e26)`, `(e31)` (`AlphaExistence`, `AlphaUniqueness`) with the bidirectional similarity
and Stefan PDE theory (`SimilarityReduction`), establishing existence and similarity-class
uniqueness for the two-phase cylindrical Stefan problem (`e1`)–(`e7`).

## Main declarations

* `fixedPoint_solves_stefan_pde`: Any root `α₀` of `Φ(α₀, f₁^{α₀}, f₂^{α₀}) = M* α₀²` yields a
  classical Stefan PDE solution under `(e16)`–`(e17)`.
* `exists_stefan_pde_of_bracket`: Existence of a classical similarity solution `(θ₁, θ₂, α)` to
  `(e1)`–`(e7)` from the repaired Theorem 2 root-bracketing hypotheses.
* `existsUnique_similarity_stefan_pde`: **Repaired Theorem 4**, uniting global integral existence
  and uniqueness with classical Stefan PDE satisfaction (`IsStefanPDESol`) under the corrected
  similarity argument `simVar tc α₀* r t = r² / (4 a² α₀* t)`.
* `stefan_pde_physical_coeffs`: Bridge to physical temperature-dependent conductivity `λ(θ)` and
  heat capacity `(c γ)(θ)` (`e24`) along the canonical solution.

## Source correspondence

Formalizes Section 3.2, Theorem 4 of `BoBrKhNa-ArXiv-6-11-23.tex` (`arXiv:2311.03086v1`).

## Formalization notes

See `Papers/arxiv_2311_03086/README.md#formalization-notes` for the defective similarity arguments
printed in Theorem 4 (`thm4_paper_similarity_arg_invalid` in `Counterexamples.lean`) and the
incompatibility of `(e24)` with `(e36)`–`(e38)` (`e24_incompatible_with_e36`,
`e24_incompatible_with_e38`).
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section Theorem4

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}

/-- Any fixed-point pair `(f1Sol, f2Sol)` at a root `α₀ ∈ (alpha01, alpha02)` of `(e31)`
produces a classical solution to the cylindrical Stefan PDE `(e1)`–`(e7)` via `(e16)`–`(e17)`. -/
theorem fixedPoint_solves_stefan_pde (tc : ThermalConstants) {α₀ : ℝ}
    (hmem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hmem.1))
    (hPhi : Phi tc L₁ N₁ L₂ N₂ α₀
      (Set.IccExtend (lt_trans (alpha01_pos tc c) hmem.1).le
        (f1Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.2 hb))
      (Set.IciExtend
        (f2Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.1 hb).1) = tc.MStar * α₀ ^ 2) :
    let hα₀ := lt_trans (alpha01_pos tc c) hmem.1
    let f₁ := Set.IccExtend hα₀.le (f1Sol tc hα₀ hmem.2 hb)
    let f₂ := Set.IciExtend (f2Sol tc hα₀ hmem.1 hb).1
    IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => tc.lam0 * L₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.lam0 * L₂ f₂ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀ r t)) := by
  dsimp only
  have hα₀ : 0 < α₀ := lt_trans (alpha01_pos tc c) hmem.1
  set sol₁ := f1Sol tc hα₀ hmem.2 hb
  set sol₂ := f2Sol tc hα₀ hmem.1 hb
  set f₁ := Set.IccExtend hα₀.le sol₁
  set f₂ := Set.IciExtend sol₂.1
  have hL1c := hb.L1_cont sol₁
  have hN1c := hb.N1_cont sol₁
  have hL2c := hb.L2_cont sol₂.1 sol₂.2
  have hN2c := hb.N2_cont sol₂.1 sol₂.2
  have hL1 := hb.L1_bounds sol₁
  have hN1 := hb.N1_bounds sol₁
  have hL2 := hb.L2_bounds sol₂.1 sol₂.2
  have hN2 := hb.N2_bounds sol₂.1 sol₂.2
  have hf₁ : ∀ η ∈ Set.Icc 0 α₀, f₁ η = liquidProfile tc L₁ N₁ α₀ f₁ η := fun η hη => by
    dsimp only [f₁]
    rw [Set.IccExtend_of_mem hα₀.le sol₁ hη, f1Sol_apply, liquidProfile_def]
  have hf₂ : ∀ ξ ∈ Set.Ici α₀, f₂ ξ = solidProfile tc L₂ N₂ α₀ f₂ ξ := fun ξ hξ => by
    dsimp only [f₂]
    rw [Set.IciExtend_of_mem sol₂.1 hξ, f2Sol_coe_apply, solidProfile_def]
  exact similarity_solves_stefan_pde (c := c) tc hα₀ f₁ f₂ hL1c hN1c hL1 hN1
    hL2c hN2c hL2 hN2 hf₁ hf₂ hPhi

/-- Existence of a classical solution `(θ₁, θ₂, α)` to the cylindrical Stefan PDE `(e1)`–`(e7)`
under the repaired Theorem 2 root-bracketing hypotheses on `[α₁, α₂] ⊆ (alpha01, alpha02)`. -/
theorem exists_stefan_pde_of_bracket (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ < α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft : tc.MStar * α₁ ^ 2 < Phi1 tc c α₁)
    (hright : Phi2 tc c α₂ < tc.MStar * α₂ ^ 2) :
    ∃ (α₀Star : ℝ) (hmem : α₀Star ∈ Set.Ioo α₁ α₂),
      let hα₀ := lt_trans (alpha01_pos tc c) (h1_gt.trans (Set.mem_Ioo.1 hmem).1)
      let hb := hInt.toFixed (Set.Ioo_subset_Icc_self hmem) hα₀
      let f₁ := Set.IccExtend hα₀.le (f1Sol tc hα₀ ((Set.mem_Ioo.1 hmem).2.trans h2_lt) hb)
      let f₂ := Set.IciExtend (f2Sol tc hα₀ (h1_gt.trans (Set.mem_Ioo.1 hmem).1) hb).1
      IsStefanPDESol tc (liquidTemp tc α₀Star f₁) (solidTemp tc α₀Star f₂)
        (freeBoundary tc α₀Star)
        (fun r t => tc.lam0 * L₁ f₁ (simVar tc α₀Star r t))
        (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀Star r t))
        (fun r t => tc.lam0 * L₂ f₂ (simVar tc α₀Star r t))
        (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀Star r t)) := by
  obtain ⟨α₀Star, hmem, hroot⟩ := exists_alpha0_root tc hQ0 h1_gt h12 h2_lt hInt hleft hright
  have hα₀ : 0 < α₀Star := lt_trans (alpha01_pos tc c) (h1_gt.trans (Set.mem_Ioo.1 hmem).1)
  have hlt : α₀Star < alpha02 tc c := (Set.mem_Ioo.1 hmem).2.trans h2_lt
  have hgt : alpha01 tc c < α₀Star := h1_gt.trans (Set.mem_Ioo.1 hmem).1
  have hb := hInt.toFixed (Set.Ioo_subset_Icc_self hmem) hα₀
  exact ⟨α₀Star, hmem, fixedPoint_solves_stefan_pde tc ⟨hgt, hlt⟩ hb (hroot hα₀ hlt hgt hb)⟩

/-- **Repaired Theorem 4**: under `(e36)`–(`e43`), `(hipQ0)`, wing root-bracketing bounds, and
the repaired contraction condition `2 α₁ M* > D* B₁*(α₂) + B₂*(α₁, α₂)`, there exists a unique
similarity solution `(θ₁, θ₂, α)` to the cylindrical Stefan problem `(e1)`–`(e7)` given by
`θᵢ(r, t) = θ_m fᵢ^{α₀*}(r² / (4 a² α₀* t)) + θ_m` and `α(t) = 2 a α₀* √t`. -/
theorem existsUnique_similarity_stefan_pde (tc : ThermalConstants) {α₁ α₂ : ℝ}
    (hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
    (h1_gt : alpha01 tc c < α₁) (h12 : α₁ < α₂) (h2_lt : α₂ < alpha02 tc c)
    (hInt : HasIntervalBounds c L₁ N₁ L₂ N₂ α₁ α₂)
    (hleft_wing : ∀ x ∈ Set.Ioc (alpha01 tc c) α₁, tc.MStar * x ^ 2 < Phi1 tc c x)
    (hright_wing : ∀ x ∈ Set.Ico α₂ (alpha02 tc c), Phi2 tc c x < tc.MStar * x ^ 2)
    (hM : 0 < 2 * α₁ * tc.MStar - (tc.DStar * B1Sharp tc c α₂ + B2Sharp tc c α₁ α₂)) :
    ∃ (α₀Star : ℝ) (hmemStar : α₀Star ∈ Set.Ioo α₁ α₂),
      let hα₀Star := lt_trans (alpha01_pos tc c) (h1_gt.trans (Set.mem_Ioo.1 hmemStar).1)
      let hbStar := hInt.toFixed (Set.Ioo_subset_Icc_self hmemStar) hα₀Star
      let f₁Star := Set.IccExtend hα₀Star.le
        (f1Sol tc hα₀Star ((Set.mem_Ioo.1 hmemStar).2.trans h2_lt) hbStar)
      let f₂Star := Set.IciExtend
        (f2Sol tc hα₀Star (h1_gt.trans (Set.mem_Ioo.1 hmemStar).1) hbStar).1
      IsStefanPDESol tc (liquidTemp tc α₀Star f₁Star) (solidTemp tc α₀Star f₂Star)
          (freeBoundary tc α₀Star)
          (fun r t => tc.lam0 * L₁ f₁Star (simVar tc α₀Star r t))
          (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁Star (simVar tc α₀Star r t))
          (fun r t => tc.lam0 * L₂ f₂Star (simVar tc α₀Star r t))
          (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂Star (simVar tc α₀Star r t)) ∧
        (∀ η ∈ Set.Icc 0 α₀Star, f₁Star η = liquidProfile tc L₁ N₁ α₀Star f₁Star η) ∧
        (∀ ξ ∈ Set.Ici α₀Star, f₂Star ξ = solidProfile tc L₂ N₂ α₀Star f₂Star ξ) ∧
        Phi tc L₁ N₁ L₂ N₂ α₀Star f₁Star f₂Star = tc.MStar * α₀Star ^ 2 ∧
        (∀ α₀ (hmem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
          (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ (lt_trans (alpha01_pos tc c) hmem.1))
          (f₁ : C0 α₀) (f₂ : Cb α₀), f₂ ∈ targetSubset α₀ →
          IsStefanPDESol tc
            (liquidTemp tc α₀ (Set.IccExtend (lt_trans (alpha01_pos tc c) hmem.1).le f₁))
            (solidTemp tc α₀ (Set.IciExtend f₂)) (freeBoundary tc α₀)
            (fun r t => tc.lam0 * L₁ (Set.IccExtend
              (lt_trans (alpha01_pos tc c) hmem.1).le f₁) (simVar tc α₀ r t))
            (fun r t => tc.c₀ * tc.γ₀ * N₁ (Set.IccExtend
              (lt_trans (alpha01_pos tc c) hmem.1).le f₁) (simVar tc α₀ r t))
            (fun r t => tc.lam0 * L₂ (Set.IciExtend f₂) (simVar tc α₀ r t))
            (fun r t => tc.c₀ * tc.γ₀ * N₂ (Set.IciExtend f₂) (simVar tc α₀ r t)) →
          α₀ = α₀Star ∧
            f₁ = f1Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.2 hb ∧
            f₂ = (f2Sol tc (lt_trans (alpha01_pos tc c) hmem.1) hmem.1 hb).1) := by
  obtain ⟨α₀Star, hmemStar, hrootStar, huniqSys⟩ :=
    existsUnique_integral_system tc hQ0 h1_gt h12 h2_lt hInt hleft_wing hright_wing hM
  have hα₀Star : 0 < α₀Star :=
    lt_trans (alpha01_pos tc c) (h1_gt.trans (Set.mem_Ioo.1 hmemStar).1)
  have hltStar : α₀Star < alpha02 tc c := (Set.mem_Ioo.1 hmemStar).2.trans h2_lt
  have hgtStar : alpha01 tc c < α₀Star := h1_gt.trans (Set.mem_Ioo.1 hmemStar).1
  have hbStar := hInt.toFixed (Set.Ioo_subset_Icc_self hmemStar) hα₀Star
  have hPhiStar := hrootStar hα₀Star hltStar hgtStar hbStar
  refine ⟨α₀Star, hmemStar, fixedPoint_solves_stefan_pde tc ⟨hgtStar, hltStar⟩ hbStar hPhiStar,
    fun η hη => ?_, fun ξ hξ => ?_, hPhiStar, fun α₀ hmem hb f₁ f₂ hf₂mem hpde => ?_⟩
  · rw [Set.IccExtend_of_mem hα₀Star.le _ hη, f1Sol_apply, liquidProfile_def]
  · rw [Set.IciExtend_of_mem _ hξ, f2Sol_coe_apply, solidProfile_def]
  · have hα₀ : 0 < α₀ := lt_trans (alpha01_pos tc c) hmem.1
    have hred := similarity_integral_of_stefan_pde (c := c) tc hα₀
      (Set.IccExtend hα₀.le f₁) (Set.IciExtend f₂)
      (hb.L1_cont f₁) (hb.N1_cont f₁)
      (hb.L1_bounds f₁) (hb.N1_bounds f₁)
      (hb.L2_cont f₂ hf₂mem) (hb.N2_cont f₂ hf₂mem)
      (hb.L2_bounds f₂ hf₂mem) (hb.N2_bounds f₂ hf₂mem)
      hpde
    have hf₁_eq : ∀ η : Set.Icc (0 : ℝ) α₀,
        f₁ η = tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ (Set.IccExtend hα₀.le f₁) -
          F1 L₁ N₁ tc.a α₀ η.1 (Set.IccExtend hα₀.le f₁)) := fun η => by
      have h := hred.1 η.1 η.2
      rw [Set.IccExtend_of_mem hα₀.le f₁ η.2, liquidProfile_def] at h
      exact h
    have hf₂_eq : ∀ ξ : Set.Ici α₀,
        f₂ ξ = -F2 L₂ N₂ tc.a α₀ ξ.1 (Set.IciExtend f₂) /
          F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂) := fun ξ => by
      have h := hred.2.1 ξ.1 ξ.2
      rw [Set.IciExtend_of_mem f₂ ξ.2, solidProfile_def] at h
      exact h
    exact huniqSys α₀ hmem hb f₁ f₂ hf₂mem hf₁_eq hf₂_eq hred.2.2

private theorem simVar_mem_Ioc_of_mem (tc : ThermalConstants) {α₀ t r : ℝ}
    (hα₀ : 0 < α₀) (ht : 0 < t) (hr : r ∈ Set.Ioc 0 (freeBoundary tc α₀ t)) :
    simVar tc α₀ r t ∈ Set.Ioc 0 α₀ := by
  rw [Set.mem_Ioc, simVar_def]
  have hden : 0 < 4 * tc.a ^ 2 * α₀ * t :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos tc.a_pos)) hα₀) ht
  have hfb2 : (freeBoundary tc α₀ t) ^ 2 = α₀ * (4 * tc.a ^ 2 * α₀ * t) := by
    rw [freeBoundary_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le]; ring
  refine ⟨div_pos (sq_pos_of_pos hr.1) hden, ?_⟩
  rw [div_le_iff₀ hden, ← hfb2]
  nlinarith [hr.1, hr.2]

private theorem simVar_mem_Ici_of_mem (tc : ThermalConstants) {α₀ t r : ℝ}
    (hα₀ : 0 < α₀) (ht : 0 < t) (hr : r ∈ Set.Ici (freeBoundary tc α₀ t)) :
    simVar tc α₀ r t ∈ Set.Ici α₀ := by
  rw [Set.mem_Ici, simVar_def]
  have hden : 0 < 4 * tc.a ^ 2 * α₀ * t :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos tc.a_pos)) hα₀) ht
  have hfb2 : (freeBoundary tc α₀ t) ^ 2 = α₀ * (4 * tc.a ^ 2 * α₀ * t) := by
    rw [freeBoundary_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le]; ring
  have hfb_nn : 0 ≤ freeBoundary tc α₀ t := (freeBoundary_pos tc hα₀ ht).le
  rw [le_div_iff₀ hden, ← hfb2]
  nlinarith [hr.out]

/-- Physical constitutive-law bridge: if temperature-dependent `λ(θ)` and `(c γ)(θ)` match
`(L₁, N₁)` along `f₁` and `(L₂, N₂)` along `f₂` via `(e24)` on their respective domains, then a
similarity PDE solution with `(L₁, N₁, L₂, N₂)` satisfies `IsStefanPDESol` directly for
`λ(θᵢ(r, t))` and `(c γ)(θᵢ(r, t))`. -/
theorem stefan_pde_physical_coeffs (tc : ThermalConstants) (lam cap : ℝ → ℝ)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {f₁ f₂ : ℝ → ℝ}
    (hpde : IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => tc.lam0 * L₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.lam0 * L₂ f₂ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀ r t)))
    (hL1_eq : ∀ η ∈ Set.Ioc 0 α₀, L₁ f₁ η = L_of_lam tc lam f₁ η)
    (hN1_eq : ∀ η ∈ Set.Ioc 0 α₀, N₁ f₁ η = N_of_cap tc cap f₁ η)
    (hL2_eq : ∀ ξ ∈ Set.Ici α₀, L₂ f₂ ξ = L_of_lam tc lam f₂ ξ)
    (hN2_eq : ∀ ξ ∈ Set.Ici α₀, N₂ f₂ ξ = N_of_cap tc cap f₂ ξ) :
    IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => lam (liquidTemp tc α₀ f₁ r t))
      (fun r t => cap (liquidTemp tc α₀ f₁ r t))
      (fun r t => lam (solidTemp tc α₀ f₂ r t))
      (fun r t => cap (solidTemp tc α₀ f₂ r t)) := by
  have h1L : ∀ t > 0, ∀ r ∈ Set.Ioc 0 (freeBoundary tc α₀ t),
      tc.lam0 * L₁ f₁ (simVar tc α₀ r t) = lam (liquidTemp tc α₀ f₁ r t) := by
    intro t ht r hr
    rw [hL1_eq _ (simVar_mem_Ioc_of_mem tc hα₀ ht hr), L_of_lam_def, liquidTemp_def]
    field_simp [tc.lam0_pos.ne']
  have h1N : ∀ t > 0, ∀ r ∈ Set.Ioo 0 (freeBoundary tc α₀ t),
      tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀ r t) = cap (liquidTemp tc α₀ f₁ r t) := by
    intro t ht r hr
    rw [hN1_eq _ (simVar_mem_Ioc_of_mem tc hα₀ ht ⟨hr.1, hr.2.le⟩), N_of_cap_def, liquidTemp_def]
    field_simp [tc.c₀_pos.ne', tc.γ₀_pos.ne']
  have h2L : ∀ t > 0, ∀ r ∈ Set.Ici (freeBoundary tc α₀ t),
      tc.lam0 * L₂ f₂ (simVar tc α₀ r t) = lam (solidTemp tc α₀ f₂ r t) := by
    intro t ht r hr
    rw [hL2_eq _ (simVar_mem_Ici_of_mem tc hα₀ ht hr), L_of_lam_def, solidTemp_def]
    field_simp [tc.lam0_pos.ne']
  have h2N : ∀ t > 0, ∀ r ∈ Set.Ioi (freeBoundary tc α₀ t),
      tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀ r t) = cap (solidTemp tc α₀ f₂ r t) := by
    intro t ht r hr
    rw [hN2_eq _ (simVar_mem_Ici_of_mem tc hα₀ ht hr.le), N_of_cap_def, solidTemp_def]
    field_simp [tc.c₀_pos.ne', tc.γ₀_pos.ne']
  refine
    { alpha_pos := hpde.alpha_pos
      cont_liquid := hpde.cont_liquid
      cont_solid := hpde.cont_solid
      pde_liquid := fun t ht r hr => ?_
      pde_solid := fun t ht r hr => ?_
      source_axis := fun t ht => ?_
      interface_temp := hpde.interface_temp
      stefan_cond := fun t ht => ?_
      far_field := hpde.far_field
      init_cond := hpde.init_cond }
  · obtain ⟨hdt, hdr, hdfl, heq⟩ := hpde.pde_liquid t ht r hr
    have hev : (fun ρ => lam (liquidTemp tc α₀ f₁ ρ t) * ρ *
          deriv (fun s => liquidTemp tc α₀ f₁ s t) ρ) =ᶠ[𝓝 r]
        (fun ρ => tc.lam0 * L₁ f₁ (simVar tc α₀ ρ t) * ρ *
          deriv (fun s => liquidTemp tc α₀ f₁ s t) ρ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with ρ hρ
      rw [h1L t ht ρ ⟨hρ.1, hρ.2.le⟩]
    refine ⟨hdt, hdr, hdfl.congr_of_eventuallyEq hev, ?_⟩
    rw [← h1N t ht r hr, hev.deriv_eq]
    exact heq
  · obtain ⟨hdt, hdr, hdfl, heq⟩ := hpde.pde_solid t ht r hr
    have hev : (fun ρ => lam (solidTemp tc α₀ f₂ ρ t) * ρ *
          deriv (fun s => solidTemp tc α₀ f₂ s t) ρ) =ᶠ[𝓝 r]
        (fun ρ => tc.lam0 * L₂ f₂ (simVar tc α₀ ρ t) * ρ *
          deriv (fun s => solidTemp tc α₀ f₂ s t) ρ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ hρ
      rw [h2L t ht ρ hρ.le]
    refine ⟨hdt, hdr, hdfl.congr_of_eventuallyEq hev, ?_⟩
    rw [← h2N t ht r hr, hev.deriv_eq]
    exact heq
  · refine (hpde.source_axis t ht).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (freeBoundary_pos tc hα₀ ht)] with r hr
    rw [h1L t ht r ⟨hr.1, hr.2.le⟩]
  · obtain ⟨hd1, hd2, hdα, heq⟩ := hpde.stefan_cond t ht
    refine ⟨hd1, hd2, hdα, ?_⟩
    rw [← h1L t ht _ ⟨freeBoundary_pos tc hα₀ ht, le_rfl⟩, ← h2L t ht _ le_rfl]
    exact heq

end Theorem4

end Papers.arxiv_2311_03086

end
