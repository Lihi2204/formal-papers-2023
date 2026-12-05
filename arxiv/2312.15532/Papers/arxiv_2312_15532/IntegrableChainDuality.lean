module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_15532.AbsorbingDuality
public import Papers.arxiv_2312_15532.SteadyStateCorrelations

/-!
# Absorbing Duality for the Integrable $\nu = 1$ Open Chain

Formalizes Section 3.4 of Francesco Casini, Rouven Frassek,
and Cristian Giardinà, *Duality for the multispecies stirring process with open boundaries*
(`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.siteRevMatrix_one`,
  `Papers.arxiv_2312_15532.siteGlGen_one_transpose`,
  `Papers.arxiv_2312_15532.chainDualityFunc_integrable_eq`: reduction of the single-site
  reversibility matrix to the identity, generator transposition, and indicator factorization of the
  chain duality function at $\nu = 1$ (`\eqref{transpostionPropertyFund}`,
  `\eqref{ElementsDualityMatrixChain_1}`).
- `Papers.arxiv_2312_15532.chainDualStirringGeneratorLinear`,
  `Papers.arxiv_2312_15532.chainDualSectorGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isDualOperator_stirringGeneratorMatrix_chainDualSectorGeneratorMatrix`,
  `Papers.arxiv_2312_15532.stirringNESS_duality_eq_sum_absorbingLimitProb_chainDualSector`:
  countable and finite-sector absorbing dual generators on $\widetilde{\Omega}_L$ and asymptotic
  duality bridge to `stirringNESS`.
- `Papers.arxiv_2312_15532.labeledDualAbsorbProb`,
  `Papers.arxiv_2312_15532.labeledDualAbsorbProb_eq_closedFormAbsorbProb`,
  `Papers.arxiv_2312_15532.cor_correlations_via_duality`,
  `Papers.arxiv_2312_15532.cor_correlations_via_sector_duality`: Corollary 1
  (`\label{Corolollary-ABS_Corr-abstract}`, `\eqref{NESS-expectation-ABS}`–`\eqref{xsi-init}`)
  expressing multi-point NESS correlations in terms of dual particle absorption probabilities and
  identifying them with `closedFormAbsorbProb`.
- `Papers.arxiv_2312_15532.cor_ness_from_correlations`,
  `Papers.arxiv_2312_15532.example_L2_occupied_occupied`,
  `Papers.arxiv_2312_15532.example_L2_occupied_empty`,
  `Papers.arxiv_2312_15532.example_L2_empty_empty`: Corollary 2 (`\label{Corollary-NESS-ABS}`,
  `\eqref{implicit-mass-function}`) reconstructing the NESS probability mass function from
  multi-point correlations, together with the three explicit $L = 2$ examples.
- `Papers.arxiv_2312_15532.siteBulkDualityMatrixInv`,
  `remark_graph_ness_determined_by_falling_factorial_moments`: Remark 3 proving invertibility of
  the bulk falling-factorial
  duality kernel on any finite graph $G = (V, \mathcal{E})$ and general $\nu \ge 1$.
- `Papers.arxiv_2312_15532.remark_chainHPrime_eq_transpose_dualBoundary`,
  `Papers.arxiv_2312_15532.remark_chainDualBoundaryGenerator_eq_chainHPrime_mulVec`: Remark
  (`main.tex:1303–1305`) identifying $H'_{\mathrm{left}}, H'_{\mathrm{right}}$ in
  `\eqref{eq:Hprimes}` with the transpose of `\eqref{boundary-H-dual-chain}` upon replacing
  extra-site creation operators by reservoir rates.

## Source correspondence

- Section 3.4 (`\label{integrableChain-duality}`, `main.tex:925–1075`):
  `\eqref{transpostionPropertyFund}`, `\eqref{ElementsDualityMatrixChain_1}`,
  `\eqref{boundary-H-dual-chain}`, Corollary 1,
  Corollary 2, the $L = 2$ chain examples, and Remark 3.
- Section 4.4.1 (`main.tex:1303–1305`): Remark comparing `\eqref{eq:Hprimes}` and
  `\eqref{siteDualHamiltonian}`.

## Formalization Notes

None in Section 3.4.
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

/-! ### 1. Specialization of absorbing duality to the integrable $\nu = 1$ chain -/

private lemma prod_factorial_one_nu1 {N : ℕ} (n : SiteOccupation N 1) :
    (∏ A : Fin N, ((n A).factorial : ℝ)) = 1 := prod_eq_one fun A _ ↦ by
  have := siteOccupation_le n A; rcases (by omega : n A = 0 ∨ n A = 1) with h | h <;> simp [h]

/-- At single occupancy ($\nu = 1$), the diagonal reversibility matrix $R_x$ reduces to the
identity (`main.tex:930–931`). -/
@[simp]
theorem siteRevMatrix_one {N : ℕ} : siteRevMatrix (N := N) (ν := 1) = 1 := by
  rw [siteRevMatrix_def]; simp_rw [fun n : SiteOccupation N 1 ↦
    show (∏ A : Fin N, ((n A).factorial : ℝ)) / ((1 : ℕ).factorial : ℝ) = 1 by
      simp [prod_factorial_one_nu1 n], Matrix.diagonal_one]

/-- At single occupancy ($\nu = 1$), the inverse diagonal reversibility matrix $R_x^{-1}$ reduces
to the identity. -/
@[simp]
theorem siteRevMatrixInv_one {N : ℕ} : siteRevMatrixInv (N := N) (ν := 1) = 1 := by
  rw [siteRevMatrixInv_def]; simp_rw [fun n : SiteOccupation N 1 ↦
    show ((1 : ℕ).factorial : ℝ) / (∏ A : Fin N, ((n A).factorial : ℝ)) = 1 by
      simp [prod_factorial_one_nu1 n], Matrix.diagonal_one]

/-- Generator transposition property $(e_{BA})^T = e_{AB}$ on the $\nu = 1$ single-site state
space (`\eqref{transpostionPropertyFund}`). -/
theorem siteGlGen_one_transpose {N : ℕ} (A B : Fin N) :
    (siteGlGen (ν := 1) B A)ᵀ = siteGlGen A B := by
  rw [siteGlGen_transpose, siteRevMatrix_one, siteRevMatrixInv_one, Matrix.one_mul, Matrix.mul_one]

/-- Explicit indicator formula for the $\nu = 1$ chain duality function
$D(\boldsymbol{\tau}, \boldsymbol{\xi})$ (`\eqref{ElementsDualityMatrixChain_1}`). -/
theorem chainDualityFunc_integrable_eq {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (τ : ChainConfig L N) (ξ : ChainDualConfig L N 1) :
    chainDualityFunc (fun a ↦ α (speciesIdx a)) (fun a ↦ β (speciesIdx a))
        (chainConfigEquiv L N τ) ξ =
      (∏ a : Fin (N - 1), α (speciesIdx a) ^ ξ.left a) *
        (∏ x : Fin L, ∏ a : Fin (N - 1),
          if ξ.bulk x (speciesIdx a) ≤ (if speciesIdx a = τ x then 1 else 0)
          then (1 : ℝ) else 0) *
        (∏ a : Fin (N - 1), β (speciesIdx a) ^ ξ.right a) := by
  rw [chainDualityFunc_apply]
  simp_rw [chainConfigEquiv_apply, singleSiteDualityFactor_singleSiteOccupEquiv]

/-- Left boundary absorbing dual generator on $\widetilde{\Omega}_L$ (`L ≥ 1`), moving dual
particles of species $a$ at site $0$ to extra-site $0$ at rate $|\alpha| \xi_a^0$. -/
noncomputable def chainDualLeftGeneratorLinear {L N : ℕ} [NeZero L] [NeZero N]
    (α : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N 1 → ℝ) where
  toFun f ξ := totalReservoirRate α * ∑ a : Fin (N - 1),
    (ξ.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ) * (f (chainDualAbsorbLeft ξ a) - f ξ)
  map_add' f g := by ext ξ; simp only [Pi.add_apply]; rw [← mul_add, ← sum_add_distrib]
                     exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)
  map_smul' c f := by ext ξ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
                      exact sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem chainDualLeftGeneratorLinear_apply {L N : ℕ} [NeZero L] [NeZero N]
    (α : Fin N → ℝ) (f : ChainDualConfig L N 1 → ℝ) (ξ : ChainDualConfig L N 1) :
    chainDualLeftGeneratorLinear α f ξ = totalReservoirRate α * ∑ a : Fin (N - 1),
      (ξ.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ) *
        (f (chainDualAbsorbLeft ξ a) - f ξ) := by rfl

/-- Right boundary absorbing dual generator on $\widetilde{\Omega}_L$ (`L ≥ 1`), moving dual
particles of species $a$ at site $L - 1$ to extra-site $L + 1$ at rate $|\beta| \xi_a^{L-1}$. -/
noncomputable def chainDualRightGeneratorLinear {L N : ℕ} [NeZero L] [NeZero N]
    (β : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N 1 → ℝ) where
  toFun f ξ := totalReservoirRate β * ∑ a : Fin (N - 1),
    (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ) *
      (f (chainDualAbsorbRight ξ a) - f ξ)
  map_add' f g := by ext ξ; simp only [Pi.add_apply]; rw [← mul_add, ← sum_add_distrib]
                     exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)
  map_smul' c f := by ext ξ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
                      exact sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem chainDualRightGeneratorLinear_apply {L N : ℕ} [NeZero L] [NeZero N]
    (β : Fin N → ℝ) (f : ChainDualConfig L N 1 → ℝ) (ξ : ChainDualConfig L N 1) :
    chainDualRightGeneratorLinear β f ξ = totalReservoirRate β * ∑ a : Fin (N - 1),
      (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ) *
        (f (chainDualAbsorbRight ξ a) - f ξ) := by rfl

/-- Bulk nearest-neighbor dual stirring generator on $\widetilde{\Omega}_L$. -/
noncomputable def chainDualBulkGeneratorLinear {L N : ℕ} :
    Module.End ℝ (ChainDualConfig L N 1 → ℝ) where
  toFun f ξ := ∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
    (ξ.bulk ⟨i.1, by omega⟩ A : ℝ) * (ξ.bulk ⟨i.1 + 1, by omega⟩ B : ℝ) *
      (f (chainDualSwapSites ξ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B) - f ξ)
  map_add' f g := by ext ξ; simp only [Pi.add_apply, ← sum_add_distrib]
                     exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
                       sum_congr rfl fun _ _ ↦ by ring
  map_smul' c f := by ext ξ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
                      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
                        sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem chainDualBulkGeneratorLinear_apply {L N : ℕ}
    (f : ChainDualConfig L N 1 → ℝ) (ξ : ChainDualConfig L N 1) :
    chainDualBulkGeneratorLinear f ξ = ∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
      (ξ.bulk ⟨i.1, by omega⟩ A : ℝ) * (ξ.bulk ⟨i.1 + 1, by omega⟩ B : ℝ) *
        (f (chainDualSwapSites ξ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B) - f ξ) := by rfl

/-- Full countable-state dual Markov generator $\widetilde{\mathcal{L}}$ on $\widetilde{\Omega}_L$
for the integrable $\nu = 1$ open chain (`main.tex:946–951`). -/
noncomputable def chainDualStirringGeneratorLinear {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N 1 → ℝ) :=
  chainDualLeftGeneratorLinear α + chainDualBulkGeneratorLinear + chainDualRightGeneratorLinear β

theorem chainDualStirringGeneratorLinear_def {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) :
    chainDualStirringGeneratorLinear (L := L) α β =
      chainDualLeftGeneratorLinear α + chainDualBulkGeneratorLinear +
        chainDualRightGeneratorLinear β := by rfl

@[simp, grind =]
theorem chainDualStirringGeneratorLinear_apply {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (f : ChainDualConfig L N 1 → ℝ) (ξ : ChainDualConfig L N 1) :
    chainDualStirringGeneratorLinear α β f ξ =
      chainDualLeftGeneratorLinear α f ξ + chainDualBulkGeneratorLinear f ξ +
        chainDualRightGeneratorLinear β f ξ := by rfl

private lemma chainDualAbsorbLeft_toDualConfig {L N : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N 1) (a : Fin (N - 1)) :
    (chainDualAbsorbLeft ξ a).toDualConfig =
      dualAbsorbSite ξ.toDualConfig ⟨0, NeZero.pos L⟩ a := by
  have h0_eq : (⟨0, NeZero.pos L⟩ : Fin L) = 0 := Fin.ext (by simp)
  rw [h0_eq]
  by_cases hpos : 0 < ξ.bulk 0 (speciesIdx a)
  · have hpos' : 0 < ξ.toDualConfig.bulk 0 (speciesIdx a) := by simpa using hpos
    ext x B
    · simp [chainDualAbsorbLeft_of_pos hpos, dualAbsorbSite_bulk_of_pos hpos']
    · simp only [chainDualAbsorbLeft_of_pos hpos, ChainDualConfig.toDualConfig_extra,
        dualAbsorbSite_extra_of_pos hpos']
      by_cases hx0 : x.1 = 0
      · have hx : x = 0 := Fin.ext hx0
        subst hx; simp [Function.update_apply]
      · have hx : x ≠ 0 := fun h ↦ hx0 (by simp [h])
        simp [hx0, hx]
  · have hz : ξ.bulk 0 (speciesIdx a) = 0 := Nat.eq_zero_of_not_pos hpos
    have hz' : ξ.toDualConfig.bulk 0 (speciesIdx a) = 0 := by simpa using hz
    rw [chainDualAbsorbLeft_of_eq_zero hz, dualAbsorbSite_of_eq_zero hz']

private lemma chainDualAbsorbRight_toDualConfig {L N : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    (ξ : ChainDualConfig L N 1) (a : Fin (N - 1)) :
    (chainDualAbsorbRight ξ a).toDualConfig =
      dualAbsorbSite ξ.toDualConfig ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ a := by
  set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  by_cases hpos : 0 < ξ.bulk xL (speciesIdx a)
  · have hpos' : 0 < ξ.toDualConfig.bulk xL (speciesIdx a) := by simpa using hpos
    ext x B
    · simp [chainDualAbsorbRight_of_pos hpos, dualAbsorbSite_bulk_of_pos hpos', xL]
    · simp only [chainDualAbsorbRight_of_pos hpos, ChainDualConfig.toDualConfig_extra,
        dualAbsorbSite_extra_of_pos hpos']
      by_cases hx0 : x.1 = 0
      · have hx : x ≠ xL := fun h ↦ by have := congrArg Fin.val h; dsimp [xL] at this; omega
        simp [hx0, hx]
      · by_cases hxL : x.1 + 1 = L
        · have hx : x = xL := Fin.ext (by dsimp [xL]; omega)
          subst hx; simp [hx0, hxL, Function.update_apply]
        · have hx : x ≠ xL := fun h ↦ hxL (by rw [h]; dsimp [xL]; omega)
          simp [hx0, hxL, hx]
  · have hz : ξ.bulk xL (speciesIdx a) = 0 := Nat.eq_zero_of_not_pos hpos
    have hz' : ξ.toDualConfig.bulk xL (speciesIdx a) = 0 := by simpa using hz
    rw [chainDualAbsorbRight_of_eq_zero hz, dualAbsorbSite_of_eq_zero hz']

private lemma chainDualSwapSites_toDualConfig {L N : ℕ}
    (ξ : ChainDualConfig L N 1) (x y : Fin L) (A B : Fin N) :
    (chainDualSwapSites ξ x y A B).toDualConfig = dualSwapSites ξ.toDualConfig x y A B := by
  ext z C <;> simp

/-- Compatibility of `chainDualStirringGeneratorLinear` with `dualStirringGeneratorLinear` on
`chainGraph L` ($L \ge 2$). -/
theorem chainDualStirringGeneratorLinear_eq_dualStirringGeneratorLinear {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (α β : Fin N → ℝ) (f : DualConfig (Fin L) N 1 → ℝ)
    (ξ : ChainDualConfig L N 1) :
    chainDualStirringGeneratorLinear α β (fun η ↦ f η.toDualConfig) ξ =
      dualStirringGeneratorLinear (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β) f ξ.toDualConfig := by
  rw [chainDualStirringGeneratorLinear_apply, dualStirringGeneratorLinear_apply]
  have hbulk : chainDualBulkGeneratorLinear (fun η ↦ f η.toDualConfig) ξ =
      ∑ e ∈ (chainGraph L).edgeFinset,
        chainConductance L e * dualSym2EdgeGeneratorLinear e f ξ.toDualConfig := by
    let ce : Fin (L - 1) → Sym2 (Fin L) :=
      fun i ↦ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
    have hce_inj : Function.Injective ce := by
      intro i j h
      simp only [ce, Sym2.eq, Sym2.rel_iff'] at h
      rcases h with h | h
      · exact Fin.ext (congrArg (fun p ↦ p.1.1) h)
      · have h1 := congrArg (fun p ↦ p.1.1) h
        have h2 := congrArg (fun p ↦ p.2.1) h
        dsimp at h1 h2; omega
    have hedges : (chainGraph L).edgeFinset = univ.image ce := by
      ext e; induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, chainGraph_adj_iff,
          mem_image, mem_univ, true_and]
        constructor
        · rintro (hxy | hyx)
          · exact ⟨⟨x.1, by omega⟩, by simp only [ce]; congr 1; ext; exact hxy⟩
          · refine ⟨⟨y.1, by omega⟩, ?_⟩
            rw [Sym2.eq_swap]; simp only [ce]; congr 1; ext; exact hyx
        · rintro ⟨i, hi⟩
          simp only [ce, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at hi
          rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rw [hedges, sum_image (fun _ _ _ _ h ↦ hce_inj h), chainDualBulkGeneratorLinear_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ce, chainConductance_apply, one_mul, dualSym2EdgeGeneratorLinear_mk,
      dualEdgeGeneratorLinear_apply, chainDualSwapSites_toDualConfig,
      ChainDualConfig.toDualConfig_bulk]
  have hsite : (∑ x : Fin L, chainBoundaryCoupling L x *
        dualSiteGeneratorLinear (chainReservoirRates α β) x f ξ.toDualConfig) =
      chainDualLeftGeneratorLinear α (fun η ↦ f η.toDualConfig) ξ +
        chainDualRightGeneratorLinear β (fun η ↦ f η.toDualConfig) ξ := by
    set x₀ : Fin L := ⟨0, NeZero.pos L⟩
    set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    have hx0L : x₀ ≠ xL := fun h ↦ by have hv := congrArg Fin.val h; dsimp [x₀, xL] at hv; omega
    rw [← add_sum_erase univ _ (mem_univ x₀),
      ← add_sum_erase (univ.erase x₀) _ (mem_erase.mpr ⟨hx0L.symm, mem_univ xL⟩)]
    have hrest : (∑ x ∈ (univ.erase x₀).erase xL, chainBoundaryCoupling L x *
        dualSiteGeneratorLinear (chainReservoirRates α β) x f ξ.toDualConfig) = 0 :=
      sum_eq_zero fun x hx ↦ by
        have hx0 : x.1 ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_of_mem_erase hx)).1 (Fin.ext h0)
        have hxL' : x.1 + 1 ≠ L := fun hL1 ↦
          (mem_erase.mp hx).1 (Fin.ext (by dsimp [xL]; omega))
        simp [chainBoundaryCoupling_apply, hx0, hxL']
    have h0 : chainBoundaryCoupling L x₀ *
        dualSiteGeneratorLinear (chainReservoirRates α β) x₀ f ξ.toDualConfig =
        chainDualLeftGeneratorLinear α (fun η ↦ f η.toDualConfig) ξ := by
      simp [chainBoundaryCoupling_apply, x₀, dualSiteGeneratorLinear_apply,
        chainDualLeftGeneratorLinear_apply, chainDualAbsorbLeft_toDualConfig]
    have hR : chainBoundaryCoupling L xL *
        dualSiteGeneratorLinear (chainReservoirRates α β) xL f ξ.toDualConfig =
        chainDualRightGeneratorLinear β (fun η ↦ f η.toDualConfig) ξ := by
      have hxL0 : xL.1 ≠ 0 := by dsimp [xL]; omega
      have hxLL : xL.1 + 1 = L := by dsimp [xL]; omega
      have hr : chainReservoirRates α β xL = β := by
        ext A; simp [chainReservoirRates_apply, hxL0, hxLL]
      rw [chainBoundaryCoupling_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hxLL) h,
        one_mul, dualSiteGeneratorLinear_apply, hr, chainDualRightGeneratorLinear_apply]
      simp_rw [ChainDualConfig.toDualConfig_bulk, chainDualAbsorbRight_toDualConfig hL]; rfl
    rw [hrest, add_zero, h0, hR]
  rw [hbulk, hsite]; ring

/-- Countable jump rate kernel of the integrable chain dual process on `ChainDualConfig L N 1`. -/
noncomputable def chainDualStirringRateKernel {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (ξ η : ChainDualConfig L N 1) : ℝ :=
  (∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
    if η = chainDualSwapSites ξ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B then
      (ξ.bulk ⟨i.1, by omega⟩ A : ℝ) * (ξ.bulk ⟨i.1 + 1, by omega⟩ B : ℝ) else 0) +
  (∑ a : Fin (N - 1), if η = chainDualAbsorbLeft ξ a then
    totalReservoirRate α * (ξ.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ) else 0) +
  (∑ a : Fin (N - 1), if η = chainDualAbsorbRight ξ a then
    totalReservoirRate β *
      (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ) else 0)

/-- Finite-sector Markov generator matrix on `ChainDualSector L N 1 c`. -/
noncomputable def chainDualSectorGeneratorMatrix {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (c : Fin (N - 1) → ℕ) :
    Matrix (ChainDualSector L N 1 c) (ChainDualSector L N 1 c) ℝ :=
  sectorJumpGenerator (chainDualStirringRateKernel α β)

theorem chainDualSectorGeneratorMatrix_def {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (c : Fin (N - 1) → ℕ) :
    chainDualSectorGeneratorMatrix (L := L) α β c =
      sectorJumpGenerator (chainDualStirringRateKernel α β) := by rfl

private lemma chainDualStirringRateKernel_nonneg {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (ξ η : ChainDualConfig L N 1) : 0 ≤ chainDualStirringRateKernel α β ξ η := by
  dsimp only [chainDualStirringRateKernel]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  · exact sum_nonneg fun _ _ ↦ by
      split_ifs; exacts [mul_nonneg (sum_nonneg fun A _ ↦ hα A) (Nat.cast_nonneg _), le_rfl]
  · exact sum_nonneg fun _ _ ↦ by
      split_ifs; exacts [mul_nonneg (sum_nonneg fun A _ ↦ hβ A) (Nat.cast_nonneg _), le_rfl]

/-- `chainDualSectorGeneratorMatrix` satisfies `Matrix.IsMarkovGenerator` for nonnegative
reservoir rates. -/
theorem isMarkovGenerator_chainDualSectorGeneratorMatrix {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (c : Fin (N - 1) → ℕ) :
    (chainDualSectorGeneratorMatrix (L := L) α β c).IsMarkovGenerator :=
  isMarkovGenerator_sectorJumpGenerator fun u v _ ↦
    chainDualStirringRateKernel_nonneg hα hβ u.1 v.1

/-- Action of `chainDualSectorGeneratorMatrix` on restricted observables agrees pointwise with
`chainDualStirringGeneratorLinear`. -/
theorem chainDualSectorGeneratorMatrix_mulVec_apply {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (c : Fin (N - 1) → ℕ)
    (f : ChainDualConfig L N 1 → ℝ) (u : ChainDualSector L N 1 c) :
    (chainDualSectorGeneratorMatrix α β c *ᵥ (f ∘ Subtype.val)) u =
      chainDualStirringGeneratorLinear α β f u.1 := by
  have hbulk : jumpGenerator
      (fun u' v' : ChainDualSector L N 1 c ↦
        ∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
          if v'.1 = chainDualSwapSites u'.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B then
            (u'.1.bulk ⟨i.1, by omega⟩ A : ℝ) * (u'.1.bulk ⟨i.1 + 1, by omega⟩ B : ℝ) else 0)
      (f ∘ Subtype.val) u = chainDualBulkGeneratorLinear f u.1 := by
    have hsec := sectorJumpGenerator_mulVec_apply
      (P := fun ξ : ChainDualConfig L N 1 ↦ ∀ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = c a)
      (fun ξ (p : Fin (L - 1) × Fin N × Fin N) ↦
        (ξ.bulk ⟨p.1.1, by omega⟩ p.2.1 : ℝ) * (ξ.bulk ⟨p.1.1 + 1, by omega⟩ p.2.2 : ℝ))
      (fun ξ p ↦ chainDualSwapSites ξ ⟨p.1.1, by omega⟩ ⟨p.1.1 + 1, by omega⟩ p.2.1 p.2.2)
      (fun ξ p hP hr _ a ↦ by
        rw [chainDualTotalSpeciesCount_chainDualSwapSites
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0]))
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0])), hP a]) f u
    rw [sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply] at hsec
    have hK : (fun u' v' : ChainDualSector L N 1 c ↦
        ∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
          if v'.1 = chainDualSwapSites u'.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B then
            (u'.1.bulk ⟨i.1, by omega⟩ A : ℝ) * (u'.1.bulk ⟨i.1 + 1, by omega⟩ B : ℝ) else 0) =
        fun u' v' ↦ ∑ p : Fin (L - 1) × Fin N × Fin N,
          if v'.1 = chainDualSwapSites u'.1 ⟨p.1.1, by omega⟩ ⟨p.1.1 + 1, by omega⟩ p.2.1 p.2.2
          then (u'.1.bulk ⟨p.1.1, by omega⟩ p.2.1 : ℝ) *
            (u'.1.bulk ⟨p.1.1 + 1, by omega⟩ p.2.2 : ℝ) else 0 := by
      funext u' v'
      simp only [Fintype.sum_prod_type]
    rw [hK, hsec, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, chainDualBulkGeneratorLinear_apply]
  have hleft : jumpGenerator
      (fun u' v' : ChainDualSector L N 1 c ↦
        ∑ a : Fin (N - 1), if v'.1 = chainDualAbsorbLeft u'.1 a then
          totalReservoirRate α * (u'.1.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ) else 0)
      (f ∘ Subtype.val) u = chainDualLeftGeneratorLinear α f u.1 := by
    have hsec := sectorJumpGenerator_mulVec_apply
      (P := fun ξ : ChainDualConfig L N 1 ↦ ∀ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = c a)
      (fun ξ a ↦ totalReservoirRate α * (ξ.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ))
      (fun ξ a ↦ chainDualAbsorbLeft ξ a)
      (fun ξ a hP _ _ b ↦ by rw [chainDualTotalSpeciesCount_chainDualAbsorbLeft, hP b]) f u
    rw [sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply] at hsec
    rw [hsec, chainDualLeftGeneratorLinear_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hright : jumpGenerator
      (fun u' v' : ChainDualSector L N 1 c ↦
        ∑ a : Fin (N - 1), if v'.1 = chainDualAbsorbRight u'.1 a then
          totalReservoirRate β *
            (u'.1.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ) else 0)
      (f ∘ Subtype.val) u = chainDualRightGeneratorLinear β f u.1 := by
    have hsec := sectorJumpGenerator_mulVec_apply
      (P := fun ξ : ChainDualConfig L N 1 ↦ ∀ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = c a)
      (fun ξ a ↦ totalReservoirRate β *
        (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ))
      (fun ξ a ↦ chainDualAbsorbRight ξ a)
      (fun ξ a hP _ _ b ↦ by rw [chainDualTotalSpeciesCount_chainDualAbsorbRight, hP b]) f u
    rw [sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply] at hsec
    rw [hsec, chainDualRightGeneratorLinear_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [chainDualSectorGeneratorMatrix_def, sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply,
    jumpGenerator_apply, chainDualStirringGeneratorLinear_apply, ← hbulk, ← hleft, ← hright]
  simp only [chainDualStirringRateKernel, jumpGenerator_apply, add_mul, sum_add_distrib]
  ring

/-- Finite-sector duality matrix $D_{L,\mathbf{c}}(n, u) = D(n, u.1)$ on `ChainDualSector`. -/
noncomputable def chainDualSectorDualityMatrix {L N : ℕ} (ρLeft ρRight : Fin (N - 1) → ℝ)
    (c : Fin (N - 1) → ℕ) :
    Matrix (StirringConfig (Fin L) N 1) (ChainDualSector L N 1 c) ℝ :=
  Matrix.of fun n u ↦ chainDualityFunc ρLeft ρRight n u.1

@[simp, grind =]
theorem chainDualSectorDualityMatrix_apply {L N : ℕ} (ρLeft ρRight : Fin (N - 1) → ℝ)
    (c : Fin (N - 1) → ℕ) (n : StirringConfig (Fin L) N 1) (u : ChainDualSector L N 1 c) :
    chainDualSectorDualityMatrix ρLeft ρRight c n u =
      chainDualityFunc ρLeft ρRight n u.1 := by rfl

private lemma chainReservoirRates_density_left {L N : ℕ} (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα1 : ∑ A : Fin N, α A = 1) :
    (fun a : Fin (N - 1) ↦
        reservoirDensity (chainReservoirRates α β (⟨0, by omega⟩ : Fin L)) (speciesIdx a)) =
      fun a ↦ α (speciesIdx a) := by
  ext a
  have hr : chainReservoirRates α β (⟨0, by omega⟩ : Fin L) = α := by
    ext A; simp [chainReservoirRates_apply]
  rw [hr, reservoirDensity_apply, totalReservoirRate_apply, hα1, div_one]

private lemma chainReservoirRates_density_right {L N : ℕ} (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hβ1 : ∑ A : Fin N, β A = 1) :
    (fun a : Fin (N - 1) ↦
        reservoirDensity (chainReservoirRates α β (⟨L - 1, by omega⟩ : Fin L)) (speciesIdx a)) =
      fun a ↦ β (speciesIdx a) := by
  ext a
  have hr : chainReservoirRates α β (⟨L - 1, by omega⟩ : Fin L) = β := by
    ext A; simp [chainReservoirRates_apply, show L - 1 ≠ 0 by omega, show L - 1 + 1 = L by omega]
  rw [hr, reservoirDensity_apply, totalReservoirRate_apply, hβ1, div_one]

/-- Finite-sector matrix operator duality `ProbabilityTheory.IsDualOperator` between the
integrable $\nu = 1$ open-chain stirring generator and `chainDualSectorGeneratorMatrix`. -/
theorem isDualOperator_stirringGeneratorMatrix_chainDualSectorGeneratorMatrix {L N : ℕ}
    [NeZero L] [NeZero N] (hL : 2 ≤ L) {α β : Fin N → ℝ}
    (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1) (c : Fin (N - 1) → ℕ) :
    IsDualOperator
      (stirringGeneratorMatrix (ν := 1) (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β))
      (chainDualSectorGeneratorMatrix (L := L) α β c)
      (chainDualSectorDualityMatrix (L := L)
        (fun a ↦ α (speciesIdx a)) (fun a ↦ β (speciesIdx a)) c) := by
  have hres_nn : ∀ (x : Fin L) (A : Fin N), 0 ≤ chainReservoirRates α β x A := fun x A ↦ by
    simp only [chainReservoirRates_apply]; split_ifs <;> simp [hα_nn A, hβ_nn A]
  rw [isDualOperator_iff_mulVec_eq]; intro n u
  simp only [chainDualSectorDualityMatrix_apply, stirringGeneratorMatrix_mulVec_apply]
  change _ = (chainDualSectorGeneratorMatrix α β c *ᵥ
    (chainDualityFunc (fun a ↦ α (speciesIdx a)) (fun a ↦ β (speciesIdx a)) n ∘ Subtype.val)) u
  rw [chainDualSectorGeneratorMatrix_mulVec_apply]
  let ρ : Fin L → Fin (N - 1) → ℝ :=
    fun x a ↦ reservoirDensity (chainReservoirRates α β x) (speciesIdx a)
  have hfun : (chainDualityFunc (fun a ↦ α (speciesIdx a)) (fun a ↦ β (speciesIdx a)) n) =
      fun η : ChainDualConfig L N 1 ↦ stirringDualityFunc ρ n η.toDualConfig := funext fun η ↦
    chainDualityFunc_eq_stirringDualityFunc_toDualConfig hL ρ
      (chainReservoirRates_density_left hL hα1) (chainReservoirRates_density_right hL hβ1) n η
  have hfun2 : (fun m : StirringConfig (Fin L) N 1 ↦
      chainDualityFunc (fun a ↦ α (speciesIdx a)) (fun a ↦ β (speciesIdx a)) m u.1) =
      fun m ↦ stirringDualityFunc ρ m u.1.toDualConfig := funext fun m ↦
    chainDualityFunc_eq_stirringDualityFunc_toDualConfig hL ρ
      (chainReservoirRates_density_left hL hα1) (chainReservoirRates_density_right hL hβ1) m u.1
  rw [hfun, hfun2, chainDualStirringGeneratorLinear_eq_dualStirringGeneratorLinear hL]
  exact thm_absorbing_duality_generator _ _ _ hres_nn n u.1.toDualConfig

/-- Finite set of bulk-voided (absorbing) configurations in `ChainDualSector L N 1 c`. -/
noncomputable def chainDualSectorAbsorbingFinset (L N : ℕ) [NeZero N] (c : Fin (N - 1) → ℕ) :
    Finset (ChainDualSector L N 1 c) :=
  univ.filter fun u ↦ IsChainDualAbsorbed u.1

@[simp, grind =]
theorem mem_chainDualSectorAbsorbingFinset_iff {L N : ℕ} [NeZero N] {c : Fin (N - 1) → ℕ}
    (u : ChainDualSector L N 1 c) :
    u ∈ chainDualSectorAbsorbingFinset L N c ↔ IsChainDualAbsorbed u.1 := by
  simp [chainDualSectorAbsorbingFinset]

/-- Every row of `chainDualSectorGeneratorMatrix` indexed by `chainDualSectorAbsorbingFinset`
vanishes. -/
theorem chainDualSectorGeneratorMatrix_eq_zero_of_mem_absorbing {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) {c : Fin (N - 1) → ℕ}
    {u : ChainDualSector L N 1 c} (hu : u ∈ chainDualSectorAbsorbingFinset L N c)
    (v : ChainDualSector L N 1 c) : chainDualSectorGeneratorMatrix α β c u v = 0 := by
  have h0 := (isChainDualAbsorbed_iff u.1).mp ((mem_chainDualSectorAbsorbingFinset_iff u).mp hu)
  let f : ChainDualConfig L N 1 → ℝ := fun ξ ↦ if ξ = v.1 then 1 else 0
  have hf : f ∘ Subtype.val = Pi.single v (1 : ℝ) := by
    ext w; simp [f, Pi.single_apply, Subtype.ext_iff]
  have hmv := chainDualSectorGeneratorMatrix_mulVec_apply α β c f u
  have hlin : chainDualStirringGeneratorLinear α β f u.1 = 0 := by
    rw [chainDualStirringGeneratorLinear_apply, chainDualLeftGeneratorLinear_apply,
      chainDualBulkGeneratorLinear_apply, chainDualRightGeneratorLinear_apply]
    have hbulk : ∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
        (u.1.bulk ⟨i.1, by omega⟩ A : ℝ) * (u.1.bulk ⟨i.1 + 1, by omega⟩ B : ℝ) *
          (f (chainDualSwapSites u.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B) - f u.1) = 0 := by
      refine sum_eq_zero fun i _ ↦ sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
      rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
      · simp [h0 _ a]
      · rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl
        · simp [h0 _ b]
        · rw [show chainDualSwapSites u.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
              (holeIdx N) (holeIdx N) = u.1 by ext <;> simp, sub_self, mul_zero]
    simp [h0, hbulk]
  rw [hf, hlin] at hmv
  simpa [mulVec, dotProduct, Pi.single_apply] using hmv

private def chainBulkParticleCount {L N : ℕ} (ξ : ChainDualConfig L N 1) : ℕ :=
  ∑ x : Fin L, ∑ a : Fin (N - 1), ξ.bulk x (speciesIdx a)

private lemma exists_reachablePosRate_chainBulk_lt_of_left {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (htot : 0 < totalReservoirRate α) {c : Fin (N - 1) → ℕ} (a : Fin (N - 1)) :
    ∀ (k : ℕ) (hk : k < L) (u : ChainDualSector L N 1 c),
      0 < u.1.bulk ⟨k, hk⟩ (speciesIdx a) →
      ∃ u' : ChainDualSector L N 1 c,
        ReachablePosRate (chainDualSectorGeneratorMatrix α β c) u u' ∧
          chainBulkParticleCount u'.1 < chainBulkParticleCount u.1
  | 0, hk, u, hy => by
    have h0_eq : (⟨0, hk⟩ : Fin L) = 0 := Fin.ext (by simp)
    rw [h0_eq] at hy
    let u' : ChainDualSector L N 1 c := ⟨chainDualAbsorbLeft u.1 a,
      fun b ↦ (chainDualTotalSpeciesCount_chainDualAbsorbLeft u.1 a b).trans (u.2 b)⟩
    have hne : u ≠ u' := fun hEq ↦ by
      have hleft := congrArg (fun w : ChainDualSector L N 1 c ↦ w.1.left a) hEq
      simp only [u', chainDualAbsorbLeft_of_pos hy, Function.update_self] at hleft; omega
    have hrate : 0 < chainDualSectorGeneratorMatrix α β c u u' := by
      rw [chainDualSectorGeneratorMatrix_def, sectorJumpGenerator_def, jumpRateMatrix_of_ne _ hne]
      dsimp only [chainDualStirringRateKernel]
      have h1 : 0 ≤ ∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
          if u'.1 = chainDualSwapSites u.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B then
            (u.1.bulk ⟨i.1, by omega⟩ A : ℝ) * (u.1.bulk ⟨i.1 + 1, by omega⟩ B : ℝ) else 0 :=
        sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity
      have h3 : 0 ≤ ∑ a : Fin (N - 1), if u'.1 = chainDualAbsorbRight u.1 a then
          totalReservoirRate β *
            (u.1.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ)
          else 0 :=
        sum_nonneg fun _ _ ↦ by
          split_ifs
          · exact mul_nonneg (sum_nonneg fun A _ ↦ hβ A) (Nat.cast_nonneg _)
          · exact le_rfl
      have h2 : totalReservoirRate α * (u.1.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ) ≤
          ∑ a : Fin (N - 1), if u'.1 = chainDualAbsorbLeft u.1 a then
            totalReservoirRate α * (u.1.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ) else 0 :=
        le_trans (by simp [u']) (single_le_sum (fun b _ ↦ by
          split_ifs
          · exact mul_nonneg htot.le (Nat.cast_nonneg _)
          · exact le_rfl) (mem_univ a))
      have hy' : 0 < u.1.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) := by
        rwa [show (⟨0, NeZero.pos L⟩ : Fin L) = 0 from Fin.ext (by simp)]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos h1
          (lt_of_lt_of_le (mul_pos htot (Nat.cast_pos.mpr hy')) h2)) h3
    refine ⟨u', Relation.ReflTransGen.single ⟨hne, hrate⟩, ?_⟩
    unfold chainBulkParticleCount
    have hrest : (∑ z ∈ univ.erase (0 : Fin L), ∑ b : Fin (N - 1), u'.1.bulk z (speciesIdx b)) =
        ∑ z ∈ univ.erase (0 : Fin L), ∑ b : Fin (N - 1), u.1.bulk z (speciesIdx b) :=
      sum_congr rfl fun z hz ↦ by
        simp [u', chainDualAbsorbLeft_of_pos hy, ne_of_mem_erase hz]
    rw [← add_sum_erase univ (fun z ↦ ∑ b : Fin (N - 1), u'.1.bulk z (speciesIdx b))
          (mem_univ (0 : Fin L)),
      ← add_sum_erase univ (fun z ↦ ∑ b : Fin (N - 1), u.1.bulk z (speciesIdx b))
          (mem_univ (0 : Fin L)),
      hrest, ← add_sum_erase univ (fun b ↦ u'.1.bulk (0 : Fin L) (speciesIdx b)) (mem_univ a),
      ← add_sum_erase univ (fun b ↦ u.1.bulk (0 : Fin L) (speciesIdx b)) (mem_univ a)]
    have hsp_rest : (∑ b ∈ univ.erase a, u'.1.bulk (0 : Fin L) (speciesIdx b)) =
        ∑ b ∈ univ.erase a, u.1.bulk (0 : Fin L) (speciesIdx b) := sum_congr rfl fun b hb ↦ by
      have hba : speciesIdx b ≠ speciesIdx a := fun h ↦ ne_of_mem_erase hb (speciesIdx_injective h)
      have hrep : u'.1.bulk (0 : Fin L) (speciesIdx b) =
          siteTransfer (u.1.bulk (0 : Fin L)) (holeIdx N) (speciesIdx a) (speciesIdx b) := by
        simp [u', chainDualAbsorbLeft_of_pos hy]
      rw [hrep, siteTransfer_apply_of_pos hy]; simp [hba, speciesIdx_ne_holeIdx b]
    have hsp_a : u'.1.bulk (0 : Fin L) (speciesIdx a) =
        u.1.bulk (0 : Fin L) (speciesIdx a) - 1 := by
      have hrep : u'.1.bulk (0 : Fin L) (speciesIdx a) =
          siteTransfer (u.1.bulk (0 : Fin L)) (holeIdx N) (speciesIdx a) (speciesIdx a) := by
        simp [u', chainDualAbsorbLeft_of_pos hy]
      rw [hrep, siteTransfer_apply_of_pos hy]; simp [speciesIdx_ne_holeIdx a]
    rw [hsp_rest, hsp_a]; omega
  | k + 1, hk, u, hy => by
    let xk : Fin L := ⟨k, by omega⟩
    let xk1 : Fin L := ⟨k + 1, hk⟩
    by_cases hxk : 0 < u.1.bulk xk (speciesIdx a)
    · exact exists_reachablePosRate_chainBulk_lt_of_left hα hβ htot a k (by omega) u hxk
    · have hxk0 : u.1.bulk xk (speciesIdx a) = 0 := Nat.eq_zero_of_not_pos hxk
      obtain ⟨B, -, hxB⟩ := Finset.sum_pos_iff.mp
        (by rw [(u.1.bulk xk).sum_count]; exact Nat.one_pos : 0 < ∑ B : Fin N, u.1.bulk xk B)
      let u₁ : ChainDualSector L N 1 c := ⟨chainDualSwapSites u.1 xk xk1 B (speciesIdx a),
        fun b ↦ (chainDualTotalSpeciesCount_chainDualSwapSites hxB hy b).trans (u.2 b)⟩
      have hu₁_xk : 0 < u₁.1.bulk xk (speciesIdx a) := by
        have hne_x : xk ≠ xk1 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [xk, xk1] at hv; omega
        rw [chainDualSwapSites_bulk, swapSites_left u.1.bulk hne_x]; exact siteTransfer_pos hxB
      have hne : u ≠ u₁ := fun hEq ↦ by
        have hval := congrArg (fun r : ChainDualSector L N 1 c ↦ r.1.bulk xk (speciesIdx a)) hEq
        omega
      have hrate : 0 < chainDualSectorGeneratorMatrix α β c u u₁ := by
        rw [chainDualSectorGeneratorMatrix_def, sectorJumpGenerator_def, jumpRateMatrix_of_ne _ hne]
        dsimp only [chainDualStirringRateKernel]
        let i₀ : Fin (L - 1) := ⟨k, by omega⟩
        have hterm : (u.1.bulk xk B : ℝ) * (u.1.bulk xk1 (speciesIdx a) : ℝ) ≤
            ∑ i : Fin (L - 1), ∑ A : Fin N, ∑ B : Fin N,
              if u₁.1 = chainDualSwapSites u.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B then
                (u.1.bulk ⟨i.1, by omega⟩ A : ℝ) * (u.1.bulk ⟨i.1 + 1, by omega⟩ B : ℝ)
              else 0 := by
          refine (le_trans (by simp [u₁, i₀, xk, xk1])
            (single_le_sum (fun _ _ ↦ by split_ifs <;> positivity)
              (mem_univ (speciesIdx a)))).trans
            ((single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
              (mem_univ B)).trans
              (single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦
                sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (mem_univ i₀)))
        have h2 : 0 ≤ ∑ a : Fin (N - 1), if u₁.1 = chainDualAbsorbLeft u.1 a then
            totalReservoirRate α * (u.1.bulk ⟨0, NeZero.pos L⟩ (speciesIdx a) : ℝ) else 0 :=
          sum_nonneg fun _ _ ↦ by
            split_ifs
            · exact mul_nonneg (sum_nonneg fun A _ ↦ hα A) (Nat.cast_nonneg _)
            · exact le_rfl
        have h3 : 0 ≤ ∑ a : Fin (N - 1), if u₁.1 = chainDualAbsorbRight u.1 a then
            totalReservoirRate β *
              (u.1.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ)
            else 0 :=
          sum_nonneg fun _ _ ↦ by
            split_ifs
            · exact mul_nonneg (sum_nonneg fun A _ ↦ hβ A) (Nat.cast_nonneg _)
            · exact le_rfl
        exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
          (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hxB) (Nat.cast_pos.mpr hy)) hterm) h2) h3
      have hcnt : chainBulkParticleCount u₁.1 = chainBulkParticleCount u.1 := by
        unfold chainBulkParticleCount
        rw [sum_comm, sum_comm (f := fun x b ↦ u.1.bulk x (speciesIdx b))]
        exact sum_congr rfl fun b _ ↦ by
          simp only [u₁, chainDualSwapSites_bulk]
          exact sum_swapSites_eq_of_pos hxB hy (speciesIdx b)
      obtain ⟨u', hreach, hlt⟩ :=
        exists_reachablePosRate_chainBulk_lt_of_left hα hβ htot a k (by omega) u₁ hu₁_xk
      exact ⟨u', (Relation.ReflTransGen.single ⟨hne, hrate⟩).trans hreach, hlt.trans_eq hcnt⟩

/-- Every state in `ChainDualSector L N 1 c` reaches `chainDualSectorAbsorbingFinset L N c`
along strictly positive jump rates whenever `0 < totalReservoirRate α`. -/
theorem exists_reachablePosRate_chainDualSectorAbsorbingFinset {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (htot : 0 < totalReservoirRate α) {c : Fin (N - 1) → ℕ} (u : ChainDualSector L N 1 c) :
    ∃ v ∈ chainDualSectorAbsorbingFinset L N c,
      ReachablePosRate (chainDualSectorGeneratorMatrix α β c) u v := by
  suffices ∀ K : ℕ, ∀ u : ChainDualSector L N 1 c, chainBulkParticleCount u.1 ≤ K →
      ∃ v ∈ chainDualSectorAbsorbingFinset L N c,
        ReachablePosRate (chainDualSectorGeneratorMatrix α β c) u v from
    this (chainBulkParticleCount u.1) u le_rfl
  intro K; induction K with
  | zero =>
    intro u hK; have h0 : chainBulkParticleCount u.1 = 0 := Nat.eq_zero_of_le_zero hK
    refine ⟨u, (mem_chainDualSectorAbsorbingFinset_iff u).mpr
      ((isChainDualAbsorbed_iff u.1).mpr fun x a ↦ ?_), Relation.ReflTransGen.refl⟩
    have hx := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp h0 x (mem_univ x)
    exact (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hx a (mem_univ a)
  | succ K ih =>
    intro u hK; by_cases hpos : 0 < chainBulkParticleCount u.1
    · obtain ⟨y, -, hy⟩ := Finset.sum_pos_iff.mp hpos
      obtain ⟨a, -, hya⟩ := Finset.sum_pos_iff.mp hy
      obtain ⟨u', hstep, hlt⟩ :=
        exists_reachablePosRate_chainBulk_lt_of_left hα hβ htot a y.1 y.2 u hya
      obtain ⟨v, hv, hv_reach⟩ := ih u' (Nat.le_of_lt_succ (hlt.trans_le hK))
      exact ⟨v, hv, hstep.trans hv_reach⟩
    · exact ih u ((Nat.eq_zero_of_not_pos hpos) ▸ Nat.zero_le K)

/-- Stationary expectation of `chainDualityFunc` under `stirringNESS` on the integrable chain
equals the expectation over the finite-sector absorption distribution `absorbingLimitProb`
supported on `chainDualSectorAbsorbingFinset`. -/
theorem stirringNESS_duality_eq_sum_absorbingLimitProb_chainDualSector {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) {α β : Fin N → ℝ}
    (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1)
    {c : Fin (N - 1) → ℕ} (u₀ : ChainDualSector L N 1 c) :
    ∑ n : StirringConfig (Fin L) N 1,
        stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n *
          chainDualityFunc (fun a ↦ α (speciesIdx a)) (fun a ↦ β (speciesIdx a)) n u₀.1 =
      ∑ v ∈ chainDualSectorAbsorbingFinset L N c,
        absorbingLimitProb (chainDualSectorGeneratorMatrix α β c) u₀ v *
          (∏ a : Fin (N - 1), α (speciesIdx a) ^ v.1.left a) *
          (∏ a : Fin (N - 1), β (speciesIdx a) ^ v.1.right a) := by
  let x₀ : Fin L := ⟨0, NeZero.pos L⟩
  have hres_nn : ∀ (x : Fin L) (A : Fin N), 0 ≤ chainReservoirRates α β x A := fun x A ↦ by
    simp only [chainReservoirRates_apply]; split_ifs <;> simp [hα_nn A, hβ_nn A]
  have hex : ∃ x : Fin L, 0 < chainBoundaryCoupling L x ∧
      0 < totalReservoirRate (chainReservoirRates α β x) := by
    refine ⟨x₀, by simp [chainBoundaryCoupling_apply, x₀], ?_⟩
    have hr : chainReservoirRates α β x₀ = α := by ext A; simp [chainReservoirRates_apply, x₀]
    rw [hr, totalReservoirRate_apply, hα1]; exact zero_lt_one
  have htot : 0 < totalReservoirRate α := by
    rw [totalReservoirRate_apply, hα1]; exact zero_lt_one
  let n₀ : StirringConfig (Fin L) N 1 := fun _ ↦ allHolesOccupation N 1
  have hbridge := stirringNESS_duality_eq_sum_absorbingLimitProb (connected_chainGraph (L := L))
    (fun _ _ ↦ zero_lt_one) (fun x ↦ by simp [chainBoundaryCoupling_apply]; split_ifs <;> norm_num)
    hres_nn hex
    (isDualOperator_stirringGeneratorMatrix_chainDualSectorGeneratorMatrix hL hα_nn hβ_nn hα1 hβ1 c)
    n₀ u₀ (isMarkovGenerator_chainDualSectorGeneratorMatrix hα_nn hβ_nn c)
    (fun v hv w ↦ chainDualSectorGeneratorMatrix_eq_zero_of_mem_absorbing α β hv w)
    (exists_reachablePosRate_chainDualSectorAbsorbingFinset hα_nn hβ_nn htot)
  simp only [chainDualSectorDualityMatrix_apply] at hbridge
  change ∑ n, stirringNESS (ν := 1) (chainGraph L) (fun _ ↦ 1) (chainBoundaryCoupling L)
      (chainReservoirRates α β) n *
    chainDualityFunc (fun a ↦ α (speciesIdx a)) (fun a ↦ β (speciesIdx a)) n u₀.1 = _
  rw [hbridge]; refine sum_congr rfl fun v hv ↦ ?_
  rw [chainDualityFunc_of_isChainDualAbsorbed _ _ n₀
    ((mem_chainDualSectorAbsorbingFinset_iff v).mp hv), mul_assoc]

/-! ### 2. Corollary 1: Multi-point correlations via dual absorption probabilities -/

private noncomputable def unitLabeledRate (m : ℕ) : Fin (m + 1) → ℝ :=
  fun _ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)

private lemma unitLabeledRate_nonneg (m : ℕ) (A : Fin (m + 1)) : 0 ≤ unitLabeledRate m A := by
  dsimp [unitLabeledRate]; positivity

private lemma unitLabeledRate_sum_eq_one (m : ℕ) : ∑ A : Fin (m + 1), unitLabeledRate m A = 1 := by
  simp only [unitLabeledRate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_one_div_cancel hne

/-- Initial color-labeled dual sector state placing $m$ distinguishable dual particles of auxiliary
species $0, \dots, m - 1$ at injective sites $x_0, \dots, x_{m-1}$ (`\eqref{xsi-init}`). -/
noncomputable def labeledInitialDualSector (L : ℕ) {m : ℕ} (x : Fin m → Fin L)
    (hx : Function.Injective x) : ChainDualSector L (m + 1) 1 (fun _ : Fin m ↦ 1) :=
  ⟨plantedChainDualConfig x (fun k : Fin m ↦ ⟨k.1, by omega⟩), fun b ↦ by
    simp only [chainDualTotalSpeciesCount_apply, plantedChainDualConfig_left,
      plantedChainDualConfig_bulk, plantedChainDualConfig_right, Pi.zero_apply, zero_add, add_zero,
      chainConfigEquiv_apply, singleSiteOccupEquiv_apply_count]
    rw [sum_eq_single (x ⟨b.1, by omega⟩)]
    · rw [plantedChainConfig_apply_at hx]; simp
    · intro z _ hz
      by_cases hex : ∃ k : Fin m, x k = z
      · rcases hex with ⟨k, rfl⟩
        rw [plantedChainConfig_apply_at hx]
        refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hz
        have hval := congrArg Fin.val (speciesIdx_injective h)
        simp only at hval
        exact congrArg x (Fin.ext (by simp only; omega))
      · rw [plantedChainConfig_apply_of_forall_ne x _ fun k hk ↦ hex ⟨k, hk⟩]
        simp [speciesIdx_ne_holeIdx]
    · simp⟩

/-- Absorbed color-labeled dual sector state recording whether each auxiliary particle
$k \in \{0, \dots, m - 1\}$ was absorbed at the left boundary (`t k = 1`) or right boundary
(`t k = 0`) (`\eqref{absProbabilitiesIntegrable}`). -/
def labeledAbsorbedDualSector (L : ℕ) {m : ℕ} (t : Fin m → Fin 2) :
    ChainDualSector L (m + 1) 1 (fun _ : Fin m ↦ 1) :=
  ⟨{ left := fun b ↦ (t ⟨b.1, by omega⟩).1
     bulk := chainConfigEquiv L (m + 1) (fun _ ↦ holeIdx (m + 1))
     right := fun b ↦ 1 - (t ⟨b.1, by omega⟩).1 },
   fun b ↦ by
     have hle := (t ⟨b.1, by omega⟩).2
     simp only [chainDualTotalSpeciesCount_apply, chainConfigEquiv_apply,
       singleSiteOccupEquiv_apply_count, speciesIdx_ne_holeIdx, ↓reduceIte, sum_const_zero,
       add_zero]
     omega⟩

theorem mem_chainDualSectorAbsorbingFinset_labeledAbsorbedDualSector (L : ℕ) {m : ℕ}
    (t : Fin m → Fin 2) :
    labeledAbsorbedDualSector L t ∈
      chainDualSectorAbsorbingFinset L (m + 1) (fun _ : Fin m ↦ 1) := by
  rw [mem_chainDualSectorAbsorbingFinset_iff, isChainDualAbsorbed_iff]
  intro x b; simp [labeledAbsorbedDualSector, speciesIdx_ne_holeIdx]

/-- Dynamic absorption probability
$\mathcal{P}_{x_1, \dots, x_m}(t_1, \dots, t_m)$ (`\eqref{absProbabilitiesIntegrable}`) of $m$
distinctly colored dual particles starting at $x_1, \dots, x_m$ and absorbing at the left
boundary ($t_k = 1$) or right boundary ($t_k = 0$) under unit boundary absorption rates. -/
noncomputable def labeledDualAbsorbProb (L : ℕ) [NeZero L] {m : ℕ} (x : Fin m → Fin L)
    (hx : Function.Injective x) (t : Fin m → Fin 2) : ℝ :=
  absorbingLimitProb
    (chainDualSectorGeneratorMatrix (L := L) (N := m + 1)
      (unitLabeledRate m) (unitLabeledRate m) (fun _ : Fin m ↦ 1))
    (labeledInitialDualSector L x hx) (labeledAbsorbedDualSector L t)

private def absorbedSubtypeEquivFin2 (L m : ℕ) :
    (Fin m → Fin 2) ≃
      { v : ChainDualSector L (m + 1) 1 (fun _ : Fin m ↦ 1) //
        v ∈ chainDualSectorAbsorbingFinset L (m + 1) (fun _ : Fin m ↦ 1) } where
  toFun t := ⟨labeledAbsorbedDualSector L t,
    mem_chainDualSectorAbsorbingFinset_labeledAbsorbedDualSector L t⟩
  invFun v k := ⟨v.1.1.left ⟨k.1, by omega⟩, by
    have hcnt := v.1.2 ⟨k.1, by omega⟩
    simp only [chainDualTotalSpeciesCount_apply] at hcnt; omega⟩
  left_inv t := by ext k; rfl
  right_inv v := by
    apply Subtype.ext; apply Subtype.ext
    have habs := (isChainDualAbsorbed_iff v.1.1).mp
      ((mem_chainDualSectorAbsorbingFinset_iff v.1).mp v.2)
    ext x A
    · rfl
    · simp only [labeledAbsorbedDualSector, chainConfigEquiv_apply,
        singleSiteOccupEquiv_apply_count]
      rcases eq_speciesIdx_or_eq_holeIdx A with ⟨b, rfl⟩ | rfl
      · simp [habs x b, speciesIdx_ne_holeIdx]
      · simp only [↓reduceIte, siteOccupation_hole_eq]
        have h0 : ∑ b : Fin ((m + 1) - 1), v.1.1.bulk x (speciesIdx b) = 0 :=
          sum_eq_zero fun b _ ↦ habs x b
        omega
    · have hcnt := v.1.2 x
      have h0 : ∑ z : Fin L, v.1.1.bulk z (speciesIdx x) = 0 := sum_eq_zero fun z _ ↦ habs z x
      simp only [chainDualTotalSpeciesCount_apply, h0, add_zero] at hcnt
      change 1 - v.1.1.left x = v.1.1.right x; omega

/-- Total absorption probability over all $2^m$ boundary exit choices equals $1$. -/
theorem sum_labeledDualAbsorbProb_eq_one {L : ℕ} [NeZero L] {m : ℕ}
    (x : Fin m → Fin L) (hx : Function.Injective x) :
    ∑ t : Fin m → Fin 2, labeledDualAbsorbProb L x hx t = 1 := by
  let Q := chainDualSectorGeneratorMatrix (L := L) (N := m + 1)
    (unitLabeledRate m) (unitLabeledRate m) (fun _ : Fin m ↦ 1)
  have hQ : Q.IsMarkovGenerator :=
    isMarkovGenerator_chainDualSectorGeneratorMatrix (unitLabeledRate_nonneg m)
      (unitLabeledRate_nonneg m) _
  have hAbs : ∀ v ∈ chainDualSectorAbsorbingFinset L (m + 1) (fun _ : Fin m ↦ 1),
      ∀ w, Q v w = 0 :=
    fun v hv w ↦ chainDualSectorGeneratorMatrix_eq_zero_of_mem_absorbing _ _ hv w
  have htot : 0 < totalReservoirRate (unitLabeledRate m) := by
    rw [totalReservoirRate_apply, unitLabeledRate_sum_eq_one]; exact zero_lt_one
  have hReach := exists_reachablePosRate_chainDualSectorAbsorbingFinset (L := L)
    (unitLabeledRate_nonneg m) (unitLabeledRate_nonneg m) htot (c := fun _ : Fin m ↦ 1)
  have hprob := isProbDist_absorbingLimitProb hQ hAbs hReach (labeledInitialDualSector L x hx)
  have hcomp := (absorbedSubtypeEquivFin2 L m).sum_comp
    (fun w ↦ absorbingLimitProb Q (labeledInitialDualSector L x hx) w.1)
  refine hcomp.trans ?_
  rw [Finset.sum_coe_sort (chainDualSectorAbsorbingFinset L (m + 1) (fun _ : Fin m ↦ 1))
      (fun v ↦ absorbingLimitProb Q (labeledInitialDualSector L x hx) v),
    sum_subset (subset_univ _) fun v _ hv ↦
      absorbingLimitProb_eq_zero_of_notMem hQ hAbs hReach _ hv]
  exact hprob.sum_eq_one

private noncomputable def probeRate {m : ℕ} (hm : 0 < m) (t : Fin m → Fin 2) (r : Fin 2) :
    Fin (m + 1) → ℝ :=
  fun A ↦ if h : A = holeIdx (m + 1) then
    1 - ((univ.filter fun k : Fin m ↦ t k = r).card : ℝ) / (m : ℝ)
  else
    let a := Classical.choose ((eq_speciesIdx_or_eq_holeIdx A).resolve_right h)
    if t ⟨a.1, by have := a.2; omega⟩ = r then (1 : ℝ) / (m : ℝ) else 0

private lemma probeRate_species {m : ℕ} (hm : 0 < m) (t : Fin m → Fin 2) (r : Fin 2) (k : Fin m) :
    probeRate hm t r (speciesIdx ⟨k.1, by omega⟩) =
      if t k = r then (1 : ℝ) / (m : ℝ) else 0 := by
  have hne : speciesIdx (N := m + 1) ⟨k.1, by omega⟩ ≠ holeIdx (m + 1) := speciesIdx_ne_holeIdx _
  dsimp only [probeRate]; simp only [hne, ↓reduceDIte]
  rw [show (⟨(Classical.choose ((eq_speciesIdx_or_eq_holeIdx
        (speciesIdx (N := m + 1) ⟨k.1, by omega⟩)).resolve_right hne)).1, _⟩ : Fin m) = k from
      Fin.ext (congrArg Fin.val (speciesIdx_injective (Classical.choose_spec
        ((eq_speciesIdx_or_eq_holeIdx
          (speciesIdx (N := m + 1) ⟨k.1, by omega⟩)).resolve_right hne)).symm))]

private lemma probeRate_nonneg {m : ℕ} (hm : 0 < m) (t : Fin m → Fin 2) (r : Fin 2)
    (A : Fin (m + 1)) : 0 ≤ probeRate hm t r A := by
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨b, rfl⟩ | rfl
  · rw [show b = ⟨b.1, by omega⟩ from Fin.ext rfl, probeRate_species]; split_ifs <;> positivity
  · dsimp only [probeRate]; simp only [↓reduceDIte]
    have hle : ((univ.filter fun k : Fin m ↦ t k = r).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin m)
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hm)]; exact hle

private lemma probeRate_sum_eq_one {m : ℕ} (hm : 0 < m) (t : Fin m → Fin 2) (r : Fin 2) :
    ∑ A : Fin (m + 1), probeRate hm t r A = 1 := by
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]
  let e : Fin m ≃ Fin ((m + 1) - 1) := finCongr (by omega)
  have hsp : ∑ b : Fin ((m + 1) - 1), probeRate hm t r (speciesIdx b) =
      ((univ.filter fun k : Fin m ↦ t k = r).card : ℝ) / (m : ℝ) := by
    rw [← e.sum_comp]
    have hite : ∀ k : Fin m, probeRate hm t r (speciesIdx (e k)) =
        (if t k = r then (1 : ℝ) else 0) * ((1 : ℝ) / (m : ℝ)) := fun k ↦ by
      rw [show e k = ⟨k.1, by omega⟩ from Fin.ext rfl, probeRate_species]; split_ifs <;> ring
    simp_rw [hite, ← sum_mul, sum_boole, one_div, mul_comm, div_eq_inv_mul]
  have hhole : probeRate hm t r (holeIdx (m + 1)) =
      1 - ((univ.filter fun k : Fin m ↦ t k = r).card : ℝ) / (m : ℝ) := by
    dsimp only [probeRate]; simp only [↓reduceDIte]
  rw [hsp, hhole]; ring

private lemma probeDensProd_eq_ite {m : ℕ} (hm : 0 < m) (t s : Fin m → Fin 2) :
    (∏ k : Fin m, probeRate hm t 1 (speciesIdx ⟨k.1, by omega⟩) ^ (s k).1 *
        probeRate hm t 0 (speciesIdx ⟨k.1, by omega⟩) ^ (1 - (s k).1)) =
      if s = t then ((1 : ℝ) / (m : ℝ)) ^ m else 0 := by
  simp_rw [probeRate_species]
  by_cases hst : s = t
  · subst hst; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hfac : ∀ k : Fin m,
        (if s k = 1 then (1 : ℝ) / (m : ℝ) else 0) ^ (s k).1 *
          (if s k = 0 then (1 : ℝ) / (m : ℝ) else 0) ^ (1 - (s k).1) =
          (1 : ℝ) / (m : ℝ) := fun k ↦ by
      rcases Fin.exists_fin_two.mp ⟨s k, rfl⟩ with hk | hk <;> simp [hk]
    simp_rw [hfac, prod_const, card_univ, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hst
    refine prod_eq_zero (mem_univ k₀) ?_
    rcases Fin.exists_fin_two.mp ⟨s k₀, rfl⟩ with hsk | hsk <;>
      rcases Fin.exists_fin_two.mp ⟨t k₀, rfl⟩ with htk | htk <;> simp_all

/-- Exact equality between the dynamic absorption probability `labeledDualAbsorbProb` and the
closed-form polynomial coefficient `closedFormAbsorbProb` of Theorem 2 (`main.tex:963`,
`main.tex:1254`). -/
theorem labeledDualAbsorbProb_eq_closedFormAbsorbProb {L : ℕ} [NeZero L] (hL : 2 ≤ L) {m : ℕ}
    {x : Fin m → Fin L} (hx : StrictMono x) (t : Fin m → Fin 2) :
    labeledDualAbsorbProb L x hx.injective t = closedFormAbsorbProb L x t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have ht : t = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst ht
    have h1 := sum_labeledDualAbsorbProb_eq_one (L := L) x hx.injective
    have huniv : (univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
      ext s; simp only [mem_univ, mem_singleton, true_iff]; exact funext fun i ↦ Fin.elim0 i
    rw [huniv, sum_singleton] at h1
    rw [h1, closedFormAbsorbProb_apply, Finset.filter_true_of_mem fun _ _ j ↦ Fin.elim0 j,
      huniv, sum_singleton]
    simp only [corrFactorF_apply, Fin.sum_univ_zero, Fin.prod_univ_zero, mul_one, tsub_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
  · let α := probeRate hm t 1
    let β := probeRate hm t 0
    have hα_nn : ∀ A, 0 ≤ α A := probeRate_nonneg hm t 1
    have hβ_nn : ∀ A, 0 ≤ β A := probeRate_nonneg hm t 0
    have hα1 : ∑ A, α A = 1 := probeRate_sum_eq_one hm t 1
    have hβ1 : ∑ A, β A = 1 := probeRate_sum_eq_one hm t 0
    let a_id : Fin m → Fin ((m + 1) - 1) := fun k ↦ ⟨k.1, by omega⟩
    have hgen : chainDualSectorGeneratorMatrix (L := L) α β (fun _ : Fin m ↦ 1) =
        chainDualSectorGeneratorMatrix (L := L)
          (unitLabeledRate m) (unitLabeledRate m) (fun _ : Fin m ↦ 1) := by
      have htotA : totalReservoirRate α = 1 := by rw [totalReservoirRate_apply]; exact hα1
      have htotB : totalReservoirRate β = 1 := by rw [totalReservoirRate_apply]; exact hβ1
      have htotU : totalReservoirRate (unitLabeledRate m) = 1 := by
        rw [totalReservoirRate_apply]; exact unitLabeledRate_sum_eq_one m
      simp only [chainDualSectorGeneratorMatrix_def, sectorJumpGenerator_def]
      congr 1; ext u v
      simp only [chainDualStirringRateKernel, htotA, htotB, htotU]
    have hdual := stirringNESS_duality_eq_sum_absorbingLimitProb_chainDualSector hL
      hα_nn hβ_nn hα1 hβ1 (labeledInitialDualSector L x hx.injective)
    rw [hgen] at hdual
    have hlhs : (∑ n : StirringConfig (Fin L) (m + 1) 1,
          stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
            (chainBoundaryCoupling L) (chainReservoirRates α β) n *
            chainDualityFunc (fun b ↦ α (speciesIdx b)) (fun b ↦ β (speciesIdx b)) n
              (labeledInitialDualSector L x hx.injective).1) =
        chainSteadyCorrelation α β x a_id := by
      rw [chainSteadyCorrelation_eq_stirringNESS hL hα_nn hβ_nn hα1 hβ1 x a_id]
      refine sum_congr rfl fun n _ ↦ ?_
      obtain ⟨τ, rfl⟩ := (chainConfigEquiv L (m + 1)).surjective n
      change stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β) (chainConfigEquiv L (m + 1) τ) *
        chainDualityFunc (fun b ↦ α (speciesIdx b)) (fun b ↦ β (speciesIdx b))
          (chainConfigEquiv L (m + 1) τ) (plantedChainDualConfig x a_id) = _
      rw [chainDualityFunc_plantedChainDualConfig _ _ hx.injective, mul_comm]
      refine congrArg (· * _) (prod_congr rfl fun k _ ↦ ?_)
      simp [eq_comm]
    have hrhs : (∑ v ∈ chainDualSectorAbsorbingFinset L (m + 1) (fun _ : Fin m ↦ 1),
          absorbingLimitProb
            (chainDualSectorGeneratorMatrix (L := L) (unitLabeledRate m) (unitLabeledRate m)
              (fun _ : Fin m ↦ 1)) (labeledInitialDualSector L x hx.injective) v *
            (∏ b : Fin ((m + 1) - 1), α (speciesIdx b) ^ v.1.left b) *
            (∏ b : Fin ((m + 1) - 1), β (speciesIdx b) ^ v.1.right b)) =
        ((1 : ℝ) / (m : ℝ)) ^ m * labeledDualAbsorbProb L x hx.injective t := by
      rw [← Finset.sum_coe_sort (chainDualSectorAbsorbingFinset L (m + 1) (fun _ : Fin m ↦ 1)),
        ← (absorbedSubtypeEquivFin2 L m).sum_comp]
      have hterm : ∀ s : Fin m → Fin 2,
          absorbingLimitProb
              (chainDualSectorGeneratorMatrix (L := L) (unitLabeledRate m) (unitLabeledRate m)
                (fun _ : Fin m ↦ 1))
              (labeledInitialDualSector L x hx.injective) (labeledAbsorbedDualSector L s) *
            (∏ b : Fin ((m + 1) - 1),
              α (speciesIdx b) ^ (labeledAbsorbedDualSector L s).1.left b) *
            (∏ b : Fin ((m + 1) - 1),
              β (speciesIdx b) ^ (labeledAbsorbedDualSector L s).1.right b) =
          if s = t then ((1 : ℝ) / (m : ℝ)) ^ m * labeledDualAbsorbProb L x hx.injective t else 0 :=
        fun s ↦ by
          let e : Fin m ≃ Fin ((m + 1) - 1) := finCongr (by omega)
          have hprods :
              (∏ b : Fin ((m + 1) - 1),
                α (speciesIdx b) ^ (labeledAbsorbedDualSector L s).1.left b) *
              (∏ b : Fin ((m + 1) - 1),
                β (speciesIdx b) ^ (labeledAbsorbedDualSector L s).1.right b) =
              ∏ k : Fin m, α (speciesIdx ⟨k.1, by omega⟩) ^ (s k).1 *
                β (speciesIdx ⟨k.1, by omega⟩) ^ (1 - (s k).1) := by
            rw [← prod_mul_distrib, ← e.prod_comp]
            exact prod_congr rfl fun k _ ↦ by simp [labeledAbsorbedDualSector, e]
          rw [mul_assoc, hprods, probeDensProd_eq_ite hm t s]
          split_ifs with hst
          · subst hst; rw [mul_comm]; rfl
          · simp
      refine (sum_congr rfl fun s _ ↦ hterm s).trans ?_
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hlhs, thm_steady_state_correlations α β hx a_id, hrhs] at hdual
    have hlhs2 : (∑ s : Fin m → Fin 2,
          (∏ k : Fin m, α (speciesIdx (a_id k)) ^ (s k).1 *
            β (speciesIdx (a_id k)) ^ (1 - (s k).1)) * closedFormAbsorbProb L x s) =
        ((1 : ℝ) / (m : ℝ)) ^ m * closedFormAbsorbProb L x t := by
      dsimp only [a_id, α, β]
      simp_rw [probeDensProd_eq_ite hm t, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [hlhs2] at hdual
    have hpow_ne : (((1 : ℝ) / (m : ℝ)) ^ m) ≠ 0 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      positivity
    exact mul_left_cancel₀ hpow_ne hdual.symm

/-- **Corollary 1 (`\label{Corolollary-ABS_Corr-abstract}`, `\eqref{NESS-expectation-ABS}`)**:
for any $m$ ordered sites $x_1 < \dots < x_m$ and any species tuple $a_1, \dots, a_m \in
\{1, \dots, N - 1\}$, the $m$-point NESS correlation equals the polynomial in the boundary
densities weighted by the dual particle absorption probabilities `labeledDualAbsorbProb`. -/
theorem cor_correlations_via_duality {L N m : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1)
    {x : Fin m → Fin L} (hx : StrictMono x) (a : Fin m → Fin (N - 1)) :
    ∑ τ : ChainConfig L N,
        stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) (chainConfigEquiv L N τ) *
          (∏ k : Fin m, if τ (x k) = speciesIdx (a k) then (1 : ℝ) else 0) =
      ∑ t : Fin m → Fin 2,
        (∏ k : Fin m, α (speciesIdx (a k)) ^ (t k).1 * β (speciesIdx (a k)) ^ (1 - (t k).1)) *
          labeledDualAbsorbProb L x hx.injective t := by
  have hcorr := thm_steady_state_correlations_stirringNESS hL hα_nn hβ_nn hα1 hβ1 hx a
  have hlhs : (∑ τ : ChainConfig L N,
        stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) (chainConfigEquiv L N τ) *
          (∏ k : Fin m, if τ (x k) = speciesIdx (a k) then (1 : ℝ) else 0)) =
      ∑ n : StirringConfig (Fin L) N 1,
        (∏ k : Fin m, if n (x k) (speciesIdx (a k)) = 1 then (1 : ℝ) else 0) *
          stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
            (chainBoundaryCoupling L) (chainReservoirRates α β) n := by
    rw [← (chainConfigEquiv L N).sum_comp]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [mul_comm]; congr 1; refine prod_congr rfl fun k _ ↦ ?_
    simp [eq_comm]
  rw [hlhs, hcorr]; refine sum_congr rfl fun t _ ↦ ?_
  rw [labeledDualAbsorbProb_eq_closedFormAbsorbProb hL hx t]

/-- Direct $N$-species sector-duality version of Corollary 1: the $m$-point NESS correlation
equals the expectation over the absorbed states in `chainDualSectorAbsorbingFinset L N c`
started from `plantedChainDualConfig x a`. -/
theorem cor_correlations_via_sector_duality {L N m : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1)
    {x : Fin m → Fin L} (hx : Function.Injective x) (a : Fin m → Fin (N - 1)) :
    let c : Fin (N - 1) → ℕ := fun b ↦ (univ.filter fun k : Fin m ↦ a k = b).card
    have hu₀ : ∀ b : Fin (N - 1),
        chainDualTotalSpeciesCount (plantedChainDualConfig x a) b = c b := fun b ↦ by
      simp only [chainDualTotalSpeciesCount_apply, plantedChainDualConfig_left,
        plantedChainDualConfig_bulk, plantedChainDualConfig_right, Pi.zero_apply, zero_add,
        add_zero, chainConfigEquiv_apply, singleSiteOccupEquiv_apply_count]
      rw [← sum_subset (subset_univ (univ.image x)) fun z _ hz ↦ by
        have hne : ∀ k : Fin m, x k ≠ z := fun k hk ↦ hz (mem_image.mpr ⟨k, mem_univ k, hk⟩)
        rw [plantedChainConfig_apply_of_forall_ne x a hne]; simp [speciesIdx_ne_holeIdx],
        sum_image hx.injOn]
      simp_rw [plantedChainConfig_apply_at hx a, speciesIdx_injective.eq_iff, eq_comm]
      rw [sum_boole, Nat.cast_id]
      dsimp only [c]; congr 1; ext k; simp [eq_comm]
    ∑ τ : ChainConfig L N,
        stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) (chainConfigEquiv L N τ) *
          (∏ k : Fin m, if τ (x k) = speciesIdx (a k) then (1 : ℝ) else 0) =
      ∑ v ∈ chainDualSectorAbsorbingFinset L N c,
        absorbingLimitProb (chainDualSectorGeneratorMatrix α β c)
          ⟨plantedChainDualConfig x a, hu₀⟩ v *
          (∏ b : Fin (N - 1), α (speciesIdx b) ^ v.1.left b) *
          (∏ b : Fin (N - 1), β (speciesIdx b) ^ v.1.right b) := by
  intro c hu₀
  have hbridge := stirringNESS_duality_eq_sum_absorbingLimitProb_chainDualSector hL hα_nn hβ_nn
    hα1 hβ1 ⟨plantedChainDualConfig x a, hu₀⟩
  rw [← hbridge, ← (chainConfigEquiv L N).sum_comp]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [chainDualityFunc_plantedChainDualConfig _ _ hx a τ]

/-! ### 3. Corollary 2, $L = 2$ explicit examples, and Remark 3 -/

/-- Sign identity $\delta_{\tau_z, b} - \delta_{\tau_z, N} = (-1)^{\delta_{\tau_z, N}}$ whenever
$\tau_z \in \{b, N\}$ (`main.tex:999`). -/
theorem indicator_sub_hole_eq_neg_one_pow {N : ℕ} [NeZero N] {A : Fin N} {b : Fin (N - 1)}
    (h : A = speciesIdx b ∨ A = holeIdx N) :
    ((if A = speciesIdx b then (1 : ℝ) else 0) - if A = holeIdx N then 1 else 0) =
      (-1 : ℝ) ^ (if A = holeIdx N then 1 else 0) := by
  rcases h with rfl | rfl <;> simp [speciesIdx_ne_holeIdx]

private noncomputable def unSpeciesIdxChain {N : ℕ} [NeZero N] {A : Fin N} (hA : A ≠ holeIdx N) :
    Fin (N - 1) := Classical.choose ((eq_speciesIdx_or_eq_holeIdx A).resolve_right hA)

private lemma speciesIdx_unSpeciesIdxChain {N : ℕ} [NeZero N] {A : Fin N} (hA : A ≠ holeIdx N) :
    speciesIdx (unSpeciesIdxChain hA) = A :=
  (Classical.choose_spec ((eq_speciesIdx_or_eq_holeIdx A).resolve_right hA)).symm

private lemma triple_ext_chain {L N : ℕ} {m₁ m₂ : Fin (L + 1)} (hval : m₁.1 = m₂.1)
    {x₁ : Fin m₁.1 → Fin L} {hx₁ : StrictMono x₁} {b₁ : Fin m₁.1 → Fin (N - 1)}
    {x₂ : Fin m₂.1 → Fin L} {hx₂ : StrictMono x₂} {b₂ : Fin m₂.1 → Fin (N - 1)}
    (hx : ∀ k : Fin m₁.1, x₁ k = x₂ (Fin.cast hval k))
    (hb : ∀ k : Fin m₁.1, b₁ k = b₂ (Fin.cast hval k)) :
    (⟨m₁, ⟨x₁, hx₁⟩, b₁⟩ :
      Σ m : Fin (L + 1), Σ _ : {x : Fin m.1 → Fin L // StrictMono x}, (Fin m.1 → Fin (N - 1))) =
    ⟨m₂, ⟨x₂, hx₂⟩, b₂⟩ := by
  have hm : m₁ = m₂ := Fin.ext hval
  subst hm; congr 2
  · exact Subtype.ext (funext fun k ↦ by simpa using hx k)
  · exact funext fun k ↦ by simpa using hb k

/-- General inclusion-exclusion reconstruction of any weight function $\mu : \Omega' \to \mathbb{R}$
from its multi-point species indicator expectations (`\eqref{implicit-mass-function}`). -/
theorem chainConfig_mass_eq_sum_correlations {L N : ℕ} [NeZero N]
    (μ : ChainConfig L N → ℝ) (τ : ChainConfig L N) :
    μ τ =
      ∑ m : Fin (L + 1),
        ∑ x ∈ univ.filter (fun x : Fin m.1 → Fin L ↦ StrictMono x),
          (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ Set.range x),
            if τ z = holeIdx N then (1 : ℝ) else 0) *
            ∑ b : Fin m.1 → Fin (N - 1),
              (∏ k : Fin m.1,
                ((if τ (x k) = speciesIdx (b k) then (1 : ℝ) else 0) -
                  if τ (x k) = holeIdx N then (1 : ℝ) else 0)) *
                (∑ σ : ChainConfig L N, μ σ *
                  ∏ k : Fin m.1, if σ (x k) = speciesIdx (b k) then (1 : ℝ) else 0) := by
  classical
  let Triple := Σ m : Fin (L + 1),
    Σ _ : {x : Fin m.1 → Fin L // StrictMono x}, (Fin m.1 → Fin (N - 1))
  let toCfg (p : Triple) : ChainConfig L N := plantedChainConfig p.2.1.1 p.2.2
  let occ (σ : ChainConfig L N) : Finset (Fin L) := univ.filter fun z ↦ σ z ≠ holeIdx N
  have hcard_lt : ∀ σ : ChainConfig L N, (occ σ).card < L + 1 := fun σ ↦ by
    have := card_le_univ (occ σ); rw [Fintype.card_fin] at this; omega
  let ofCfg (σ : ChainConfig L N) : Triple :=
    ⟨⟨(occ σ).card, hcard_lt σ⟩,
     ⟨fun k ↦ (occ σ).orderEmbOfFin rfl k, ((occ σ).orderEmbOfFin rfl).strictMono⟩,
     fun k ↦ unSpeciesIdxChain (mem_filter.mp ((occ σ).orderEmbOfFin_mem rfl k)).2⟩
  have hleft : Function.LeftInverse ofCfg toCfg := fun ⟨m, ⟨x, hx⟩, b⟩ ↦ by
    have hocc : occ (plantedChainConfig x b) = univ.image x := by
      ext z; simp only [occ, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hz; by_contra hnot
        exact hz (plantedChainConfig_apply_of_forall_ne x b fun k hk ↦ hnot ⟨k, hk⟩)
      · rintro ⟨k, _, rfl⟩
        rw [plantedChainConfig_apply_at hx.injective b k]; exact speciesIdx_ne_holeIdx (b k)
    have hcard : (occ (plantedChainConfig x b)).card = m.1 := by
      rw [hocc, card_image_of_injective _ hx.injective, card_fin]
    have hemb : ∀ k : Fin m.1, (occ (plantedChainConfig x b)).orderEmbOfFin hcard k = x k :=
      fun k ↦ (congrFun ((occ (plantedChainConfig x b)).orderEmbOfFin_unique hcard
        (fun j ↦ by rw [hocc]; exact mem_image_of_mem _ (mem_univ j)) hx) k).symm
    refine triple_ext_chain hcard (fun k ↦ hemb (Fin.cast hcard k)) (fun k ↦ ?_)
    have hval : plantedChainConfig x b ((occ (plantedChainConfig x b)).orderEmbOfFin rfl k) =
        speciesIdx (b (Fin.cast hcard k)) := by
      change plantedChainConfig x b
        (((occ (plantedChainConfig x b)).orderEmbOfFin hcard) (Fin.cast hcard k)) = _
      rw [hemb (Fin.cast hcard k), plantedChainConfig_apply_at hx.injective b (Fin.cast hcard k)]
    exact speciesIdx_injective ((speciesIdx_unSpeciesIdxChain _).trans hval)
  have hright : Function.RightInverse ofCfg toCfg := fun σ ↦ by
    ext z; dsimp [ofCfg, toCfg]
    let emb := (occ σ).orderEmbOfFin rfl
    by_cases hz : z ∈ occ σ
    · have hmem : z ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hz
      rcases hmem with ⟨k, rfl⟩
      rw [plantedChainConfig_apply_at emb.injective _ k, speciesIdx_unSpeciesIdxChain]
    · have hne : ∀ k, emb k ≠ z := fun k hk ↦ hz (hk ▸ (occ σ).orderEmbOfFin_mem rfl k)
      have hhole : σ z = holeIdx N := by simpa [occ] using hz
      rw [hhole, plantedChainConfig_apply_of_forall_ne _ _ hne]
  let e : Triple ≃ ChainConfig L N := ⟨toCfg, ofCfg, hleft, hright⟩
  have hid : μ τ = (chainS1Inv L N *ᵥ (chainS1 L N *ᵥ μ)) τ := by
    rw [mulVec_mulVec, chainS1Inv_mul_chainS1, one_mulVec]
  rw [hid, mulVec, dotProduct, ← e.sum_comp]
  simp only [Triple, Fintype.sum_sigma]
  refine sum_congr rfl fun m _ ↦ ?_
  let g (x : Fin m.1 → Fin L) : ℝ :=
    (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ Set.range x),
      if τ z = holeIdx N then (1 : ℝ) else 0) *
      ∑ b : Fin m.1 → Fin (N - 1),
        (∏ k : Fin m.1, ((if τ (x k) = speciesIdx (b k) then (1 : ℝ) else 0) -
          if τ (x k) = holeIdx N then (1 : ℝ) else 0)) *
          (∑ σ : ChainConfig L N, μ σ *
            ∏ k : Fin m.1, if σ (x k) = speciesIdx (b k) then (1 : ℝ) else 0)
  have hsub : (∑ u : {x : Fin m.1 → Fin L // StrictMono x}, g u.1) =
      ∑ x ∈ univ.filter (fun x : Fin m.1 → Fin L ↦ StrictMono x), g x :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) g).symm
  rw [← hsub]
  refine sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
  dsimp only [g]; rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
  dsimp [e, toCfg]
  have hs1 : (chainS1 L N *ᵥ μ) (plantedChainConfig x b) =
      ∑ σ : ChainConfig L N, μ σ *
        ∏ k : Fin m.1, if σ (x k) = speciesIdx (b k) then (1 : ℝ) else 0 := by
    simp only [mulVec, dotProduct, chainS1_apply]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [mul_comm]; congr 1
    rw [← prod_filter_mul_prod_filter_not univ (fun z : Fin L ↦ z ∈ univ.image x)]
    have hcompl : (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ univ.image x),
        if plantedChainConfig x b z = σ z ∨ plantedChainConfig x b z = holeIdx N
        then (1 : ℝ) else 0) = 1 := prod_eq_one fun z hz ↦ by
      have hne : ∀ k : Fin m.1, x k ≠ z := fun k hk ↦
        (mem_filter.mp hz).2 (mem_image.mpr ⟨k, mem_univ k, hk⟩)
      simp [plantedChainConfig_apply_of_forall_ne x b hne]
    have himg : univ.filter (fun z : Fin L ↦ z ∈ univ.image x) = univ.image x := by ext z; simp
    rw [hcompl, mul_one, himg, prod_image hx.injective.injOn]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [plantedChainConfig_apply_at hx.injective b k]
    simp [eq_comm]
  rw [hs1, ← mul_assoc]; congr 1
  rw [chainS1Inv_apply,
    ← prod_filter_mul_prod_filter_not univ (fun z : Fin L ↦ z ∉ Set.range x)]
  congr 1
  · refine prod_congr rfl fun z hz ↦ ?_
    have hne : ∀ k : Fin m.1, x k ≠ z := fun k hk ↦ (mem_filter.mp hz).2 ⟨k, hk⟩
    rw [plantedChainConfig_apply_of_forall_ne x b hne]
    simp [holeIdx_ne_speciesIdx]
  · have hrange : univ.filter (fun z : Fin L ↦ ¬ z ∉ Set.range x) = univ.image x := by ext z; simp
    rw [hrange, prod_image hx.injective.injOn]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [plantedChainConfig_apply_at hx.injective b k]
    have hsum1 : (∑ a : Fin (N - 1), if speciesIdx (b k) = speciesIdx a then (1 : ℝ) else 0) = 1 :=
      by simp [speciesIdx_injective.eq_iff]
    rw [hsum1, mul_one]

/-- **Corollary 2 (`\label{Corollary-NESS-ABS}`, `\eqref{implicit-mass-function}`)**: for $L \ge 2$
and nonnegative normalized reservoir rates, the NESS probability mass function
`stirringNESS ... (chainConfigEquiv L N τ)` is uniquely determined by the multi-point
correlations `chainSteadyCorrelation α β x b`. -/
theorem cor_ness_from_correlations {L N : ℕ} [NeZero N] (hL : 2 ≤ L) {α β : Fin N → ℝ}
    (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1) (τ : ChainConfig L N) :
    stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β) (chainConfigEquiv L N τ) =
      ∑ m : Fin (L + 1),
        ∑ x ∈ univ.filter (fun x : Fin m.1 → Fin L ↦ StrictMono x),
          (∏ z ∈ univ.filter (fun z : Fin L ↦ z ∉ Set.range x),
            if τ z = holeIdx N then (1 : ℝ) else 0) *
            ∑ b : Fin m.1 → Fin (N - 1),
              (∏ k : Fin m.1,
                ((if τ (x k) = speciesIdx (b k) then (1 : ℝ) else 0) -
                  if τ (x k) = holeIdx N then (1 : ℝ) else 0)) *
                chainSteadyCorrelation α β x b := by
  rw [chainConfig_mass_eq_sum_correlations
    (fun σ ↦ stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
      (chainBoundaryCoupling L) (chainReservoirRates α β) (chainConfigEquiv L N σ)) τ]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun x _ ↦ congrArg (_ * ·) ?_
  refine sum_congr rfl fun b _ ↦ congrArg (_ * ·) ?_
  rw [chainSteadyCorrelation_apply]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [mul_comm, chainPsi_eq_stirringNESS hL hα_nn hβ_nn hα1 hβ1 σ]

private lemma l2_eval_eq {N : ℕ} (μ : ChainConfig 2 N → ℝ) (A B : Fin N) :
    μ ![A, B] = ∑ σ : ChainConfig 2 N, μ σ * (if σ 0 = A then (1 : ℝ) else 0) *
      (if σ 1 = B then (1 : ℝ) else 0) := by
  rw [sum_eq_single (![A, B] : ChainConfig 2 N)]
  · simp [Fin.isValue]
  · intro σ _ hne; have h01 : σ 0 ≠ A ∨ σ 1 ≠ B := by
      by_contra hall; push Not at hall
      exact hne (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    rcases h01 with h | h <;> simp [h]
  · simp

/-- **$L = 2$ Example 1 (`main.tex:1006`)**: probability of two occupied sites $(a_0, a_0)$. -/
theorem example_L2_occupied_occupied {N : ℕ} (μ : ChainConfig 2 N → ℝ)
    (a₀ : Fin (N - 1)) :
    μ ![speciesIdx a₀, speciesIdx a₀] =
      ∑ σ : ChainConfig 2 N, μ σ *
        (if σ 0 = speciesIdx a₀ then (1 : ℝ) else 0) *
        (if σ 1 = speciesIdx a₀ then (1 : ℝ) else 0) :=
  l2_eval_eq μ _ _

private lemma indicator_hole_eq_one_sub_sum {N : ℕ} [NeZero N] (A : Fin N) :
    (if A = holeIdx N then (1 : ℝ) else 0) =
      1 - ∑ a : Fin (N - 1), if A = speciesIdx a then (1 : ℝ) else 0 := by
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a₀, rfl⟩ | rfl
  · simp [speciesIdx_ne_holeIdx, speciesIdx_injective.eq_iff]
  · simp [holeIdx_ne_speciesIdx]

/-- **$L = 2$ Example 2 (`main.tex:1012–1014`)**: probability of first site occupied by $a_0$ and
second site empty. -/
theorem example_L2_occupied_empty {N : ℕ} [NeZero N] (μ : ChainConfig 2 N → ℝ)
    (a₀ : Fin (N - 1)) :
    μ ![speciesIdx a₀, holeIdx N] =
      (∑ σ : ChainConfig 2 N, μ σ * if σ 0 = speciesIdx a₀ then (1 : ℝ) else 0) -
        ∑ a : Fin (N - 1), ∑ σ : ChainConfig 2 N, μ σ *
          (if σ 0 = speciesIdx a₀ then (1 : ℝ) else 0) *
          (if σ 1 = speciesIdx a then (1 : ℝ) else 0) := by
  rw [l2_eval_eq μ (speciesIdx a₀) (holeIdx N)]
  simp_rw [indicator_hole_eq_one_sub_sum, mul_sub, mul_one, sum_sub_distrib, mul_sum]
  congr 1; exact sum_comm

/-- **$L = 2$ Example 3 (`main.tex:1019–1021`)**: probability of both sites empty for any
probability distribution $\mu$ on $\Omega'$. -/
theorem example_L2_empty_empty {N : ℕ} [NeZero N] {μ : ChainConfig 2 N → ℝ}
    (hμ : IsProbDist μ) :
    μ ![holeIdx N, holeIdx N] =
      1 - (∑ a₁ : Fin (N - 1), ∑ σ : ChainConfig 2 N, μ σ *
            if σ 0 = speciesIdx a₁ then (1 : ℝ) else 0) -
        (∑ a₂ : Fin (N - 1), ∑ σ : ChainConfig 2 N, μ σ *
            if σ 1 = speciesIdx a₂ then (1 : ℝ) else 0) +
        ∑ a₁ : Fin (N - 1), ∑ a₂ : Fin (N - 1), ∑ σ : ChainConfig 2 N, μ σ *
          (if σ 0 = speciesIdx a₁ then (1 : ℝ) else 0) *
          (if σ 1 = speciesIdx a₂ then (1 : ℝ) else 0) := by
  rw [l2_eval_eq μ (holeIdx N) (holeIdx N)]
  have hexp : ∀ σ : ChainConfig 2 N,
      μ σ * (if σ 0 = holeIdx N then (1 : ℝ) else 0) *
        (if σ 1 = holeIdx N then (1 : ℝ) else 0) =
      μ σ - (∑ a₁ : Fin (N - 1), μ σ * if σ 0 = speciesIdx a₁ then (1 : ℝ) else 0) -
        (∑ a₂ : Fin (N - 1), μ σ * if σ 1 = speciesIdx a₂ then (1 : ℝ) else 0) +
        (∑ a₁ : Fin (N - 1), ∑ a₂ : Fin (N - 1), μ σ *
          (if σ 0 = speciesIdx a₁ then (1 : ℝ) else 0) *
          (if σ 1 = speciesIdx a₂ then (1 : ℝ) else 0)) := fun σ ↦ by
    rw [indicator_hole_eq_one_sub_sum (σ 0), indicator_hole_eq_one_sub_sum (σ 1)]
    have hring : ∀ x y : ℝ, μ σ * (1 - x) * (1 - y) =
        μ σ - μ σ * x - μ σ * y + μ σ * x * y := fun _ _ ↦ by ring
    rw [hring]; simp only [mul_sum, sum_mul]; congr 1; exact sum_comm
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, hμ.sum_eq_one]
  congr 1; · congr 1; · congr 1; · exact sum_comm
             · exact sum_comm
  · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm

/-- Explicit two-sided inverse of `siteBulkDualityMatrix` on `SiteOccupation N ν`:
$d_x^{-1} = \exp(-E^x) R_x^{-1}$ (`main.tex:1071–1075`). -/
noncomputable def siteBulkDualityMatrixInv {N ν : ℕ} [NeZero N] :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  NormedSpace.exp (-siteRaisingSum) * siteRevMatrixInv

@[simp]
theorem siteBulkDualityMatrix_mul_siteBulkDualityMatrixInv {N ν : ℕ} [NeZero N] :
    siteBulkDualityMatrix (N := N) (ν := ν) * siteBulkDualityMatrixInv = 1 := by
  rw [siteBulkDualityMatrix_def, siteBulkDualityMatrixInv, Matrix.mul_assoc,
    ← Matrix.mul_assoc (NormedSpace.exp siteRaisingSum),
    ← Matrix.exp_add_of_commute siteRaisingSum (-siteRaisingSum) (Commute.neg_right rfl),
    add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul, siteRevMatrix_mul_siteRevMatrixInv]

@[simp]
theorem siteBulkDualityMatrixInv_mul_siteBulkDualityMatrix {N ν : ℕ} [NeZero N] :
    siteBulkDualityMatrixInv (N := N) (ν := ν) * siteBulkDualityMatrix = 1 := by
  rw [siteBulkDualityMatrix_def, siteBulkDualityMatrixInv, Matrix.mul_assoc,
    ← Matrix.mul_assoc siteRevMatrixInv, siteRevMatrixInv_mul_siteRevMatrix, Matrix.one_mul,
    ← Matrix.exp_add_of_commute (-siteRaisingSum) siteRaisingSum (Commute.neg_left rfl),
    neg_add_cancel, NormedSpace.exp_zero]

/-- **Remark 3 (`\label{Remark-extension-graph-nu}`, `main.tex:1071–1075`)**: on any finite graph
$G = (V, \mathcal{E})$ and for any maximal occupancy $\nu \ge 0$, every measure (in particular, the
NESS probability mass function) $\mu : \Omega \to \mathbb{R}$ is uniquely determined by its
bulk falling-factorial expectations
$\sum_{\mathbf{m} \in \Omega} \mu(\mathbf{m}) \prod_{x \in V} d_x(m^x, \xi^x)$ as
$\boldsymbol{\xi}$ ranges over $\Omega$. -/
theorem remark_graph_ness_determined_by_falling_factorial_moments
    {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} [NeZero N]
    {μ₁ μ₂ : StirringConfig V N ν → ℝ}
    (hmom : ∀ ξ : StirringConfig V N ν,
      (∑ m : StirringConfig V N ν, μ₁ m * ∏ x : V, singleSiteDualityFactor (m x) (ξ x)) =
        ∑ m : StirringConfig V N ν, μ₂ m * ∏ x : V, singleSiteDualityFactor (m x) (ξ x)) :
    μ₁ = μ₂ := by
  let D_bulk : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
    Matrix.of fun m ξ ↦ ∏ x : V, singleSiteDualityFactor (m x) (ξ x)
  let D_inv : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
    Matrix.of fun ξ m ↦ ∏ x : V, siteBulkDualityMatrixInv (ξ x) (m x)
  have hD_inv : D_bulk * D_inv = 1 := by
    ext m n
    simp only [D_bulk, D_inv, Matrix.mul_apply, of_apply, Matrix.one_apply]
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum fun (x : V) (ξx : SiteOccupation N ν) ↦
      singleSiteDualityFactor (m x) ξx * siteBulkDualityMatrixInv ξx (n x)]
    have hsite : ∀ x : V,
        (∑ ξx : SiteOccupation N ν,
          singleSiteDualityFactor (m x) ξx * siteBulkDualityMatrixInv ξx (n x)) =
        if m x = n x then 1 else 0 := fun x ↦ by
      simp_rw [← siteBulkDualityMatrix_apply]
      have hentry := congrFun (congrFun
        (siteBulkDualityMatrix_mul_siteBulkDualityMatrixInv (N := N) (ν := ν)) (m x)) (n x)
      simpa [Matrix.mul_apply, Matrix.one_apply] using hentry
    simp_rw [hsite]
    by_cases hmn : m = n
    · subst hmn; simp
    · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hmn
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
      exact prod_eq_zero (mem_univ x₀) (by simp [hx₀])
  have hvec : μ₁ ᵥ* D_bulk = μ₂ ᵥ* D_bulk := by
    ext ξ; simp only [Matrix.vecMul, dotProduct, D_bulk, of_apply]; exact hmom ξ
  calc μ₁ = μ₁ ᵥ* 1 := (vecMul_one μ₁).symm
    _ = (μ₁ ᵥ* D_bulk) ᵥ* D_inv := by rw [← hD_inv, vecMul_vecMul]
    _ = (μ₂ ᵥ* D_bulk) ᵥ* D_inv := by rw [hvec]
    _ = μ₂ ᵥ* 1 := by rw [← hD_inv, vecMul_vecMul]
    _ = μ₂ := vecMul_one μ₂

/-- **Remark (`main.tex:1303–1305`)**: replacing $(\mathbf{a}^+)_a^0, (\mathbf{a}^+)_a^{L+1}$ in
`\eqref{boundary-H-dual-chain}` by $\alpha_a, \beta_a$ gives boundary operators whose transposes
equal `chainHPrimeLeft α` and `chainHPrimeRight β` (`\eqref{eq:Hprimes}`). -/
theorem remark_chainHPrime_eq_transpose_dualBoundary {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) :
    (∑ a : Fin (N - 1), (α (speciesIdx a) • chainGlGen ⟨0, NeZero.pos L⟩ (holeIdx N) (speciesIdx a)
        - chainGlGen ⟨0, NeZero.pos L⟩ (speciesIdx a) (speciesIdx a)))ᵀ = chainHPrimeLeft α ∧
    (∑ a : Fin (N - 1), (β (speciesIdx a) • chainGlGen ⟨L - 1, Nat.sub_lt (NeZero.pos L)
          Nat.one_pos⟩ (holeIdx N) (speciesIdx a) - chainGlGen ⟨L - 1, Nat.sub_lt (NeZero.pos L)
            Nat.one_pos⟩ (speciesIdx a) (speciesIdx a)))ᵀ = chainHPrimeRight β := by
  have htr : ∀ (x : Fin L) (γ : Fin N → ℝ),
      (∑ a : Fin (N - 1), (γ (speciesIdx a) • chainGlGen x (holeIdx N) (speciesIdx a) -
        chainGlGen x (speciesIdx a) (speciesIdx a)))ᵀ = ∑ a : Fin (N - 1),
        (γ (speciesIdx a) • chainGlGen x (speciesIdx a) (holeIdx N) -
          chainGlGen x (speciesIdx a) (speciesIdx a)) := fun x γ ↦ by
    rw [transpose_sum]; refine sum_congr rfl fun a _ ↦ ?_
    simp [chainGlGen_def, transpose_sub, transpose_smul, chainSiteOp_transpose, fundGlGen_transpose]
  exact ⟨htr _ α, htr _ β⟩

/-- Operator identification (`main.tex:1303–1305`): evaluating `chainDualLeftGeneratorLinear α` and
`chainDualRightGeneratorLinear β` on coherent weights `α^left * β^right * g(τ)` reproduces
`chainHPrimeLeft α *ᵥ g` and `chainHPrimeRight β *ᵥ g`. -/
theorem remark_chainDualBoundaryGenerator_eq_chainHPrime_mulVec {L N : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1)
    (g : ChainConfig L N → ℝ) (ξ : ChainDualConfig L N 1) :
    let F : ChainDualConfig L N 1 → ℝ := fun η ↦ (∏ a : Fin (N - 1), α (speciesIdx a) ^ η.left a) *
      (∏ a : Fin (N - 1), β (speciesIdx a) ^ η.right a) * g ((chainConfigEquiv L N).symm η.bulk)
    let w : ℝ := (∏ a : Fin (N - 1), α (speciesIdx a) ^ ξ.left a) *
      (∏ a : Fin (N - 1), β (speciesIdx a) ^ ξ.right a)
    chainDualLeftGeneratorLinear α F ξ = w * (chainHPrimeLeft α *ᵥ g) ((chainConfigEquiv L N).symm
      ξ.bulk) ∧ chainDualRightGeneratorLinear β F ξ =
        w * (chainHPrimeRight β *ᵥ g) ((chainConfigEquiv L N).symm ξ.bulk) := by
  intro F w; set τ := (chainConfigEquiv L N).symm ξ.bulk
  have hbulk : ξ.bulk = chainConfigEquiv L N τ := ((chainConfigEquiv L N).apply_symm_apply _).symm
  have hpow : ∀ (γ : Fin N → ℝ) (e : Fin (N - 1) → ℕ) (a : Fin (N - 1)),
      (∏ b : Fin (N - 1), γ (speciesIdx b) ^ Function.update e a (e a + 1) b) =
        γ (speciesIdx a) * ∏ b : Fin (N - 1), γ (speciesIdx b) ^ e b := fun γ e a ↦ by
    rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ (fun b ↦ γ (speciesIdx b) ^ e b)
      (mem_univ a), Function.update_self, pow_succ, prod_congr rfl fun b hb ↦ by
        rw [Function.update_of_ne (ne_of_mem_erase hb)]]; ring
  have hsymm : ∀ (x : Fin L) (a : Fin (N - 1)), τ x = speciesIdx a → (chainConfigEquiv L N).symm
      (replaceSite ξ.bulk x (holeIdx N) (speciesIdx a)) = Function.update τ x (holeIdx N) := by
    intro x a hτ; apply (chainConfigEquiv L N).injective; rw [Equiv.apply_symm_apply]; ext z C
    by_cases hzx : z = x
    · subst hzx; rw [replaceSite_same, hbulk, siteTransfer_apply_of_pos (by simp [hτ]),
        chainConfigEquiv_apply_count, chainConfigEquiv_apply_count, Function.update_self, hτ]
      by_cases hCN : C = holeIdx N <;> by_cases hCa : C = speciesIdx a <;>
        simp [hCN, hCa, holeIdx_ne_speciesIdx]
    · simp [hzx, hbulk]
  have hstep : ∀ (x : Fin L) (γ : Fin N → ℝ) (st : Fin (N - 1) → ChainDualConfig L N 1),
      totalReservoirRate γ = 1 → (∀ a, τ x = speciesIdx a → F (st a) = w * γ (speciesIdx a) *
        g (Function.update τ x (holeIdx N))) →
      totalReservoirRate γ * ∑ a : Fin (N - 1), (ξ.bulk x (speciesIdx a) : ℝ) * (F (st a) - F ξ) =
        w * ((∑ a : Fin (N - 1), (γ (speciesIdx a) • chainGlGen x (speciesIdx a) (holeIdx N) -
          chainGlGen x (speciesIdx a) (speciesIdx a))) *ᵥ g) τ := by
    intro x γ st hγ hst
    have hgl : ∀ (a : Fin (N - 1)) (B : Fin N),
        (chainGlGen x (speciesIdx a) B *ᵥ g) τ =
          if τ x = speciesIdx a then g (Function.update τ x B) else 0 := fun a B ↦ by
      rw [chainGlGen_def, chainSiteOp_mulVec_apply]; simp_rw [fundGlGen_apply]
      by_cases hτ : τ x = speciesIdx a
      · simp only [hτ, ↓reduceIte]
        rw [sum_eq_single B]
        · simp
        · intro C _ hCB; simp [Ne.symm hCB]
        · simp
      · simp only [hτ, ↓reduceIte]; refine sum_eq_zero fun C _ ↦ ?_; simp [Ne.symm hτ]
    simp only [hγ, one_mul, sum_mulVec, Finset.sum_apply, sub_mulVec, smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hgl, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_; by_cases hτ : τ x = speciesIdx a
    · rw [show (ξ.bulk x (speciesIdx a) : ℝ) = 1 by simp [hbulk, hτ], one_mul, hst a hτ,
        show Function.update τ x (speciesIdx a) = τ by rw [← hτ]; exact Function.update_eq_self x τ]
      simp only [hτ, ↓reduceIte]; dsimp only [F, w]; ring
    · simp [show (ξ.bulk x (speciesIdx a) : ℝ) = 0 by simp [hbulk, Ne.symm hτ], hτ]
  refine ⟨(hstep ⟨0, NeZero.pos L⟩ α (chainDualAbsorbLeft ξ) (by simp [totalReservoirRate_apply,
    hα]) fun a hτ ↦ ?_).trans rfl, (hstep ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ β
    (chainDualAbsorbRight ξ) (by simp [totalReservoirRate_apply, hβ]) fun a hτ ↦ ?_).trans rfl⟩
  · have h0 : τ 0 = speciesIdx a := hτ
    have hpos : 0 < ξ.bulk 0 (speciesIdx a) := by simp [hbulk, h0]
    simp only [F, chainDualAbsorbLeft_of_pos hpos, hpow, hsymm 0 a h0]
    rw [show (0 : Fin L) = ⟨0, NeZero.pos L⟩ from rfl]; dsimp only [w]; ring
  · have hpos : 0 < ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) := by
      simp [hbulk, hτ]
    simp only [F, chainDualAbsorbRight_of_pos hpos, hpow, hsymm _ a hτ]
    dsimp only [w]; ring

end Papers.arxiv_2312_15532
