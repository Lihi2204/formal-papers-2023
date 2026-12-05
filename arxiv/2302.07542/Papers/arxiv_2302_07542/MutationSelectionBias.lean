module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingemar Kaj, Carina F. Mugal, Rebekka
   Müller, "A Wright-Fisher graph model and the impact of directional selection on genetic
   variation", arXiv:2302.07542, https://arxiv.org/abs/2302.07542. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07542.VariationBounds

/-!
# Mutation-Selection Bias Interaction and Two-Type Model

This module formalizes Section 5.1 of Kaj, Mugal, and Müller (`arXiv:2302.07542`):

1. **Inverse detailed balance (`eq:relationship_mutation_selection`, Section 5.1)**: explicit
   construction $\gamma_{uv}^j = \frac{1}{2} \ln(\eta_v^j \theta_{vu} / (\eta_u^j \theta_{uv}))$
   realizing any prescribed positive boundary distribution $(\eta_u^j)$ from mutation rates
   $(\theta_{uv})$, including the uniform monomorphic reference case.
2. **Three-stop-codon mixed-degree graph (`fig:stopcodons`, Section 5.1)**: transition matrix
   `stopCodonMutation` on `Fin 3` (`TAG`, `TAA`, `TGA`), non-homogeneity under equal edge rates,
   exact homogeneity characterization $\theta_{\mathrm{TAG}\to\mathrm{TAA}} =
   \theta_{\mathrm{TAA}\to\mathrm{TAG}} + \theta_{\mathrm{TAA}\to\mathrm{TGA}} =
   \theta_{\mathrm{TGA}\to\mathrm{TAA}}$, and canonical neutral reversible witness.
3. **Two-type mutation-selection model (`eq:eta_two_types`, Section 5.1)**: closed-form boundary
   distribution $(\eta_u^j, \eta_v^j)$, boundary ratio trichotomy around
   $\gamma = \frac{1}{2}\ln(\theta_v/\theta_u)$, opposing-versus-reinforcing bias trichotomy
   for $\widehat{\theta} / \widehat{\theta}^{\,0}$, effective mutation rate, and exact two-type
   diversity formula and upper bound $\pi \le 2\widehat{\theta}_{\mathrm{eff}} / L$.

## Main declarations

* `Papers.arxiv_2302_07542.inverseSelectionCoeff`,
  `Papers.arxiv_2302_07542.isScaledBoundaryDetailedBalance_inverseSelectionCoeff`: inverse
  mutation-selection relation (`eq:relationship_mutation_selection`).
* `Papers.arxiv_2302_07542.stopCodonMutation`,
  `Papers.arxiv_2302_07542.stopCodonMutation_equal_not_homogeneous`,
  `Papers.arxiv_2302_07542.stopCodonMutation_homogeneous_iff`,
  `Papers.arxiv_2302_07542.stopCodonMutation_canonical_witness`: three-stop-codon mixed-degree
  graph example (`fig:stopcodons`, lines 1120–1128).
* `Papers.arxiv_2302_07542.twoTypeBoundaryProb`,
  `Papers.arxiv_2302_07542.twoTypeBoundaryRatio_trichotomy`,
  `Papers.arxiv_2302_07542.twoType_bias_ratio_trichotomy`,
  `Papers.arxiv_2302_07542.twoType_effectiveMutationRate_const_eq`,
  `Papers.arxiv_2302_07542.twoType_asymptoticGeneticDiversity_eq`,
  `Papers.arxiv_2302_07542.twoType_asymptoticGeneticDiversity_le`: two-type mutation and
  fixation bias formulas (`eq:eta_two_types`, lines 1206–1213).
-/

@[expose] public section

namespace Papers.arxiv_2302_07542

open MeasureTheory Set Finset

section MutationSelectionBias

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Selection coefficients $\gamma_{uv}^j = \frac{1}{2} \ln\left(
\frac{\eta_v^j \theta_{vu}}{\eta_u^j \theta_{uv}} \right)$ realizing a prescribed positive
boundary distribution $(\eta_u^j)$ from positive mutation rates $(\theta_{uv})$
(`eq:relationship_mutation_selection`). -/
noncomputable def inverseSelectionCoeff {L : ℕ} (theta : V → V → ℝ)
    (eta : Fin L → V → ℝ) (j : Fin L) (u v : V) : ℝ :=
  if u = v then 0
  else (1 / 2) * Real.log (eta j v * theta v u / (eta j u * theta u v))

omit [Fintype V] in
theorem isAntisymmetricSelection_inverseSelectionCoeff {L : ℕ}
    {theta : V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, u ≠ v → 0 < theta u v)
    (heta : ∀ j u, 0 < eta j u) (j : Fin L) :
    IsAntisymmetricSelection (inverseSelectionCoeff theta eta j) := by
  intro u v
  by_cases huv : u = v
  · subst huv; simp [inverseSelectionCoeff]
  · simp only [inverseSelectionCoeff, huv, Ne.symm huv, ↓reduceIte]
    have hnum : 0 < eta j v * theta v u := mul_pos (heta j v) (htheta v u (Ne.symm huv))
    have hden : 0 < eta j u * theta u v := mul_pos (heta j u) (htheta u v huv)
    rw [Real.log_div hnum.ne' hden.ne', Real.log_div hden.ne' hnum.ne']
    ring

/-- Any positive boundary distribution $(\eta_u^j)_{u \in \mathcal{V}}$ solves the scaled detailed
balance equations (`def:detailed_balanceN`) under `inverseSelectionCoeff`
(`eq:relationship_mutation_selection`). -/
theorem isScaledBoundaryDetailedBalance_inverseSelectionCoeff {L : ℕ} (hL : 0 < L)
    {theta : V → V → ℝ} {eta : Fin L → V → ℝ}
    (htheta : ∀ u v, u ≠ v → 0 < theta u v)
    (heta_pos : ∀ j u, 0 < eta j u)
    (heta_sum : ∀ j, ∑ u : V, eta j u = 1) (j : Fin L) :
    IsScaledBoundaryDetailedBalance
      (locusMutationRate theta L) (inverseSelectionCoeff theta eta j) (eta j) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  refine ⟨fun u ↦ (heta_pos j u).le, heta_sum j, fun u v huv ↦ ?_⟩
  have hanti : inverseSelectionCoeff theta eta j v u = -inverseSelectionCoeff theta eta j u v :=
    isAntisymmetricSelection_inverseSelectionCoeff htheta heta_pos j v u
  rw [hanti, scaledFixationFactor_neg]
  have hg : inverseSelectionCoeff theta eta j u v =
      (1 / 2) * Real.log (eta j v * theta v u / (eta j u * theta u v)) := by
    simp [inverseSelectionCoeff, huv]
  have hpos1 : 0 < eta j u * theta u v := mul_pos (heta_pos j u) (htheta u v huv)
  have hpos2 : 0 < eta j v * theta v u := mul_pos (heta_pos j v) (htheta v u (Ne.symm huv))
  have h2g : -(2 * inverseSelectionCoeff theta eta j u v) =
      Real.log (eta j u * theta u v / (eta j v * theta v u)) := by
    rw [hg, Real.log_div hpos2.ne' hpos1.ne', Real.log_div hpos1.ne' hpos2.ne']; ring
  have hexp : Real.exp (-(2 * inverseSelectionCoeff theta eta j u v)) =
      (eta j u * theta u v) / (eta j v * theta v u) := by
    rw [h2g, Real.exp_log (div_pos hpos1 hpos2)]
  rw [locusMutationRate_def, locusMutationRate_def]
  have hw := scaledFixationFactor_ne_zero (inverseSelectionCoeff theta eta j u v)
  field_simp [hLpos.ne', hw]
  rw [hexp]
  field_simp [(heta_pos j v).ne', (htheta v u (Ne.symm huv)).ne']

/-- Reference uniform monomorphic distribution (`eq:relationship_mutation_selection`, line 1117):
setting $\gamma_{uv}^j = \frac{1}{2} \ln(\theta_{vu} / \theta_{uv})$ yields uniform boundary
probabilities $\eta_u^j = 1 / |\mathcal{V}|$. -/
theorem inverseSelectionCoeff_uniform_eq [Nonempty V] {L : ℕ}
    (theta : V → V → ℝ) (j : Fin L) {u v : V} (huv : u ≠ v) :
    inverseSelectionCoeff theta (fun _ _ ↦ (1 : ℝ) / (Fintype.card V : ℝ)) j u v =
      (1 / 2) * Real.log (theta v u / theta u v) := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  simp only [inverseSelectionCoeff, huv, ↓reduceIte]
  congr 1
  field_simp [hcard.ne']

end MutationSelectionBias

section StopCodonExample

/-- Sequence-wide mutation matrix on the three stop codons `Fin 3` (`0 = TAG`, `1 = TAA`,
`2 = TGA`) with single-nucleotide edges `TAG ↔ TAA` (`r01`, `r10`) and `TAA ↔ TGA` (`r12`, `r21`),
and no direct `TAG ↔ TGA` edge (`fig:stopcodons`, `manuscript.tex` lines 1120–1128). -/
def stopCodonMutation (r10 r12 r01 r21 : ℝ) (u v : Fin 3) : ℝ :=
  match u.1, v.1 with
  | 0, 1 => r01
  | 1, 0 => r10
  | 1, 2 => r12
  | 2, 1 => r21
  | _, _ => 0

/-- Equal positive edge rates across all four directed stop-codon transitions do not yield
homogeneous mutation, since `TAA` (`1`) has degree 2 (`2 * r`) while `TAG` (`0`) and `TGA` (`2`)
have degree 1 (`r`). -/
theorem stopCodonMutation_equal_not_homogeneous {r : ℝ} (thetaVal : ℝ) (hr : r ≠ 0) :
    ¬ IsHomogeneousMutation (stopCodonMutation r r r r) thetaVal := by
  intro hhom
  have h0 : r = thetaVal := by
    simpa [totalLocusMutationRate_def, Fin.sum_univ_three, stopCodonMutation] using hhom 0
  have h1 : r + r = thetaVal := by
    simpa [totalLocusMutationRate_def, Fin.sum_univ_three, stopCodonMutation] using hhom 1
  exact hr (by linarith)

/-- Exact characterization of homogeneous mutation on the three-stop-codon graph
(`manuscript.tex` line 1121):
$\theta_{\mathrm{TAG}\to\mathrm{TAA}} = \theta_{\mathrm{TAA}\to\mathrm{TAG}} +
\theta_{\mathrm{TAA}\to\mathrm{TGA}} = \theta_{\mathrm{TGA}\to\mathrm{TAA}}$. -/
theorem stopCodonMutation_homogeneous_iff (r10 r12 r01 r21 thetaVal : ℝ) :
    IsHomogeneousMutation (stopCodonMutation r10 r12 r01 r21) thetaVal ↔
      r01 = thetaVal ∧ r21 = thetaVal ∧ r10 + r12 = thetaVal := by
  constructor
  · intro hhom
    refine ⟨?_, ?_, ?_⟩
    · simpa [totalLocusMutationRate_def, Fin.sum_univ_three, stopCodonMutation] using hhom 0
    · simpa [totalLocusMutationRate_def, Fin.sum_univ_three, stopCodonMutation] using hhom 2
    · simpa [totalLocusMutationRate_def, Fin.sum_univ_three, stopCodonMutation] using hhom 1
  · rintro ⟨h01, h21, h1⟩ u
    fin_cases u <;>
      simp [totalLocusMutationRate_def, Fin.sum_univ_three, stopCodonMutation, h01, h21, h1]

/-- Canonical neutral reversible homogeneous witness on the three-stop-codon graph with
`r10 = r12 = thetaVal / 2`, `r01 = r21 = thetaVal`, and stationary boundary distribution
`eta = (1/4, 1/2, 1/4)`. -/
theorem stopCodonMutation_canonical_witness {thetaVal : ℝ} (htheta : 0 < thetaVal)
    {L : ℕ} (hL : 0 < L) :
    let lam := locusMutationRate
      (stopCodonMutation (thetaVal / 2) (thetaVal / 2) thetaVal thetaVal) L
    let eta : Fin 3 → ℝ := fun u ↦ if u = 1 then 1 / 2 else 1 / 4
    IsIrreducibleReversibleMutation lam ∧
      IsHomogeneousMutation
        (stopCodonMutation (thetaVal / 2) (thetaVal / 2) thetaVal thetaVal) thetaVal ∧
      IsScaledBoundaryDetailedBalance lam (fun _ _ ↦ 0) eta := by
  intro lam eta
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h01 : 0 < lam 0 1 := div_pos htheta hLpos
  have h10 : 0 < lam 1 0 := div_pos (half_pos htheta) hLpos
  have h12 : 0 < lam 1 2 := div_pos (half_pos htheta) hLpos
  have h21 : 0 < lam 2 1 := div_pos htheta hLpos
  refine ⟨?_, ?_, ?_⟩
  · refine
      { diag_zero := fun u ↦ by
          fin_cases u <;> simp [lam, locusMutationRate_def, stopCodonMutation]
        nonneg := fun u v ↦ by
          fin_cases u <;> fin_cases v <;>
            simp only [lam, locusMutationRate_def, stopCodonMutation, Fin.zero_eta, Fin.mk_one,
              Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;> positivity
        essential := fun u ↦ by
          fin_cases u
          · have h0 : totalMutationRate lam ⟨0, by decide⟩ = thetaVal / (L : ℝ) := by
              simp [lam, totalMutationRate_def, Fin.sum_univ_three, locusMutationRate_def,
                stopCodonMutation]
            rw [h0]; exact h01
          · have h1 : totalMutationRate lam ⟨1, by decide⟩ =
                thetaVal / 2 / (L : ℝ) + thetaVal / 2 / (L : ℝ) := by
              simp [lam, totalMutationRate_def, Fin.sum_univ_three, locusMutationRate_def,
                stopCodonMutation]
            rw [h1]; exact add_pos h10 h12
          · have h2 : totalMutationRate lam ⟨2, by decide⟩ = thetaVal / (L : ℝ) := by
              simp [lam, totalMutationRate_def, Fin.sum_univ_three, locusMutationRate_def,
                stopCodonMutation]
            rw [h2]; exact h21
        reversible := fun u v huv ↦ by
          fin_cases u <;> fin_cases v <;>
            dsimp only [lam, locusMutationRate_def, stopCodonMutation] at huv ⊢
          · exact absurd rfl huv
          · exact ⟨fun _ ↦ h10, fun _ ↦ h01⟩
          · exact Iff.rfl
          · exact ⟨fun _ ↦ h01, fun _ ↦ h10⟩
          · exact absurd rfl huv
          · exact ⟨fun _ ↦ h21, fun _ ↦ h12⟩
          · exact Iff.rfl
          · exact ⟨fun _ ↦ h12, fun _ ↦ h21⟩
          · exact absurd rfl huv
        irreducible := fun u v ↦ by
          fin_cases u <;> fin_cases v <;> dsimp only
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨by decide, h01⟩
          · exact Relation.ReflTransGen.trans (b := 1)
              (Relation.ReflTransGen.single ⟨by decide, h01⟩)
              (Relation.ReflTransGen.single ⟨by decide, h12⟩)
          · exact Relation.ReflTransGen.single ⟨by decide, h10⟩
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨by decide, h12⟩
          · exact Relation.ReflTransGen.trans (b := 1)
              (Relation.ReflTransGen.single ⟨by decide, h21⟩)
              (Relation.ReflTransGen.single ⟨by decide, h10⟩)
          · exact Relation.ReflTransGen.single ⟨by decide, h21⟩
          · exact Relation.ReflTransGen.refl }
  · exact (stopCodonMutation_homogeneous_iff _ _ _ _ _).mpr ⟨rfl, rfl, add_halves thetaVal⟩
  · refine ⟨fun u ↦ by fin_cases u <;> norm_num [eta],
      by simp [Fin.sum_univ_three, eta]; norm_num,
      fun u v huv ↦ by
        simp only [scaledFixationFactor_zero, mul_one]
        fin_cases u <;> fin_cases v <;>
          dsimp only [eta, lam, locusMutationRate_def, stopCodonMutation] at huv ⊢ <;>
          norm_num <;> ring⟩

end StopCodonExample

section TwoTypeModel

/-- Mutation rate matrix on two allelic types `Bool` (`false` = $u$, `true` = $v$) with rates
$\theta_{uv} = \theta_u$ and $\theta_{vu} = \theta_v$ (Section 5.1, line 1143). -/
def twoTypeMutation (thetaU thetaV : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, true => thetaU
  | true, false => thetaV
  | _, _ => 0

/-- Selection matrix on two allelic types `Bool` with $\gamma_{uv}^j = \gamma^j$ and
$\gamma_{vu}^j = -\gamma^j$ (Section 5.1, line 1143). -/
def twoTypeSelection {L : ℕ} (g : Fin L → ℝ) (j : Fin L) (a b : Bool) : ℝ :=
  match a, b with
  | false, true => g j
  | true, false => -g j
  | _, _ => 0

/-- Explicit stationary boundary probabilities $(\eta_u, \eta_v) = \left(
\frac{\theta_v}{\theta_v + \theta_u e^{2\gamma}},
\frac{\theta_u e^{2\gamma}}{\theta_v + \theta_u e^{2\gamma}} \right)$ for the two-type model
(`eq:eta_two_types`). -/
noncomputable def twoTypeBoundaryProb (thetaU thetaV g : ℝ) (b : Bool) : ℝ :=
  match b with
  | false => thetaV / (thetaV + thetaU * Real.exp (2 * g))
  | true => (thetaU * Real.exp (2 * g)) / (thetaV + thetaU * Real.exp (2 * g))

theorem isAntisymmetricSelection_twoTypeSelection {L : ℕ} (g : Fin L → ℝ) (j : Fin L) :
    IsAntisymmetricSelection (twoTypeSelection g j) := by
  intro a b
  cases a <;> cases b <;> simp [twoTypeSelection]

theorem isScaledBoundaryDetailedBalance_twoTypeBoundaryProb {L : ℕ} (hL : 0 < L)
    {thetaU thetaV : ℝ} (hU : 0 < thetaU) (hV : 0 < thetaV) (g : Fin L → ℝ) (j : Fin L) :
    IsScaledBoundaryDetailedBalance
      (locusMutationRate (twoTypeMutation thetaU thetaV) L)
      (twoTypeSelection g j)
      (fun b ↦ twoTypeBoundaryProb thetaU thetaV (g j) b) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hden : 0 < thetaV + thetaU * Real.exp (2 * g j) :=
    add_pos hV (mul_pos hU (Real.exp_pos _))
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b <;> simp only [twoTypeBoundaryProb]
    · exact div_nonneg hV.le hden.le
    · exact div_nonneg (mul_nonneg hU.le (Real.exp_pos _).le) hden.le
  · simp [twoTypeBoundaryProb]
    field_simp [hden.ne']; ring
  · intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [twoTypeMutation, twoTypeSelection, twoTypeBoundaryProb, locusMutationRate_def,
        scaledFixationFactor_neg]
      have hneg : -2 * g j = -(2 * g j) := by ring
      have hw := scaledFixationFactor_ne_zero (g j)
      rw [hneg, Real.exp_neg]
      field_simp [hLpos.ne', hden.ne', hw, Real.exp_ne_zero]
    · simp only [twoTypeMutation, twoTypeSelection, twoTypeBoundaryProb, locusMutationRate_def,
        scaledFixationFactor_neg]
      have hneg : -2 * g j = -(2 * g j) := by ring
      have hw := scaledFixationFactor_ne_zero (g j)
      rw [hneg, Real.exp_neg]
      field_simp [hLpos.ne', hden.ne', hw, Real.exp_ne_zero]
    · exact absurd rfl hab

/-- Boundary ratio identity $\eta_u / \eta_v = (\theta_v / \theta_u) e^{-2\gamma}$ in the
two-type model (Section 5.1, line 1151). -/
theorem twoTypeBoundaryRatio_eq {thetaU thetaV : ℝ} (hU : 0 < thetaU) (hV : 0 < thetaV) (g : ℝ) :
    twoTypeBoundaryProb thetaU thetaV g false / twoTypeBoundaryProb thetaU thetaV g true =
      (thetaV / thetaU) * Real.exp (-2 * g) := by
  have hden : 0 < thetaV + thetaU * Real.exp (2 * g) :=
    add_pos hV (mul_pos hU (Real.exp_pos _))
  simp only [twoTypeBoundaryProb]
  have hneg : -2 * g = -(2 * g) := by ring
  rw [hneg, Real.exp_neg]
  field_simp [hden.ne', hU.ne', Real.exp_ne_zero]

/-- Two-type boundary ratio trichotomy around the neutral-balance threshold
$\gamma = \frac{1}{2} \ln(\theta_v / \theta_u)$ (Section 5.1, lines 1150–1156). -/
theorem twoTypeBoundaryRatio_trichotomy {thetaU thetaV : ℝ}
    (hU : 0 < thetaU) (hV : 0 < thetaV) (g : ℝ) :
    (1 < twoTypeBoundaryProb thetaU thetaV g false / twoTypeBoundaryProb thetaU thetaV g true ↔
        g < (1 / 2) * Real.log (thetaV / thetaU)) ∧
      (twoTypeBoundaryProb thetaU thetaV g false / twoTypeBoundaryProb thetaU thetaV g true = 1 ↔
        g = (1 / 2) * Real.log (thetaV / thetaU)) ∧
      (twoTypeBoundaryProb thetaU thetaV g false / twoTypeBoundaryProb thetaU thetaV g true < 1 ↔
        (1 / 2) * Real.log (thetaV / thetaU) < g) := by
  rw [twoTypeBoundaryRatio_eq hU hV g]
  have hdiv_pos : 0 < thetaV / thetaU := div_pos hV hU
  have hneg : -2 * g = -(2 * g) := by ring
  have hexp_eq : (thetaV / thetaU) * Real.exp (-2 * g) =
      Real.exp (Real.log (thetaV / thetaU) - 2 * g) := by
    rw [Real.exp_sub, Real.exp_log hdiv_pos, div_eq_mul_inv, hneg, Real.exp_neg, ← div_eq_mul_inv]
  rw [hexp_eq, Real.one_lt_exp_iff, Real.exp_eq_one_iff, Real.exp_lt_one_iff]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- Explicit formulas for $\widehat{\theta}$ and $\widehat{\theta}_{\mathrm{eff}}$ in the
two-type model (Section 5.1, lines 1160–1167). -/
theorem twoType_mutationRates_eq {L : ℕ} (thetaU thetaV : ℝ) (g : Fin L → ℝ) (N : ℝ) :
    let eta : Fin L → Bool → ℝ := fun j b ↦ twoTypeBoundaryProb thetaU thetaV (g j) b
    avgBoundaryMutationRate (twoTypeMutation thetaU thetaV) eta =
      (1 / (L : ℝ)) * ∑ j : Fin L,
        (thetaU * thetaV * (1 + Real.exp (2 * g j))) /
          (thetaV + thetaU * Real.exp (2 * g j)) ∧
    effectiveMutationRate (twoTypeMutation thetaU thetaV) (twoTypeSelection g) eta N =
      (1 / (L : ℝ)) * ∑ j : Fin L,
        (1 / siteApproxNorm (twoTypeMutation thetaU thetaV) (twoTypeSelection g) eta N j) *
          ((thetaU * thetaV * (1 + Real.exp (2 * g j))) /
            (thetaV + thetaU * Real.exp (2 * g j))) := by
  intro eta
  have hsite : ∀ j : Fin L,
      siteBoundaryMutationRate (twoTypeMutation thetaU thetaV) eta j =
        (thetaU * thetaV * (1 + Real.exp (2 * g j))) /
          (thetaV + thetaU * Real.exp (2 * g j)) := by
    intro j
    simp [siteBoundaryMutationRate_def, totalLocusMutationRate_def, eta,
      twoTypeBoundaryProb, twoTypeMutation]
    ring
  refine ⟨?_, ?_⟩
  · rw [avgBoundaryMutationRate_def]
    simp_rw [hsite]
  · rw [effectiveMutationRate_eq_avg]
    simp_rw [hsite]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Closed-form effective mutation rate $\widehat{\theta}_{\mathrm{eff}}$ in the two-type model
under constant selection $\gamma^j = \gamma$ across $L$ loci (Section 5.1, lines 1160–1163,
1210–1212). -/
theorem twoType_effectiveMutationRate_const_eq {L : ℕ} (hL : 0 < L)
    (thetaU thetaV g N : ℝ) :
    let eta : Fin L → Bool → ℝ := fun _ b ↦ twoTypeBoundaryProb thetaU thetaV g b
    let OmegaN := siteApproxNorm (twoTypeMutation thetaU thetaV) (twoTypeSelection fun _ ↦ g) eta N
      ⟨0, hL⟩
    effectiveMutationRate (twoTypeMutation thetaU thetaV) (twoTypeSelection fun _ ↦ g) eta N =
      (1 / OmegaN) *
        ((thetaU * thetaV * (1 + Real.exp (2 * g))) /
          (thetaV + thetaU * Real.exp (2 * g))) := by
  intro eta OmegaN
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have heff := (twoType_mutationRates_eq (L := L) thetaU thetaV (fun _ ↦ g) N).2
  have hsite_eq : ∀ j : Fin L,
      siteApproxNorm (twoTypeMutation thetaU thetaV) (twoTypeSelection fun _ ↦ g) eta N j =
        OmegaN := fun _ ↦ rfl
  dsimp only [eta] at hsite_eq
  rw [heff]
  simp_rw [hsite_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLpos.ne']

/-- Ratio $\widehat{\theta} / \widehat{\theta}^{\,0} =
\frac{(\theta_u + \theta_v)(1 + e^{-2\gamma})}{2(\theta_u + \theta_v e^{-2\gamma})}$ comparing
selective and neutral boundary mutation rates for constant selection $\gamma^j = \gamma$
(Section 5.1, lines 1185–1192). -/
theorem twoType_bias_ratio_eq {L : ℕ} (hL : 0 < L)
    {thetaU thetaV : ℝ} (hU : 0 < thetaU) (hV : 0 < thetaV) (g : ℝ) :
    let eta : Fin L → Bool → ℝ := fun _ b ↦ twoTypeBoundaryProb thetaU thetaV g b
    let theta0 := (2 * thetaU * thetaV) / (thetaV + thetaU)
    avgBoundaryMutationRate (twoTypeMutation thetaU thetaV) eta / theta0 =
      ((thetaU + thetaV) * (1 + Real.exp (-2 * g))) /
        (2 * (thetaU + thetaV * Real.exp (-2 * g))) := by
  intro eta theta0
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hden : 0 < thetaV + thetaU * Real.exp (2 * g) :=
    add_pos hV (mul_pos hU (Real.exp_pos _))
  have hden2 : 0 < thetaU + thetaV * Real.exp (-2 * g) :=
    add_pos hU (mul_pos hV (Real.exp_pos _))
  have havg := (twoType_mutationRates_eq (L := L) thetaU thetaV (fun _ ↦ g) 2).1
  dsimp only [eta] at havg ⊢
  rw [havg]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, theta0]
  have hneg : -2 * g = -(2 * g) := by ring
  rw [hneg, Real.exp_neg]
  field_simp [hLpos.ne', hden.ne', hden2.ne', hU.ne', hV.ne', Real.exp_ne_zero]
  ring

/-- Opposing versus reinforcing mutation and fixation bias trichotomy in the two-type model
(Section 5.1, lines 1187–1193):
- $\widehat{\theta} > \widehat{\theta}^{\,0}$ iff mutation bias and fixation bias oppose each other;
- $\widehat{\theta} = \widehat{\theta}^{\,0}$ iff $\gamma = 0$ or $\theta_u = \theta_v$;
- $\widehat{\theta} < \widehat{\theta}^{\,0}$ iff mutation bias and fixation bias reinforce each
  other. -/
theorem twoType_bias_ratio_trichotomy {L : ℕ} (hL : 0 < L)
    {thetaU thetaV : ℝ} (hU : 0 < thetaU) (hV : 0 < thetaV) (g : ℝ) :
    let eta : Fin L → Bool → ℝ := fun _ b ↦ twoTypeBoundaryProb thetaU thetaV g b
    let theta0 := (2 * thetaU * thetaV) / (thetaV + thetaU)
    (1 < avgBoundaryMutationRate (twoTypeMutation thetaU thetaV) eta / theta0 ↔
        (thetaV < thetaU ∧ g < 0) ∨ (thetaU < thetaV ∧ 0 < g)) ∧
      (avgBoundaryMutationRate (twoTypeMutation thetaU thetaV) eta / theta0 = 1 ↔
        g = 0 ∨ thetaU = thetaV) ∧
      (avgBoundaryMutationRate (twoTypeMutation thetaU thetaV) eta / theta0 < 1 ↔
        (thetaU < thetaV ∧ g < 0) ∨ (thetaV < thetaU ∧ 0 < g)) := by
  intro eta theta0
  dsimp only [eta, theta0]
  rw [twoType_bias_ratio_eq hL hU hV g]
  have hden : 0 < 2 * (thetaU + thetaV * Real.exp (-2 * g)) :=
    mul_pos zero_lt_two (add_pos hU (mul_pos hV (Real.exp_pos _)))
  have hdiff :
      (thetaU + thetaV) * (1 + Real.exp (-2 * g)) - 2 * (thetaU + thetaV * Real.exp (-2 * g)) =
      (thetaU - thetaV) * (Real.exp (-2 * g) - 1) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [one_lt_div hden, ← sub_pos, hdiff, mul_pos_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨by linarith, by linarith [Real.one_lt_exp_iff.mp (by linarith)]⟩
      · right; exact ⟨by linarith, by linarith [Real.exp_lt_one_iff.mp (by linarith)]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨by linarith, by linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < -2 * g)]⟩
      · right; exact ⟨by linarith, by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * g < 0)]⟩
  · rw [div_eq_one_iff_eq hden.ne', ← sub_eq_zero, hdiff, mul_eq_zero]
    constructor
    · rintro (h1 | h2)
      · right; linarith
      · left
        have hexp0 : Real.exp (-2 * g) = Real.exp 0 := by linarith [Real.exp_zero]
        linarith [Real.exp_injective hexp0]
    · rintro (rfl | rfl)
      · right; simp
      · left; simp
  · rw [div_lt_one hden, ← sub_neg, hdiff, mul_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨by linarith, by linarith [Real.exp_lt_one_iff.mp (by linarith)]⟩
      · left; exact ⟨by linarith, by linarith [Real.one_lt_exp_iff.mp (by linarith)]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨by linarith, by linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < -2 * g)]⟩
      · left; exact ⟨by linarith, by linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * g < 0)]⟩

/-- Closed-form two-type genetic diversity under equal selection $\gamma^j = \gamma$ across $L$
loci (Section 5.1, lines 1206–1213):
$$\pi^{\mathrm{asymp}} = \frac{1}{L \Omega_N}
\frac{4\theta_u \theta_v}{\theta_v + \theta_u e^{2\gamma}}
\cdot \left(\begin{cases} 1 & \gamma = 0 \\ \frac{e^{2\gamma} - 1}{2\gamma} & \gamma \ne 0
\end{cases}\right).$$ -/
theorem twoType_asymptoticGeneticDiversity_eq {L : ℕ} (hL : 0 < L)
    {thetaU thetaV : ℝ} (hU : 0 < thetaU) (hV : 0 < thetaV) (g N : ℝ) :
    let eta : Fin L → Bool → ℝ := fun _ b ↦ twoTypeBoundaryProb thetaU thetaV g b
    let OmegaN := siteApproxNorm (twoTypeMutation thetaU thetaV) (twoTypeSelection fun _ ↦ g) eta N
      ⟨0, hL⟩
    asymptoticGeneticDiversity (twoTypeMutation thetaU thetaV) (twoTypeSelection fun _ ↦ g) eta N =
      (1 / ((L : ℝ) * OmegaN)) *
        ((4 * thetaU * thetaV) / (thetaV + thetaU * Real.exp (2 * g))) *
        (if g = 0 then 1 else (Real.exp (2 * g) - 1) / (2 * g)) := by
  intro eta OmegaN
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hden : 0 < thetaV + thetaU * Real.exp (2 * g) :=
    add_pos hV (mul_pos hU (Real.exp_pos _))
  have hanti : ∀ j : Fin L, IsAntisymmetricSelection (twoTypeSelection (fun _ ↦ g) j) :=
    fun j ↦ isAntisymmetricSelection_twoTypeSelection (fun _ ↦ g) j
  have hdb : ∀ j : Fin L, IsScaledBoundaryDetailedBalance
      (locusMutationRate (twoTypeMutation thetaU thetaV) L)
      (twoTypeSelection (fun _ ↦ g) j) (eta j) :=
    fun j ↦ isScaledBoundaryDetailedBalance_twoTypeBoundaryProb hL hU hV (fun _ ↦ g) j
  rw [asymptoticGeneticDiversity_eq_sum hL hanti hdb N]
  have hsite_eq : ∀ j : Fin L,
      siteApproxNorm (twoTypeMutation thetaU thetaV) (twoTypeSelection fun _ ↦ g) eta N j =
        OmegaN := fun _ ↦ rfl
  simp_rw [hsite_eq]
  have hbool_sum : ∀ F : Bool → Bool → ℝ,
      (∑ u : Bool, ∑ v ∈ Finset.univ.erase u, F u v) = F false true + F true false := by
    intro F
    simp; ring
  rw [hbool_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    twoTypeMutation, twoTypeSelection, eta, twoTypeBoundaryProb]
  by_cases hg : g = 0
  · subst hg
    simp only [mul_zero, Real.exp_zero, mul_one, neg_zero, scaledFixationFactor_zero,
      ↓reduceIte]
    field_simp [hLpos.ne', hden.ne']; ring
  · have hng : -g ≠ 0 := neg_ne_zero.mpr hg
    have h2g : 2 * g ≠ 0 := mul_ne_zero two_ne_zero hg
    simp only [hg, ↓reduceIte]
    rw [scaledFixationFactor_of_ne_zero hg, scaledFixationFactor_of_ne_zero hng]
    have hneg : -2 * g = -(2 * g) := by ring
    have hneg2 : -2 * -g = 2 * g := by ring
    rw [hneg, hneg2, Real.exp_neg]
    have hden1 : 1 - (Real.exp (2 * g))⁻¹ ≠ 0 := by
      intro heq
      have hexp : Real.exp (2 * g) = Real.exp 0 := by
        have h1 : (Real.exp (2 * g))⁻¹ = 1 := by linarith
        simpa [Real.exp_zero] using inv_eq_one.mp h1
      exact hg (by linarith [Real.exp_injective hexp])
    have hden2 : 1 - Real.exp (2 * g) ≠ 0 := by
      intro heq
      have hexp : Real.exp (2 * g) = Real.exp 0 := by linarith [Real.exp_zero]
      exact hg (by linarith [Real.exp_injective hexp])
    field_simp [hLpos.ne', hden.ne', hden1, hden2, h2g, hg, Real.exp_ne_zero]
    ring

private lemma exp_sub_one_div_le_half_one_add_exp_of_pos {x : ℝ} (hx : 0 < x) :
    (Real.exp x - 1) / x ≤ (1 + Real.exp x) / 2 := by
  have h1 : MonotoneOn (fun t : ℝ ↦ (t - 1) * Real.exp t + 1) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_id.sub continuous_const).mul Real.continuous_exp).add
        continuous_const |>.continuousOn
    · exact (((differentiable_id.sub_const 1).mul Real.differentiable_exp).add_const 1
        ).differentiableOn
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (s - 1) * Real.exp s + 1) (t * Real.exp t) t := by
        convert (((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1 using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg ht.le (Real.exp_pos t).le
  have h2 : MonotoneOn (fun t : ℝ ↦ (t - 2) * Real.exp t + t + 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_id.sub continuous_const).mul Real.continuous_exp).add
        continuous_id).add continuous_const |>.continuousOn
    · exact ((((differentiable_id.sub_const 2).mul Real.differentiable_exp).add
        differentiable_id).add_const 2).differentiableOn
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (s - 2) * Real.exp s + s + 2)
          ((t - 1) * Real.exp t + 1) t := by
        convert ((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
          (hasDerivAt_id' t)).add_const 2 using 1
        ring
      rw [hd.deriv]
      have h0 := h1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
      simpa using h0
  have hfx := h2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le
  simp only [zero_sub, Real.exp_zero, mul_one, add_zero] at hfx
  rw [div_le_div_iff₀ hx zero_lt_two]
  linarith

private lemma exp_sub_one_div_le_half_one_add_exp {x : ℝ} (hx : x ≠ 0) :
    (Real.exp x - 1) / x ≤ (1 + Real.exp x) / 2 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hy : 0 < -x := neg_pos.mpr hlt
    have hpos := exp_sub_one_div_le_half_one_add_exp_of_pos hy
    have hdiv := div_le_div_of_nonneg_right hpos (Real.exp_pos (-x)).le
    have hneg : x = -(-x) := (neg_neg x).symm
    have hlhs : ((Real.exp (-x) - 1) / (-x)) / Real.exp (-x) = (Real.exp x - 1) / x := by
      rw [hneg, Real.exp_neg]
      field_simp [hy.ne', Real.exp_ne_zero]
      ring
    have hrhs : ((1 + Real.exp (-x)) / 2) / Real.exp (-x) = (1 + Real.exp x) / 2 := by
      rw [hneg, Real.exp_neg]
      field_simp [Real.exp_ne_zero]
      ring
    rwa [hlhs, hrhs] at hdiv
  · exact exp_sub_one_div_le_half_one_add_exp_of_pos hgt

/-- Two-type asymptotic genetic diversity upper bound $\pi^{\mathrm{asymp}} \le
2 \widehat{\theta}_{\mathrm{eff}} / L$ under equal selection $\gamma^j = \gamma$ across $L$ loci
(Section 5.1, line 1210). -/
theorem twoType_asymptoticGeneticDiversity_le {L : ℕ} (hL : 0 < L)
    {thetaU thetaV : ℝ} (hU : 0 < thetaU) (hV : 0 < thetaV) (g N : ℝ) :
    let eta : Fin L → Bool → ℝ := fun _ b ↦ twoTypeBoundaryProb thetaU thetaV g b
    let OmegaN := siteApproxNorm (twoTypeMutation thetaU thetaV) (twoTypeSelection fun _ ↦ g) eta N
      ⟨0, hL⟩
    0 < OmegaN →
      asymptoticGeneticDiversity (twoTypeMutation thetaU thetaV)
        (twoTypeSelection fun _ ↦ g) eta N ≤
        2 * effectiveMutationRate (twoTypeMutation thetaU thetaV)
          (twoTypeSelection fun _ ↦ g) eta N /
          (L : ℝ) := by
  intro eta OmegaN hOmega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hden : 0 < thetaV + thetaU * Real.exp (2 * g) :=
    add_pos hV (mul_pos hU (Real.exp_pos _))
  rw [twoType_asymptoticGeneticDiversity_eq hL hU hV g N,
    twoType_effectiveMutationRate_const_eq hL thetaU thetaV g N]
  have hrhs_eq :
      2 * ((1 / OmegaN) *
        ((thetaU * thetaV * (1 + Real.exp (2 * g))) /
          (thetaV + thetaU * Real.exp (2 * g)))) / (L : ℝ) =
      (1 / ((L : ℝ) * OmegaN)) *
        ((4 * thetaU * thetaV) / (thetaV + thetaU * Real.exp (2 * g))) *
        ((1 + Real.exp (2 * g)) / 2) := by
    field_simp [hLpos.ne', hOmega.ne', hden.ne']
    ring
  rw [hrhs_eq]
  have hcoeff_nn : 0 ≤ (1 / ((L : ℝ) * OmegaN)) *
      ((4 * thetaU * thetaV) / (thetaV + thetaU * Real.exp (2 * g))) := by
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
  by_cases hg : g = 0
  · subst hg
    simp
  · simp only [hg, ↓reduceIte]
    exact exp_sub_one_div_le_half_one_add_exp (mul_ne_zero two_ne_zero hg)

end TwoTypeModel

end Papers.arxiv_2302_07542
