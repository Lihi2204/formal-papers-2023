module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v1), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.IwahoriOrbitClassification
public import PaperLib.NumberTheory.LocalField.IwahoriOrbitMeasure
public import PaperLib.NumberTheory.LocalField.IwahoriOrbitDensity
public import PaperLib.NumberTheory.LocalField.IwahoriGaussIntegral

/-!
# Section 3.1 Recall: Iwahori Orbit Classification, Integration, Density, and Gauss Sums

This module recalls the four Hironaka–Sato theorems from Section 3.1 (`\label{SH1}`–`\label{SH4}`,
`main.tex`, lines 550–664) inside
`namespace Papers.arxiv_2302_04429`, instantiating the corresponding theorems proved under
standard Lean axioms in `PaperLib.NumberTheory.LocalField.*`:

- **Theorem 3.1a / Hironaka–Sato Theorem 2.1 (`\label{SH1}`, `main.tex:568-578`)**:
  `satoHironaka_orbit_classification`, `satoHironaka_orbit_partition`.
- **Theorem 3.1b / Hironaka–Sato Proposition 1.2 (`\label{SH2}`, `main.tex:591-596`)**:
  `satoHironaka_orbit_integral`.
- **Theorem 3.1c / Hironaka–Sato Theorem 2.2 (`\label{SH3}`, `main.tex:612-629`)**:
  `satoHironaka_local_density`, `satoHironaka_local_density_level`.
- **Theorem 3.1d / Hironaka–Sato Proposition 3.3 (`\label{SH4}`, `main.tex:639-664`)**:
  `satoHironaka_gauss_integral_vanishing`, `satoHironaka_gauss_integral`.
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField Matrix MeasureTheory TauCeti
open scoped ValuativeRel

/-- The Iwahori subgroup $\Gamma_0 \le \mathrm{GL}_n(\mathfrak{o}_F)$ (`main.tex:162, 559-560`). -/
abbrev iwahoriSubgroup := @IsNonarchimedeanLocalField.iwahoriSubgroup

/-- Admissibility predicate for monomial representatives $S_{\sigma, h, \varepsilon}$
(`main.tex:570-572`). -/
abbrev IsIwahoriRepIndex := @IsNonarchimedeanLocalField.IsIwahoriRepIndex

/-- Monomial matrix representative $S_{\sigma, h, \varepsilon}$ (`main.tex:574`). -/
abbrev iwahoriRepMat := @IsNonarchimedeanLocalField.iwahoriRepMat

/-- Bundled symmetric representative $S_{\sigma, h, \varepsilon} \in \mathrm{Sym}_n(F)$
(`main.tex:574`). -/
abbrev iwahoriRepSym := @IsNonarchimedeanLocalField.iwahoriRepSym

/-- Iwahori local stabilizer density $\alpha(\Gamma_0; Y)$ (`main.tex:583-586`). -/
noncomputable abbrev iwahoriLocalDensity := @IsNonarchimedeanLocalField.iwahoriLocalDensity

/-- Iwahori Gauss character sum $\mathscr{G}_{\Gamma_0}(Y, T)$ (`main.tex:634-635`). -/
noncomputable abbrev iwahoriGaussIntegral := @IsNonarchimedeanLocalField.iwahoriGaussIntegral

/-- **Section 3.1 (`\label{SH1}`, Hironaka–Sato Theorem 2.1, `main.tex:568-578`):**
every nondegenerate symmetric matrix $Y \in S_n(F)$ lies in the $\Gamma_0$-congruence orbit
of a unique $\delta$-admissible monomial representative $S_{\sigma, h, \varepsilon}$. -/
theorem satoHironaka_orbit_classification {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {Y : symSubmodule F n} (hY : Y ∈ nondegSymSet F n) :
    ∃! idx : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
        IsIwahoriRepIndex δ p.1 p.2.1 p.2.2},
      Y ∈ iwahoriOrbitSet F n (iwahoriRepSym ϖ idx.2) :=
  IsNonarchimedeanLocalField.existsUnique_iwahoriRepIndex h2u hδ hϖ hY

/-- **Section 3.1 (`\label{SH1}`, Hironaka–Sato Theorem 2.1, `main.tex:568-578`):**
orbit union decomposition of $S_n(F)$ over $\Lambda_n$. -/
theorem satoHironaka_orbit_partition {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (n : ℕ) :
    nondegSymSet F n =
      ⋃ idx : {p : Equiv.Perm (Fin n) × (Fin n → ℤ) × (Fin n → 𝒪[F]ˣ) //
          IsIwahoriRepIndex δ p.1 p.2.1 p.2.2},
        iwahoriOrbitSet F n (iwahoriRepSym ϖ idx.2) :=
  IsNonarchimedeanLocalField.nondegSymSet_eq_iUnion_iwahoriOrbitSet h2u hδ hϖ n

/-- **Section 3.1 (`\label{SH2}`, Hironaka–Sato Proposition 1.2, `main.tex:591-596`):**
$\int_{\Gamma_0 \cdot Y_0} f(Y)\,dY =
\alpha(\Gamma_0; Y_0)^{-1} \int_{\Gamma_0} f(\gamma Y_0 {}^{\mathrm{T}}\gamma)\,d\gamma$. -/
theorem satoHironaka_orbit_integral {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} {Y₀ : symSubmodule F n}
    (hY₀ : Y₀ ∈ nondegSymSet F n) {f : symSubmodule F n → ℂ}
    (hf : ContinuousOn f (iwahoriOrbitSet F n Y₀)) :
    ∫ Y in iwahoriOrbitSet F n Y₀, f Y ∂(symAddHaar F n) =
      ((iwahoriLocalDensity F n Y₀ : ℂ)⁻¹) *
        ∫ γ in iwahoriSet F n, f (symCongr γ Y₀) ∂(matrixAddHaar F n) :=
  IsNonarchimedeanLocalField.setIntegral_iwahoriOrbitSet h2u hY₀ hf

/-- **Section 3.1 (`\label{SH3}`, Hironaka–Sato Theorem 2.2, `main.tex:612-629`):**
explicit local stabilizer density formula for $\alpha(\Gamma_0; S_{\sigma, h, \varepsilon})$. -/
theorem satoHironaka_local_density {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
      (2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
        (Nat.card 𝓀[F] : ℝ) ^ iwahoriDensityExponent σ h :=
  IsNonarchimedeanLocalField.iwahoriLocalDensity_iwahoriRepSym h2u hϖ h_idx

/-- **Section 3.1 (`\label{SH3}`, Hironaka–Sato Theorem 2.2, `main.tex:612-629`):**
level-partition form expressing $c(\sigma, h, \varepsilon)$ via $\tau(\{I_i\})$,
$t(\sigma, \{I_i\})$, $c_2(\sigma)$, and $\sum_{l=0}^r \nu_l n(l)$. -/
theorem satoHironaka_local_density_level {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) :
    iwahoriLocalDensity F n (iwahoriRepSym ϖ h_idx) =
      (2 : ℝ) ^ iwahoriFixedCount σ * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ iwahoriPairCount σ *
        (Nat.card 𝓀[F] : ℝ) ^
          (-((n * (n - 1) / 2 : ℕ) : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ
                (Finset.univ.filter fun j : Fin n ↦ ∃ k < l, j ∈ iwahoriLevelPart h k)).filter
                  fun p : Fin n × Fin n ↦ p.2 < p.1).card : ℤ) +
            (∑ l : Fin (Finset.univ.image h).card,
              ((iwahoriLevelPart h l ×ˢ iwahoriLevelPart h l).filter
                fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.2 < σ p.1).card : ℤ) +
            (iwahoriPairCount σ : ℤ) +
            ∑ l : Fin (Finset.univ.image h).card,
              iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) :=
  IsNonarchimedeanLocalField.iwahoriLocalDensity_iwahoriRepSym_level h2u hϖ h_idx

/-- **Section 3.1 (`\label{SH4}`, Hironaka–Sato Proposition 3.3, part 1, `main.tex:639-648`):**
vanishing of $\mathscr{G}_{\Gamma_0}(S_{\sigma, h, \varepsilon}, T)$ when $h_i < -\beta_i - 1$
($\sigma(i) \le i$) or $h_i < -\beta_i$ ($\sigma(i) > i$). -/
theorem satoHironaka_gauss_integral_vanishing {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (v : Fin n → 𝒪[F]ˣ) (β : Fin n → ℤ)
    (hlt : ∃ i : Fin n, (σ i ≤ i ∧ h i < -β i - 1) ∨ (i < σ i ∧ h i < -β i)) :
    iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε)
      (Matrix.diagonal fun k : Fin n ↦ ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (β k)) = 0 :=
  IsNonarchimedeanLocalField.iwahoriGaussIntegral_eq_zero_of_lt h2u hψ0 hϖ h_idx v β hlt

/-- **Section 3.1 (`\label{SH4}`, Hironaka–Sato Proposition 3.3, part 2, `main.tex:649-664`):**
explicit closed-form product evaluation of $\mathscr{G}_{\Gamma_0}(S_{\sigma, h, \varepsilon}, T)$
in terms of $1 - q^{-1}$, $d(\sigma, h, \beta)$, and $I_\psi, I_\psi^*$. -/
theorem satoHironaka_gauss_integral {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ0 : IsOrderZeroAddChar ψ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (v : Fin n → 𝒪[F]ˣ) (β : Fin n → ℤ)
    (hle : ∀ i : Fin n, (σ i ≤ i → -β i - 1 ≤ h i) ∧ (i < σ i → -β i ≤ h i)) :
    iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h ε)
        (Matrix.diagonal fun k : Fin n ↦ ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (β k)) =
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ (2 * (Finset.univ.filter fun i : Fin n ↦ i < σ i).card) *
        ((Nat.card 𝓀[F] : ℂ) : ℂ) ^
          (-(↑(n * (n - 1) / 2) : ℤ) + iwahoriGaussTwoCycleExp σ h β) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
          (unitQuadGaussIntegral ψ
              (-((ε i : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β i)) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i),
              localQuadGaussIntegral ψ
                (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k))) *
            (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k),
              localQuadGaussIntegral ψ
                (-((ε i : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (h i + β k + 2)))) :=
  IsNonarchimedeanLocalField.iwahoriGaussIntegral_iwahoriRepMat h2u hψ0 hϖ h_idx v β hle

end Papers.arxiv_2302_04429
