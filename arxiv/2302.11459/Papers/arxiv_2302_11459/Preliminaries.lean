/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Johnston, Michael Tait, "Extremal
   values for the spectral radius of the normalized distance Laplacian", arXiv:2302.11459v1,
   https://arxiv.org/abs/2302.11459v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Barbell

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Normalized Distance Laplacian Preliminaries, Variational Bounds, and Complete-Graph Rigidity

This module establishes the asymptotic conventions, transparent recalls from
`PaperLib.Combinatorics.DistanceSpectrum`, harmonic eigenvector calculus, Rayleigh
sum-of-squares identities, variational characterizations, Reinhart eigenvalue bounds, and
complete-graph characterization for the normalized distance Laplacian of a finite simple graph.

## Main declarations

- **Asymptotic `Ω` notation**: `IsBigOmega` (`f =Ω[l] g`), `isBigOmega_def`,
  `isBigOmega_iff_isBigO`, `isBigOmega_iff`, `isBigOmega_iff_pos`,
  `isTheta_iff_isBigO_and_isBigOmega`, `limsup_ennreal_div_lt_top_iff_isBigO`,
  `limsup_ennreal_div_lt_top_iff_isBigOmega`.
- **Canonical distance Laplacian recalls**: `normDistLapMatrix`, `normDistLapEigenvalue`,
  `normDistLapSpectralRadius`, `normDistLapRayleigh`, `normDistLapDualRayleigh`,
  `barbellGraph`, `cliquePathClique`, `maxNormDistLapSpectralRadius`, `IsExtremalNormDistLap`,
  `ReinhartMaxBarbellConjecture`, `tendsto_maxNormDistLapSpectralRadius_atTop`.
- **Harmonic vectors & Section 1**: `harmonicVector`, `harmonicVector_def`,
  `harmonicVector_apply`, `sqrtTransmissionMatrix_mulVec_harmonicVector_apply`,
  `sqrtTransmissionMatrix_mulVec_harmonicVector`, `harmonicVector_ne_zero_iff`,
  `invTransmissionMatrix`, `invTransmissionMatrix_def`, `invTransmissionMatrix_apply_self`,
  `invTransmissionMatrix_apply_of_ne`, `invTransmissionMatrix_mulVec_apply`,
  `invSqrtTransmissionMatrix_mul_invSqrtTransmissionMatrix`,
  `harmonicVector_mulVec_invTransmission_distLap_eq`,
  `one_sub_invTransmission_mul_distance_mulVec_harmonicVector`,
  `harmonicVector_sum_mul_transmission_eq_zero_of_ne_zero`, `reinhart_eigenvalue_two_le`,
  `reinhart_spectralRadius_ge_of_connected`, `reinhart_spectralRadius_ge_of_ne_bot`.
- **Rayleigh & variational Section 2–3**: `rayleighQuotient_eq_normDistLapRayleigh`,
  `normDistLapRayleigh_eq_zero_iff_const`, `normDistLapEigenvalue_two_eq_sInf`,
  `normDistLapEigenvalue_two_isLeast`, `normDistLapSpectralRadius_eq_sSup_orthog_eq_sSup`,
  `normDistLapSpectralRadius_isGreatest_orthog`, `normDistLapSpectralRadius_isGreatest`,
  `spectralRadius_eq_two_sub_dualRayleigh_of_harmonicEigenvector`,
  `spectralRadius_eq_two_sub_dualRayleigh_of_eigenvector`,
  `normDistLapMatrix_mulVec_eq_smul_of_normDistLapRayleigh_eq`,
  `sum_mul_transmission_eq_zero_of_normDistLapRayleigh_eq`,
  `isLeast_dualRayleigh_iff_isGreatest_rayleigh`, `reinhart_complete_iff_eq_top`,
  `eigenvalue_two_and_spectralRadius_eq_iff_eq_top`.

## Source correspondence

Formalizes Sections 1–3 of `paper.tex`:
- Section 1 (`ll. 69–114`): harmonic eigenvectors `y = T^{-1/2} x` (`harmonicVector`),
  `(I - T^{-1} D) y = μ y`, `y ⊥ T 1` (`\ref{Reinhart bounds theorem}`,
  `\ref{Reinhart complete}`, `\ref{conj2}` via `ReinhartMaxBarbellConjecture`, and `O`/`Ω`/`Θ`
  asymptotic notation).
- Section 2 (`\label{sum of squares}`, ll. 117–165):
  unordered-pair sum-of-squares Rayleigh quotient identity, Courant–Fischer variational
  expressions and min/max attainment, automatic orthogonality of maximizers, and dual
  minimization equivalence.
- Section 3 (`ll. 167–224`): characterization `∂_2^L = ∂_n^L = n / (n - 1) ↔ G = K_n`.

## Formalization notes

- Note 1 (unordered-pair `1/2`, `\label{sum of squares}` & `paper.tex` ll. 121–137): literal
  ordered pairs `∑_{i ≠ j}` exceed the Rayleigh quotient by a factor of `2`; under unordered pairs
  `{i, j}` (i.e. `2⁻¹ * ∑ u, ∑ v`), every identity in Sections 2 and 4 holds exactly.
- Standing connectivity domain (`\ref{Reinhart bounds theorem}`, `paper.tex` ll. 92–97): the lower
  bound `n / (n - 1) ≤ ∂_n^L(G)` uses `G.Connected` (or sharp `G ≠ ⊥`), failing at
  `⊥ : SimpleGraph (Fin 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2302_11459

open Filter SimpleGraph

open scoped Matrix InnerProductSpace Topology

/-! ### 1. Asymptotic `Ω` Notation and Limit-Superior Equivalence -/

section BigOmega

variable {α E F : Type*} [Norm E] [Norm F] {l : Filter α} {f : α → E} {g : α → F}

/-- `f =Ω[l] g` asserts that `g =O[l] f`, i.e., `‖f‖` is asymptotically bounded below by a
positive multiple of `‖g‖` along `l`. -/
def IsBigOmega (l : Filter α) (f : α → E) (g : α → F) : Prop :=
  g =O[l] f

@[inherit_doc] scoped notation:100 f " =Ω[" l "] " g:100 => IsBigOmega l f g

theorem isBigOmega_def (l : Filter α) (f : α → E) (g : α → F) :
    (f =Ω[l] g) = (g =O[l] f) := rfl

@[simp, grind =] theorem isBigOmega_iff_isBigO : (f =Ω[l] g) ↔ g =O[l] f := Iff.rfl

theorem isBigOmega_iff : (f =Ω[l] g) ↔ ∃ c : ℝ, ∀ᶠ x in l, ‖g x‖ ≤ c * ‖f x‖ :=
  Asymptotics.isBigO_iff

theorem isBigOmega_iff_pos {E' : Type*} [SeminormedAddCommGroup E'] {f : α → E'} :
    (f =Ω[l] g) ↔ ∃ c > 0, ∀ᶠ x in l, c * ‖g x‖ ≤ ‖f x‖ :=
  Asymptotics.isBigO_iff''

theorem isTheta_iff_isBigO_and_isBigOmega : (f =Θ[l] g) ↔ (f =O[l] g ∧ f =Ω[l] g) := Iff.rfl

/-- Along any filter `l`, an eventually nonnegative ratio `f / g` has `limsup` strictly below
`⊤` in `ℝ≥0∞` iff `f =O[l] g`. -/
theorem limsup_ennreal_div_lt_top_iff_isBigO {f g : α → ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x) (hg : ∀ᶠ x in l, 0 < g x) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (f x / g x)) l < ⊤ ↔ f =O[l] g := by
  constructor
  · intro hlt
    let M : ENNReal := Filter.limsup (fun x ↦ ENNReal.ofReal (f x / g x)) l
    have hlt_real : M < ENNReal.ofReal (M.toReal + 1) := by
      have hM_eq : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hlt.ne
      calc M = ENNReal.ofReal M.toReal := hM_eq.symm
        _ < ENNReal.ofReal (M.toReal + 1) := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
            (lt_add_one _)
    have hev : ∀ᶠ x in l, ENNReal.ofReal (f x / g x) ≤ ENNReal.ofReal (M.toReal + 1) :=
      (Filter.eventually_lt_of_limsup_lt hlt_real).mono fun _ h ↦ h.le
    refine Asymptotics.IsBigO.of_bound (M.toReal + 1) ?_
    filter_upwards [hf, hg, hev] with x hfx hgx hx
    have hdiv : f x / g x ≤ M.toReal + 1 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx
    rw [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx.le]
    exact (div_le_iff₀ hgx).mp hdiv
  · intro ho
    obtain ⟨c, hcpos, hc⟩ := Asymptotics.isBigO_iff'.mp ho
    have hbound : ∀ᶠ x in l, ENNReal.ofReal (f x / g x) ≤ ENNReal.ofReal c := by
      filter_upwards [hf, hg, hc] with x hfx hgx hx
      rw [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx.le] at hx
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hgx).mpr hx)
    have hle : Filter.limsup (fun x ↦ ENNReal.ofReal (f x / g x)) l ≤ ENNReal.ofReal c :=
      Filter.limsup_le_of_le (by isBoundedDefault) hbound
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Dual `limsup` characterization of `f =Ω[l] g` for eventually positive `f` and nonnegative
`g`. -/
theorem limsup_ennreal_div_lt_top_iff_isBigOmega {f g : α → ℝ}
    (hf : ∀ᶠ x in l, 0 < f x) (hg : ∀ᶠ x in l, 0 ≤ g x) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (g x / f x)) l < ⊤ ↔ f =Ω[l] g := by
  simpa only [isBigOmega_iff_isBigO] using limsup_ennreal_div_lt_top_iff_isBigO hg hf

end BigOmega

/-! ### 2. Canonical Distance Laplacian Recalls -/

section CanonicalRecalls

/-- Canonical normalized distance Laplacian matrix `D^{\mathcal{L}}(G)`. -/
noncomputable abbrev normDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℝ :=
  SimpleGraph.normDistLapMatrix G

/-- Canonical `i`-th ascending eigenvalue `∂_i^L(G)` of `G.normDistLapMatrix`. -/
noncomputable abbrev normDistLapEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : ℝ :=
  SimpleGraph.normDistLapEigenvalue G i

/-- Canonical normalized distance Laplacian spectral radius `∂_n^L(G)`. -/
noncomputable abbrev normDistLapSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  SimpleGraph.normDistLapSpectralRadius G

/-- Canonical normalized distance Laplacian Rayleigh quotient `R_L(y)`. -/
noncomputable abbrev normDistLapRayleigh {V : Type*} [Fintype V] (G : SimpleGraph V) (y : V → ℝ) :
    ℝ :=
  SimpleGraph.normDistLapRayleigh G y

/-- Canonical dual normalized distance Laplacian Rayleigh quotient `R_Q(y)`. -/
noncomputable abbrev normDistLapDualRayleigh {V : Type*} [Fintype V] (G : SimpleGraph V)
    (y : V → ℝ) : ℝ :=
  SimpleGraph.normDistLapDualRayleigh G y

/-- Canonical barbell graph `barbellGraph k₁ p k₂`. -/
abbrev barbellGraph (k₁ p k₂ : ℕ) : SimpleGraph (Fin k₁ ⊕ Fin p ⊕ Fin k₂) :=
  SimpleGraph.barbellGraph k₁ p k₂

/-- Canonical clique–path–clique graph `cliquePathClique n₁ n₂ n₃`. -/
abbrev cliquePathClique (n₁ n₂ n₃ : ℕ) :
    SimpleGraph (Fin (n₁ - 1) ⊕ Fin n₂ ⊕ Fin (n₃ - 1)) :=
  SimpleGraph.cliquePathClique n₁ n₂ n₃

/-- Maximum normalized distance Laplacian spectral radius over connected `n`-vertex graphs. -/
noncomputable abbrev maxNormDistLapSpectralRadius (n : ℕ) : ℝ :=
  SimpleGraph.maxNormDistLapSpectralRadius n

/-- Extremality predicate for the normalized distance Laplacian spectral radius. -/
abbrev IsExtremalNormDistLap {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  SimpleGraph.IsExtremalNormDistLap G

/-- Reinhart's barbell conjecture (`\ref{conj2}`). -/
abbrev ReinhartMaxBarbellConjecture : Prop :=
  SimpleGraph.ReinhartMaxBarbellConjecture

/-- First half of Reinhart's second conjecture: `maxNormDistLapSpectralRadius n → 2` as
`n → ∞`. -/
theorem tendsto_maxNormDistLapSpectralRadius_atTop :
    Tendsto SimpleGraph.maxNormDistLapSpectralRadius atTop (𝓝 2) :=
  SimpleGraph.tendsto_maxNormDistLapSpectralRadius_atTop

end CanonicalRecalls

/-! ### 3. Harmonic Vectors, Inverse Transmission Matrix, and Section 1–3 Results -/

section HarmonicVectors

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The harmonic vector `y = T^{-1/2} x` associated to `x : V → ℝ` under the Moore–Penrose
convention at zero-transmission vertices. -/
noncomputable def harmonicVector (G : SimpleGraph V) (x : V → ℝ) : V → ℝ :=
  G.invSqrtTransmissionMatrix *ᵥ x

theorem harmonicVector_def (G : SimpleGraph V) (x : V → ℝ) :
    harmonicVector G x = G.invSqrtTransmissionMatrix *ᵥ x := rfl

@[simp, grind =] theorem harmonicVector_apply (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    harmonicVector G x v = (Real.sqrt (G.transmission v))⁻¹ * x v := by
  rw [harmonicVector_def, invSqrtTransmissionMatrix_mulVec_apply]

theorem sqrtTransmissionMatrix_mulVec_harmonicVector_apply (G : SimpleGraph V) (x : V → ℝ)
    {v : V} (hv : 0 < G.transmission v) :
    (G.sqrtTransmissionMatrix *ᵥ harmonicVector G x) v = x v := by
  rw [sqrtTransmissionMatrix_mulVec_apply, harmonicVector_apply,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hv)).ne']

theorem sqrtTransmissionMatrix_mulVec_harmonicVector [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (x : V → ℝ) :
    G.sqrtTransmissionMatrix *ᵥ harmonicVector G x = x :=
  funext fun v ↦ sqrtTransmissionMatrix_mulVec_harmonicVector_apply G x (hG.transmission_pos v)

theorem harmonicVector_ne_zero_iff [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {x : V → ℝ} : harmonicVector G x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro hy hx; apply hy; simp [hx, harmonicVector_def]
  · intro hx hy; apply hx; rw [← sqrtTransmissionMatrix_mulVec_harmonicVector hG x, hy,
      Matrix.mulVec_zero]

/-- The Moore–Penrose inverse diagonal transmission matrix `T(G)^{-1}`. -/
noncomputable def invTransmissionMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (G.transmission v : ℝ)⁻¹

theorem invTransmissionMatrix_def (G : SimpleGraph V) :
    invTransmissionMatrix G = Matrix.diagonal fun v ↦ (G.transmission v : ℝ)⁻¹ := rfl

@[simp, grind =] theorem invTransmissionMatrix_apply_self (G : SimpleGraph V) (v : V) :
    invTransmissionMatrix G v v = (G.transmission v : ℝ)⁻¹ := by
  simp [invTransmissionMatrix_def]

@[simp, grind =] theorem invTransmissionMatrix_apply_of_ne (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) : invTransmissionMatrix G u v = 0 := by
  simp [invTransmissionMatrix_def, h]

@[simp, grind =] theorem invTransmissionMatrix_mulVec_apply (G : SimpleGraph V) (x : V → ℝ)
    (v : V) : (invTransmissionMatrix G *ᵥ x) v = (G.transmission v : ℝ)⁻¹ * x v := by
  rw [invTransmissionMatrix_def, Matrix.mulVec_diagonal]

theorem invSqrtTransmissionMatrix_mul_invSqrtTransmissionMatrix (G : SimpleGraph V) :
    G.invSqrtTransmissionMatrix * G.invSqrtTransmissionMatrix = invTransmissionMatrix G := by
  rw [invSqrtTransmissionMatrix_def, invTransmissionMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Every eigenvector `x` of `D^{\mathcal{L}}(G)` with eigenvalue `μ` satisfies
`(T^{-1} D^L(G)) (T^{-1/2} x) = μ (T^{-1/2} x)`. -/
theorem harmonicVector_mulVec_invTransmission_distLap_eq {G : SimpleGraph V}
    {x : V → ℝ} {μ : ℝ} (hx : G.normDistLapMatrix *ᵥ x = μ • x) :
    (invTransmissionMatrix G * G.distLapMatrix ℝ) *ᵥ harmonicVector G x =
      μ • harmonicVector G x := by
  have h1 : G.invSqrtTransmissionMatrix *ᵥ (G.normDistLapMatrix *ᵥ x) =
      μ • harmonicVector G x := by
    rw [hx, Matrix.mulVec_smul, harmonicVector_def]
  have h2 : G.invSqrtTransmissionMatrix *ᵥ (G.normDistLapMatrix *ᵥ x) =
      (invTransmissionMatrix G * G.distLapMatrix ℝ) *ᵥ harmonicVector G x := by
    calc G.invSqrtTransmissionMatrix *ᵥ (G.normDistLapMatrix *ᵥ x)
        = G.invSqrtTransmissionMatrix *ᵥ
            ((G.invSqrtTransmissionMatrix * G.distLapMatrix ℝ * G.invSqrtTransmissionMatrix) *ᵥ
              x) := by
          rw [G.normDistLapMatrix_eq_invSqrtTransmissionMatrix_mul_distLapMatrix_mul]
      _ = (G.invSqrtTransmissionMatrix * G.invSqrtTransmissionMatrix) *ᵥ
            (G.distLapMatrix ℝ *ᵥ (G.invSqrtTransmissionMatrix *ᵥ x)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (invTransmissionMatrix G * G.distLapMatrix ℝ) *ᵥ harmonicVector G x := by
          rw [invSqrtTransmissionMatrix_mul_invSqrtTransmissionMatrix G, harmonicVector_def,
            ← Matrix.mulVec_mulVec]
  exact h2.symm.trans h1

/-- For a connected nontrivial graph, the harmonic eigenvector `y = T^{-1/2} x` of an eigenvector
`x` of `D^{\mathcal{L}}(G)` with eigenvalue `μ` satisfies `(I - T^{-1} D(G)) y = μ y`. -/
theorem one_sub_invTransmission_mul_distance_mulVec_harmonicVector
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {x : V → ℝ} {μ : ℝ}
    (hx : G.normDistLapMatrix *ᵥ x = μ • x) :
    ((1 - invTransmissionMatrix G * G.distanceMatrix ℝ) *ᵥ harmonicVector G x) =
      μ • harmonicVector G x := by
  have hmat : 1 - invTransmissionMatrix G * G.distanceMatrix ℝ =
      invTransmissionMatrix G * G.distLapMatrix ℝ := by
    rw [distLapMatrix_def, Matrix.mul_sub, sub_left_inj, invTransmissionMatrix_def,
      transmissionMatrix_def, Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      have hpos : (0 : ℝ) < G.transmission u := Nat.cast_pos.mpr (hG.transmission_pos u)
      simp [inv_mul_cancel₀ hpos.ne']
    · simp [huv]
  rw [hmat]
  exact harmonicVector_mulVec_invTransmission_distLap_eq hx

/-- Any eigenvector `x` of `D^{\mathcal{L}}(G)` corresponding to a nonzero eigenvalue `μ ≠ 0` has
harmonic vector `y = T^{-1/2} x` orthogonal to `T 1` (`∑ v, y v * Tr_G(v) = 0`). -/
theorem harmonicVector_sum_mul_transmission_eq_zero_of_ne_zero
    {G : SimpleGraph V} {x : V → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hx : G.normDistLapMatrix *ᵥ x = μ • x) :
    ∑ v : V, harmonicVector G x v * (G.transmission v : ℝ) = 0 := by
  let s : V → ℝ := fun v ↦ Real.sqrt (G.transmission v)
  have hdot0 : dotProduct x s = 0 := by
    have hmul : μ * dotProduct x s = 0 := by
      calc μ * dotProduct x s = dotProduct (μ • x) s := by rw [smul_dotProduct, smul_eq_mul]
        _ = dotProduct (G.normDistLapMatrix *ᵥ x) s := by rw [hx]
        _ = dotProduct (x ᵥ* G.normDistLapMatrix) s := by
            rw [← Matrix.mulVec_transpose, G.isSymm_normDistLapMatrix.eq]
        _ = dotProduct x (G.normDistLapMatrix *ᵥ s) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [G.normDistLapMatrix_mulVec_sqrtTransmission_eq_zero, dotProduct_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hμ
  have hsum : ∑ v : V, harmonicVector G x v * (G.transmission v : ℝ) = dotProduct x s := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [harmonicVector_apply]
    by_cases hv : G.transmission v = 0
    · simp [s, hv]
    · have hpos : (0 : ℝ) < Real.sqrt (G.transmission v) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv))
      calc (Real.sqrt (G.transmission v))⁻¹ * x v * (G.transmission v : ℝ)
          = x v * ((Real.sqrt (G.transmission v))⁻¹ *
              (Real.sqrt (G.transmission v) * Real.sqrt (G.transmission v))) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring
        _ = x v * s v := by rw [inv_mul_cancel_left₀ hpos.ne']
  exact hsum.trans hdot0

end HarmonicVectors

section ReinhartBounds

variable {V : Type*} [Fintype V]

/-- Reinhart upper bound: for every finite simple graph on `n ≥ 2` vertices,
`∂_2^L(G) ≤ n / (n - 1)`. -/
theorem reinhart_eigenvalue_two_le (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    G.normDistLapEigenvalue ⟨1, hn⟩ ≤ (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
  G.normDistLapEigenvalue_one_le_card_div_card_sub_one hn

/-- Reinhart lower bound (repaired for connectivity): for every connected finite simple graph on
`n ≥ 2` vertices, `n / (n - 1) ≤ ∂_n^L(G)`. -/
theorem reinhart_spectralRadius_ge_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ G.normDistLapSpectralRadius :=
  hG.card_div_card_sub_one_le_normDistLapSpectralRadius hn

/-- Sharp Reinhart lower bound for arbitrary non-edgeless graphs on `n ≥ 2` vertices. -/
theorem reinhart_spectralRadius_ge_of_ne_bot (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    (hne : G ≠ ⊥) :
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ≤ G.normDistLapSpectralRadius := by
  by_cases hconn : G.Connected
  · exact reinhart_spectralRadius_ge_of_connected hconn hn
  · exact (G.normDistLapSpectralRadius_gt_of_not_connected_of_ne_bot hn hconn hne).le

end ReinhartBounds

section RayleighAndRigidity

variable {V : Type*} [Fintype V]

/-- Sum-of-squares Rayleigh quotient identity for any vector `x : V → ℝ` and its harmonic
vector `y = T^{-1/2} x` on a connected nontrivial graph. -/
theorem rayleighQuotient_eq_normDistLapRayleigh [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (x : V → ℝ) :
    dotProduct x (G.normDistLapMatrix *ᵥ x) / dotProduct x x =
      G.normDistLapRayleigh (harmonicVector G x) := by
  rw [G.normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission,
    sqrtTransmissionMatrix_mulVec_harmonicVector hG x, Matrix.rayleighQuotient_def]

private lemma sum_sq_mul_transmission_pos [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0) :
    0 < ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
      (Nat.cast_pos.mpr (hG.transmission_pos v₀))) <|
    Finset.single_le_sum (f := fun v ↦ y v ^ 2 * (G.transmission v : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)

private lemma sqrtTransmission_dotProduct_self_pos [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0) :
    0 < dotProduct (G.sqrtTransmissionMatrix *ᵥ y) (G.sqrtTransmissionMatrix *ᵥ y) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
  have hpos_v₀ : 0 < (G.sqrtTransmissionMatrix *ᵥ y) v₀ * (G.sqrtTransmissionMatrix *ᵥ y) v₀ := by
    rw [sqrtTransmissionMatrix_mulVec_apply]
    have ht := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos v₀))
    exact mul_self_pos.mpr (mul_ne_zero ht.ne' hv₀)
  exact lt_of_lt_of_le hpos_v₀ <| Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _)
    (Finset.mem_univ v₀)

/-- Nonnegativity of `G.normDistLapRayleigh y` and characterization of `0`: on a connected
nontrivial graph, `G.normDistLapRayleigh y = 0` for nonzero `y` iff `y` is constant. -/
theorem normDistLapRayleigh_eq_zero_iff_const [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0) :
    G.normDistLapRayleigh y = 0 ↔ ∃ c : ℝ, y = fun _ ↦ c := by
  have hden_pos := sum_sq_mul_transmission_pos hG hy
  constructor
  · intro h0
    rw [normDistLapRayleigh_def, div_eq_zero_iff] at h0
    have hnum0 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 0 := by
      rcases h0 with h | h
      · simpa only [mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] using h
      · exact absurd h hden_pos.ne'
    have hterm : ∀ u v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 = 0 := fun u v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity).mp hnum0 u (Finset.mem_univ u))
        v (Finset.mem_univ v)
    let v₀ : V := hG.nonempty.some
    refine ⟨y v₀, funext fun u ↦ ?_⟩
    by_cases huv : u = v₀
    · subst huv; rfl
    · have hd : (G.dist u v₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm u v₀)).resolve_left hd))
  · rintro ⟨c, rfl⟩
    rw [normDistLapRayleigh_def]
    simp

/-- Courant–Fischer variational formula for the second smallest eigenvalue `∂_2^L(G)`. -/
theorem normDistLapEigenvalue_two_eq_sInf [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ =
      sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v : V, y v * (G.transmission v : ℝ) = 0 ∧
        G.normDistLapRayleigh y = r} :=
  hG.normDistLapEigenvalue_one_eq_sInf

/-- Courant–Fischer attainment (`min`) for `∂_2^L(G)`. -/
theorem normDistLapEigenvalue_two_isLeast [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v : V, y v * (G.transmission v : ℝ) = 0 ∧
      G.normDistLapRayleigh y = r} (G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩) := by
  classical
  refine ⟨?_, fun _ ⟨y, hy, hsum, hEq⟩ ↦
    hEq ▸ hG.normDistLapEigenvalue_one_le_of_sum_mul_transmission_eq_zero hy hsum⟩
  obtain ⟨y, hy, _, hray, hsum⟩ :=
    hG.exists_harmonicEigenvector_normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ Nat.zero_lt_one
  exact ⟨y, hy, hsum, hray⟩

/-- Combined Courant–Fischer variational formula for `∂_n^L(G)`. -/
theorem normDistLapSpectralRadius_eq_sSup_orthog_eq_sSup [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.normDistLapSpectralRadius =
        sSup {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v : V, y v * (G.transmission v : ℝ) = 0 ∧
          G.normDistLapRayleigh y = r} ∧
      sSup {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v : V, y v * (G.transmission v : ℝ) = 0 ∧
          G.normDistLapRayleigh y = r} =
        sSup {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ G.normDistLapRayleigh y = r} :=
  ⟨hG.normDistLapSpectralRadius_eq_sSup_orthog,
    hG.normDistLapSpectralRadius_eq_sSup_orthog.symm.trans hG.normDistLapSpectralRadius_eq_sSup⟩

/-- Courant–Fischer attainment (`max`) over `y ⊥ T 1` for `∂_n^L(G)`. -/
theorem normDistLapSpectralRadius_isGreatest_orthog [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    IsGreatest {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v : V, y v * (G.transmission v : ℝ) = 0 ∧
      G.normDistLapRayleigh y = r} G.normDistLapSpectralRadius := by
  classical
  refine ⟨?_, fun _ ⟨y, _, _, hEq⟩ ↦ hEq ▸ G.normDistLapRayleigh_le_normDistLapSpectralRadius y⟩
  obtain ⟨y, hy, _, hray, hsum⟩ := hG.exists_harmonicEigenvector_normDistLapSpectralRadius
  exact ⟨y, hy, hsum, hray⟩

/-- Courant–Fischer unconstrained attainment (`max`) for `∂_n^L(G)`. -/
theorem normDistLapSpectralRadius_isGreatest [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsGreatest {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ G.normDistLapRayleigh y = r}
      G.normDistLapSpectralRadius := by
  classical
  refine ⟨?_, fun _ ⟨y, _, hEq⟩ ↦ hEq ▸ G.normDistLapRayleigh_le_normDistLapSpectralRadius y⟩
  obtain ⟨y, hy, _, hray, _⟩ := hG.exists_harmonicEigenvector_normDistLapSpectralRadius
  exact ⟨y, hy, hray⟩

/-- Dual Rayleigh representation `∂_n^L(G) = 2 - normDistLapDualRayleigh y` for any harmonic
eigenvector `y` corresponding to `∂_n^L(G)`. -/
theorem spectralRadius_eq_two_sub_dualRayleigh_of_harmonicEigenvector [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0)
    (heig : G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y)) :
    G.normDistLapSpectralRadius = 2 - G.normDistLapDualRayleigh y := by
  have hden_pos := sum_sq_mul_transmission_pos hG hy
  have hxx_pos := sqrtTransmission_dotProduct_self_pos hG hy
  have hray : G.normDistLapRayleigh y = G.normDistLapSpectralRadius := by
    rw [G.normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission, Matrix.rayleighQuotient_def,
      heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hxx_pos.ne']
  linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two hden_pos]

/-- Dual Rayleigh representation `∂_n^L(G) = 2 - normDistLapDualRayleigh (T^{-1/2} x)` for any
eigenvector `x` corresponding to `∂_n^L(G)`. -/
theorem spectralRadius_eq_two_sub_dualRayleigh_of_eigenvector [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {x : V → ℝ} (hx : x ≠ 0)
    (heig : G.normDistLapMatrix *ᵥ x = G.normDistLapSpectralRadius • x) :
    G.normDistLapSpectralRadius = 2 - G.normDistLapDualRayleigh (harmonicVector G x) := by
  refine spectralRadius_eq_two_sub_dualRayleigh_of_harmonicEigenvector hG
    ((harmonicVector_ne_zero_iff hG).mpr hx) ?_
  rwa [sqrtTransmissionMatrix_mulVec_harmonicVector hG x]

private lemma spectral_decomp_rayleigh_eq [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0)
    (hray : G.normDistLapRayleigh y = G.normDistLapSpectralRadius) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normDistLapMatrix
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let xe : EuclideanSpace ℝ V := WithLp.toLp 2 (G.sqrtTransmissionMatrix *ᵥ y)
    ∀ k : Fin (Fintype.card V),
      (G.normDistLapSpectralRadius - G.isHermitian_normDistLapMatrix.eigenvalues₀ k) *
        ‖b.repr xe k‖ ^ 2 = 0 := by
  classical
  intro hT b xe
  let x : V → ℝ := G.sqrtTransmissionMatrix *ᵥ y
  have hden_pos : 0 < dotProduct x x := sqrtTransmission_dotProduct_self_pos hG hy
  have hnorm_sq : ∑ k : Fin (Fintype.card V), ‖b.repr xe k‖ ^ 2 = dotProduct x x := by
    have hsq := b.sum_sq_norm_inner_right xe; simp_rw [← b.repr_apply_apply] at hsq
    rw [hsq, EuclideanSpace.norm_sq_eq]; simp only [xe, Real.norm_eq_abs, dotProduct, sq]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← sq, sq_abs, sq]
  have hquad_exp : dotProduct x (G.normDistLapMatrix *ᵥ x) =
      ∑ k : Fin (Fintype.card V),
        G.isHermitian_normDistLapMatrix.eigenvalues₀ k * ‖b.repr xe k‖ ^ 2 := by
    have hre := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace xe
    have hinner : RCLike.re ⟪G.normDistLapMatrix.toEuclideanLin xe, xe⟫_ℝ =
        dotProduct x (G.normDistLapMatrix *ᵥ x) := by
      simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply, xe]
      rfl
    exact hinner ▸ hre
  have hquad_eq : dotProduct x (G.normDistLapMatrix *ᵥ x) =
      G.normDistLapSpectralRadius * dotProduct x x := by
    rw [G.normDistLapRayleigh_eq_rayleighQuotient_sqrtTransmission, Matrix.rayleighQuotient_def]
      at hray
    exact (div_eq_iff hden_pos.ne').mp hray
  have hsum0 : ∑ k : Fin (Fintype.card V),
      (G.normDistLapSpectralRadius - G.isHermitian_normDistLapMatrix.eigenvalues₀ k) *
        ‖b.repr xe k‖ ^ 2 = 0 := by
    have hsub : G.normDistLapSpectralRadius * dotProduct x x -
        dotProduct x (G.normDistLapMatrix *ᵥ x) = 0 := sub_eq_zero.mpr hquad_eq.symm
    rw [← hnorm_sq, Finset.mul_sum, hquad_exp, ← Finset.sum_sub_distrib] at hsub
    simpa only [← sub_mul] using hsub
  have hnn : ∀ k : Fin (Fintype.card V),
      0 ≤ (G.normDistLapSpectralRadius - G.isHermitian_normDistLapMatrix.eigenvalues₀ k) *
        ‖b.repr xe k‖ ^ 2 := fun k ↦ by
    refine mul_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
    rw [G.normDistLapSpectralRadius_eq_last_eigenvalue, G.normDistLapEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_def]
    refine G.isHermitian_normDistLapMatrix.eigenvalues₀_antitone ?_
    exact Fin.le_def.mpr (by simp only [Fin.val_rev]; omega)
  exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hsum0 k (Finset.mem_univ k)

/-- Any nonzero vector `y` maximizing `G.normDistLapRayleigh y = G.normDistLapSpectralRadius` on a
connected nontrivial graph yields an eigenvector `T^{1/2} y` of `G.normDistLapMatrix`. -/
theorem normDistLapMatrix_mulVec_eq_smul_of_normDistLapRayleigh_eq [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0)
    (hray : G.normDistLapRayleigh y = G.normDistLapSpectralRadius) :
    G.normDistLapMatrix *ᵥ (G.sqrtTransmissionMatrix *ᵥ y) =
      G.normDistLapSpectralRadius • (G.sqrtTransmissionMatrix *ᵥ y) := by
  classical
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normDistLapMatrix
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let xe : EuclideanSpace ℝ V := WithLp.toLp 2 (G.sqrtTransmissionMatrix *ᵥ y)
  have hcomp := spectral_decomp_rayleigh_eq hG hy hray
  have hlin : G.normDistLapMatrix.toEuclideanLin xe = G.normDistLapSpectralRadius • xe := by
    conv_lhs => rw [← b.sum_repr xe]
    conv_rhs => rw [← b.sum_repr xe]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace k
    change G.normDistLapMatrix.toEuclideanLin (b k) =
      G.isHermitian_normDistLapMatrix.eigenvalues₀ k • b k at ha
    rw [map_smul, ha, smul_smul, smul_smul]
    rcases mul_eq_zero.mp (hcomp k) with hmu | hc
    · rw [sub_eq_zero.mp hmu, mul_comm]
    · have h0 : b.repr xe k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc)
      simp [h0]
  simpa only [xe, Matrix.toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp hlin

/-- Automatic orthogonality (`y ⊥ T 1`) for any nonzero maximizer of `G.normDistLapRayleigh`
on a connected nontrivial graph. -/
theorem sum_mul_transmission_eq_zero_of_normDistLapRayleigh_eq [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ} (hy : y ≠ 0)
    (hray : G.normDistLapRayleigh y = G.normDistLapSpectralRadius) :
    ∑ v : V, y v * (G.transmission v : ℝ) = 0 := by
  classical
  have hpos : 0 < G.normDistLapSpectralRadius := by
    have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
    have hlt : 0 < (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      exact div_pos (by positivity) (by linarith)
    exact hlt.trans_le (reinhart_spectralRadius_ge_of_connected hG hn)
  have heig := normDistLapMatrix_mulVec_eq_smul_of_normDistLapRayleigh_eq hG hy hray
  have hsum := harmonicVector_sum_mul_transmission_eq_zero_of_ne_zero hpos.ne' heig
  have hy_eq : harmonicVector G (G.sqrtTransmissionMatrix *ᵥ y) = y := by
    ext v
    rw [harmonicVector_apply, sqrtTransmissionMatrix_mulVec_apply,
      inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hG.transmission_pos v))).ne']
  rwa [hy_eq] at hsum

/-- Dual optimization equivalence: `y₀` minimizes `G.normDistLapDualRayleigh` with value `z₀` iff
it maximizes `G.normDistLapRayleigh` with value `2 - z₀`. -/
theorem isLeast_dualRayleigh_iff_isGreatest_rayleigh [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {y₀ : V → ℝ} (hy₀ : y₀ ≠ 0) (z₀ : ℝ) :
    (IsLeast {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ G.normDistLapDualRayleigh y = r} z₀ ∧
        G.normDistLapDualRayleigh y₀ = z₀) ↔
      (IsGreatest {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ G.normDistLapRayleigh y = r} (2 - z₀) ∧
        G.normDistLapRayleigh y₀ = 2 - z₀) := by
  constructor
  · rintro ⟨⟨⟨_, _, _, rfl⟩, hle⟩, hy₀_eq⟩
    refine ⟨⟨⟨y₀, hy₀, by
        linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two
          (sum_sq_mul_transmission_pos hG hy₀)]⟩,
      fun r ⟨y, hy, hry⟩ ↦ ?_⟩, ?_⟩
    · have hmin := hle ⟨y, hy, rfl⟩
      linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two
        (sum_sq_mul_transmission_pos hG hy)]
    · linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two
        (sum_sq_mul_transmission_pos hG hy₀)]
  · rintro ⟨⟨_, hge⟩, hy₀_eq⟩
    refine ⟨⟨⟨y₀, hy₀, by
        linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two
          (sum_sq_mul_transmission_pos hG hy₀)]⟩,
      fun r ⟨y, hy, hry⟩ ↦ ?_⟩, ?_⟩
    · have hmax := hge ⟨y, hy, rfl⟩
      linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two
        (sum_sq_mul_transmission_pos hG hy)]
    · linarith [G.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two
        (sum_sq_mul_transmission_pos hG hy₀)]

/-- Reinhart's complete-graph conjecture: for `n ≥ 2`, `∂_n^L(G) = n / (n - 1)` iff `G = ⊤`. -/
theorem reinhart_complete_iff_eq_top (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    G.normDistLapSpectralRadius = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ↔ G = ⊤ :=
  G.normDistLapSpectralRadius_eq_card_div_sub_one_iff_eq_top hn

/-- Joint eigenvalue characterization of the complete graph on `n ≥ 2` vertices:
`∂_2^L(G) = n / (n - 1)` and `∂_n^L(G) = n / (n - 1)` iff `G = ⊤`. -/
theorem eigenvalue_two_and_spectralRadius_eq_iff_eq_top (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) :
    (G.normDistLapEigenvalue ⟨1, hn⟩ = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ∧
      G.normDistLapSpectralRadius = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) ↔
      G = ⊤ := by
  constructor
  · rintro ⟨_, hrad⟩
    exact (G.normDistLapSpectralRadius_eq_card_div_sub_one_iff_eq_top hn).mp hrad
  · rintro rfl
    exact ⟨normDistLapEigenvalue_top_of_pos ⟨1, hn⟩ Nat.zero_lt_one,
      normDistLapSpectralRadius_top hn⟩

end RayleighAndRigidity

end Papers.arxiv_2302_11459
