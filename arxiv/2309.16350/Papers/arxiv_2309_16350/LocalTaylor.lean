module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalSpatialStep

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Compactness.Compact

/-!
# Local Characterization, Taylor Theorem (`th:main_loc`), Homogeneous Sharpness, and Erratum 2

Formalizes the completion of Section 5 of Manfredini–Pagliarani–Polidoro (`arXiv:2309.16350v2`)
under standard Lean axioms:
1. Local Part-1 mixed-derivative induction (`localPart1Qual_of_inLocalIntrinsicHolder`) and the
   non-homogeneous Hörmander commutator identity (`localXBiDeriv_eq_commutator`).
2. Theorem `16` (`th:main_loc`): inhomogeneous-norm characterization
   `localIntrinsicHolder_characterization` (`eq:maintheorem_part1_loc`) and local intrinsic Taylor
   approximation `localTaylor_bound` (`eq:estim_tay_n_loc`).
3. Homogeneous (`B₁₁ = B₂₁ = B₂₂ = 0`, arbitrary invertible `B₁₂`) and Galilean
   (`B = galileanBlockDrift d`) homogeneous-seminorm characterizations and Taylor bounds
   (`localIntrinsicHolder_homogeneous_characterization`, `localTaylor_homogeneous_bound`,
   `localIntrinsicHolder_galilean_characterization`, `localTaylor_galilean_bound`).
4. Explicit Langevin counterexamples (`erratum_th_main_loc_part1_counterexample`,
   `erratum_th_main_loc_taylor_counterexample`) showing that the literal homogeneous seminorm in
   Theorem `16` fails when $B_{22} \neq 0$, plus `erratum_th_main_loc_const_one_B12_counterexample`
   showing that constant $1$ fails when $B_{12} \neq I_d$ even with $B_{11}=B_{21}=B_{22}=0$,
   and the non-trivial witness `exists_nontrivial_inLocalIntrinsicHolder_langevin`.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 5, Theorem `th:main_loc` (Eqs. (87)–(88),
    with inhomogeneous local norm repair for
    general $B_{22}$): `localIntrinsicHolder_characterization`, `localTaylor_bound`,
    `localIntrinsicHolder_homogeneous_characterization`, `localTaylor_homogeneous_bound`,
    `localIntrinsicHolder_galilean_characterization`, `localTaylor_galilean_bound`.
  - Section 5 (`th:main_loc`, Erratum 2): `erratum_th_main_loc_part1_counterexample`,
    `erratum_th_main_loc_taylor_counterexample`, `erratum_th_main_loc_const_one_B12_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Local Part-1 Induction and Non-Homogeneous Commutator Identity -/

private lemma localPart1Qual_of_spatial_unif {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ a : ℝ} (hθ : 0 < θ)
    (hX_unif : ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
      ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a u →
        localPartialXExists B Ω γ u ∧
        InLocalIntrinsicHolder B Ω θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
            C_γ * localInhomogeneousNorm B Ω K θ a u)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ a u) :
    LocalPart1Qual B Ω θ a u := by
  rw [localPart1Qual_iff]; intro k γ β hdeg
  have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < a := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨_, _, hX_spec⟩ := hX_unif γ hγ_lt
  obtain ⟨hX_ex, hX_reg, _⟩ := hX_spec hu
  have hβ_lt : (multiNorm β : ℝ) < a - (1 + θ) * (multiNorm γ : ℝ) := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hV_ex, hV_reg, _, _⟩ := localPartialVExists_of_inLocalIntrinsicHolder hθ hX_reg hβ_lt
  have hk_lt : θ * (k : ℝ) < a - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hY_ex, hY_reg, _, _⟩ := localIterYExists_of_inLocalIntrinsicHolder hθ hV_reg hk_lt
  have heq_exp : a - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
      a - homDeg θ k γ β := by rw [homDeg_apply]; ring
  rw [heq_exp] at hY_reg
  rw [show mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) from
    funext fun z ↦ mixedDerivB_apply B k γ β u z]
  exact ⟨(localMixedDerivExists_iff B Ω k γ β u).mpr ⟨hX_ex, hV_ex, hY_ex⟩, hY_reg⟩

private lemma localPart1_induction_aux_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ : ℝ} (hθ : 0 < θ) :
    ∀ (N : ℕ) (a : ℝ), 0 < a → Nat.ceil (a / (1 + θ)) ≤ N →
      (∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ a u → LocalPart1Qual B Ω θ a u) ∧
      (∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
        ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a u →
          localPartialXExists B Ω γ u ∧
          InLocalIntrinsicHolder B Ω θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            localInhomogeneousNorm B Ω K θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
              C_γ * localInhomogeneousNorm B Ω K θ a u) := by
  intro N; induction N with
  | zero =>
    intro a ha hk
    exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos ha (by linarith))) hk) (Nat.lt_irrefl 0)
  | succ N ih =>
    intro a ha hk
    have hX_unif : ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
        ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a u →
          localPartialXExists B Ω γ u ∧
          InLocalIntrinsicHolder B Ω θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            localInhomogeneousNorm B Ω K θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
              C_γ * localInhomogeneousNorm B Ω K θ a u := by
      by_cases ha1 : a ≤ 1 + θ
      · intro γ hγ
        have hmn0 : multiNorm γ = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ (multiNorm γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          nlinarith
        have hγ0 : γ = 0 := funext fun i ↦ by
          rw [multiNorm_apply, Finset.sum_eq_zero_iff] at hmn0; exact hmn0 i (Finset.mem_univ i)
        subst hγ0
        simp only [multiNorm_apply, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, mul_zero,
          sub_zero, partialXB_zero_idx]
        exact ⟨1, le_rfl, fun hu ↦ ⟨localPartialXExists_zero B Ω _, hu,
          fun K _ _ _ ↦ by rw [one_mul]⟩⟩
      · have h1θ_a : 1 + θ < a := lt_of_not_ge ha1
        have hstep : ∀ δ : ℝ, 1 + θ < δ → δ ≤ a → ∃ C_δ ≥ (1 : ℝ),
            ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ δ f →
              (∀ i, ∀ z ∈ Ω, XBiDifferentiableAt B i f z) ∧
              (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
              (∀ i : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
                localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
                  C_δ * localInhomogeneousNorm B Ω K θ δ f) := by
          intro δ hδ hδa
          have hIH_δ : ∀ {b : ℝ}, 0 < b → b ≤ δ - (1 + θ) →
              (∀ {f : KolmogorovGroup B.toCLM → ℝ},
                InLocalIntrinsicHolder B Ω θ b f → LocalPart1Qual B Ω θ b f) ∧
              (∀ (K : Set (KolmogorovGroup B.toCLM)), IsCompact K → K.Nonempty → K ⊆ Ω →
                ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < b → ∃ C_γ ≥ (1 : ℝ),
                  ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ b f →
                    localInhomogeneousNorm B Ω K θ (b - (1 + θ) * (multiNorm γ : ℝ))
                      (partialXB B γ f) ≤
                    C_γ * localInhomogeneousNorm B Ω K θ b f) := by
            intro b hb hb_le
            have hb_ceil : Nat.ceil (b / (1 + θ)) ≤ N := by
              have h1θ_pos : 0 < 1 + θ := by linarith
              have hlt : Nat.ceil (b / (1 + θ)) < Nat.ceil (a / (1 + θ)) := by
                by_contra hle; push Not at hle
                have hsub : b / (1 + θ) ≤ a / (1 + θ) - 1 := by
                  rw [div_sub_one h1θ_pos.ne', div_le_div_iff_of_pos_right h1θ_pos]; linarith
                have := Nat.ceil_lt_add_one (div_pos hb h1θ_pos).le
                have := Nat.le_ceil (a / (1 + θ))
                have : (Nat.ceil (a / (1 + θ)) : ℝ) ≤ (Nat.ceil (b / (1 + θ)) : ℝ) :=
                  Nat.cast_le.mpr hle
                linarith
              exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk)
            obtain ⟨ih_p, ih_x⟩ := ih b hb hb_ceil
            refine ⟨ih_p, fun K hK hKne hKΩ γ hγ ↦ ?_⟩
            obtain ⟨C_γ, hCγ, hs⟩ := ih_x γ hγ
            exact ⟨C_γ, hCγ, fun hu ↦ (hs hu).2.2 K hK hKne hKΩ⟩
          obtain ⟨C_δ, hCδ, hspec⟩ := step_XBi_of_IH_loc hB hΩ hθ hδ hIH_δ
          exact ⟨C_δ, hCδ, fun hf ↦
            ⟨fun i z hz ↦ ((hspec hf).1 i z hz).1, (hspec hf).2.1, (hspec hf).2.2⟩⟩
        exact fun γ hγ ↦ partialXB_uniform_of_step_loc hθ hstep hγ
    exact ⟨fun hu ↦ localPart1Qual_of_spatial_unif hθ hX_unif hu, hX_unif⟩

/-- Qualitative Part-1 local characterization (`LocalPart1Qual`) for every
$u \in C^\alpha(\Omega)$ and $\vartheta, \alpha > 0$. -/
theorem localPart1Qual_of_inLocalIntrinsicHolder {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) :
    LocalPart1Qual B Ω θ α u :=
  (localPart1_induction_aux_loc hB hΩ hθ (Nat.ceil (α / (1 + θ))) α hα le_rfl).1 hu

/-- Section 5 non-homogeneous commutator identity: for $\alpha > 1 + \vartheta$,
rank-$d$ non-degenerate block drift $B$, and $u \in C^\alpha(\Omega)$,
$X_{B, j} u$ exists on $\Omega$ and equals
$\sum_i (B_{12}^{-1} e_j)_i \bigl(Z_{B, i}(Y_B u) - Y_B(Z_{B, i} u) - Z_{B, B_{22} e_i} u\bigr)$.
-/
theorem localXBiDeriv_eq_commutator {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    (hα : 1 + θ < α) {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    (j : Fin d) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    XBiDifferentiableAt B j u z ∧
      XBiDeriv B j u z = ∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i *
        (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
          ZBDeriv B (B.B₂₂ (coordBasis i)) u z) := by
  obtain ⟨_, _, hstep⟩ := step_XBi_of_IH_loc hB hΩ hθ hα fun {b} hb _ ↦ by
    obtain ⟨hp, hx⟩ := localPart1_induction_aux_loc hB hΩ hθ (Nat.ceil (b / (1 + θ))) b hb le_rfl
    exact ⟨hp, fun K hK hKne hKΩ γ hγ ↦
      let ⟨C_γ, hCγ, hs⟩ := hx γ hγ
      ⟨C_γ, hCγ, fun hf ↦ (hs hf).2.2 K hK hKne hKΩ⟩⟩
  exact (hstep hu).1 j z hz

/-! ### 2. Main Results: Theorem 16 (`th:main_loc`) and Galilean Sharp Specialization -/

/-- Theorem `16` (`th:main_loc`, Part 1, repaired with inhomogeneous local norm for general
$B_{22}$): for $\vartheta, \alpha > 0$ and rank-$d$ non-degenerate drift $B$, there exists
$C \ge 1$ depending only on $B, \Omega, \vartheta, \alpha, d$ such that for every
$u \in C^\alpha(\Omega)$, every mixed derivative $Y_B^k \partial_v^\beta \partial_x^\gamma u$
with $\vartheta k + (1 + \vartheta)|\gamma| + |\beta| < \alpha$ exists on $\Omega$, belongs to
$C^{\alpha - \vartheta k - (1 + \vartheta)|\gamma| - |\beta|}(\Omega)$, and satisfies
$\|Y_B^k \partial_v^\beta \partial_x^\gamma u\|_{\widetilde{C}^{\alpha - \deg}(K)} \le
C \|u\|_{\widetilde{C}^\alpha(K)}$ on every compact nonempty $K \subseteq \Omega$. -/
theorem localIntrinsicHolder_characterization {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ C ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
      ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        localMixedDerivExists B Ω k γ β u ∧
          InLocalIntrinsicHolder B Ω θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            localInhomogeneousNorm B Ω K θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) ≤
              C * localInhomogeneousNorm B Ω K θ α u := by
  obtain ⟨_, hX⟩ := localPart1_induction_aux_loc hB hΩ hθ (Nat.ceil (α / (1 + θ))) α hα le_rfl
  let SX : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1)
  let CX_fun : (Fin d → ℕ) → ℝ := fun γ ↦
    if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then Classical.choose (hX γ hγ) else 0
  have hCX_spec : ∀ γ, (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) → 1 ≤ CX_fun γ ∧
      ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
        localPartialXExists B Ω γ u ∧
        InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
            CX_fun γ * localInhomogeneousNorm B Ω K θ α u := fun γ hγ ↦ by
    dsimp only [CX_fun]; split_ifs; exact Classical.choose_spec (hX γ hγ)
  have hCX_nn : ∀ γ, 0 ≤ CX_fun γ := fun γ ↦ by
    by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
    · exact zero_le_one.trans (hCX_spec γ hγ).1
    · dsimp only [CX_fun]; split_ifs; rfl
  let C : ℝ := 1 + ∑ γ ∈ SX, CX_fun γ
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun γ _ ↦ hCX_nn γ)
  refine ⟨C, hC1, fun {u} hu k γ β hdeg ↦ ?_⟩
  have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < α := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    rw [homDeg_apply] at hdeg; linarith
  have hγ_mem : γ ∈ SX := by
    refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine Nat.le_floor ?_
    have hj : γ j ≤ multiNorm γ := by
      rw [multiNorm_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hlt := (lt_div_iff₀' (by linarith : 0 < 1 + θ)).mpr hγ_lt
    exact (Nat.cast_le.mpr hj).trans hlt.le
  obtain ⟨_, hX_spec⟩ := hCX_spec γ hγ_lt
  obtain ⟨hX_ex, hX_reg, hX_norm⟩ := hX_spec hu
  have hβ_lt : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hV_ex, hV_reg, _, hV_norm⟩ :=
    localPartialVExists_of_inLocalIntrinsicHolder hθ hX_reg hβ_lt
  have hk_lt : θ * (k : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨hY_ex, hY_reg, _, hY_norm⟩ :=
    localIterYExists_of_inLocalIntrinsicHolder hθ hV_reg hk_lt
  have heq_exp : α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
      α - homDeg θ k γ β := by rw [homDeg_apply]; ring
  rw [heq_exp] at hY_reg hY_norm
  rw [show mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) from
    funext fun z ↦ mixedDerivB_apply B k γ β u z]
  refine ⟨(localMixedDerivExists_iff B Ω k γ β u).mpr ⟨hX_ex, hV_ex, hY_ex⟩, hY_reg,
    fun K hK hKne hKΩ ↦ ?_⟩
  have hCX_le : CX_fun γ ≤ C :=
    le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (fun γ' _ ↦ hCX_nn γ') hγ_mem)
  exact ((hY_norm K).trans (hV_norm K)).trans ((hX_norm K hK hKne hKΩ).trans
    (mul_le_mul_of_nonneg_right hCX_le (localInhomogeneousNorm_nonneg B Ω K θ α u)))

/-- Theorem `16` (`th:main_loc`, Part 2, `eq:estim_tay_n_loc`, repaired with inhomogeneous
local norm for general $B_{22}$): around every basepoint $\zeta_0 \in \Omega$, there exist bounded
connected open sets $U, \Omega_0$ with $\zeta_0 \in U$, $\overline{U} \subseteq \Omega_0$,
$\overline{\Omega_0} \subseteq \Omega$, and $c > 0$ independent of $u$ such that
$|u(z) - T_\alpha u(z_0; z)| \le c \|u\|_{\widetilde{C}^\alpha(\overline{\Omega_0})}
\|z_0^{-1} \circ z\|_\vartheta^\alpha$ for all $u \in C^\alpha(\Omega)$ and $z_0, z \in U$. -/
theorem localTaylor_bound {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup B.toCLM) (hζ₀ : ζ₀ ∈ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
            c * localInhomogeneousNorm B Ω (closure Ω₀) θ α u * quasiDistB θ B z z₀ ^ α := by
  obtain ⟨_, hX⟩ := localPart1_induction_aux_loc hB hΩ hθ (Nat.ceil (α / (1 + θ))) α hα le_rfl
  obtain ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ, c, hc, hbd⟩ :=
    localTaylor_of_part1_nbhd hB hΩ ζ₀ hζ₀ hθ hα fun K hK hKne hKΩ γ hγ ↦ by
      obtain ⟨C_γ, hCγ, hs⟩ := hX γ hγ
      exact ⟨C_γ, zero_le_one.trans hCγ, fun hu ↦ (hs hu).2.2 K hK hKne hKΩ⟩
  exact ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ, c, hc,
    fun {u} hu z₀ hz₀ z hz ↦
      hbd hu (localPart1Qual_of_inLocalIntrinsicHolder hB hΩ hθ hα hu) z₀ hz₀ z hz⟩

/-- Galilean sharp Part-1 characterization (`B = galileanBlockDrift d`, where $B_{22} = 0$):
the homogeneous seminorm inequality $\|Y_B^k \partial_v^\beta \partial_x^\gamma u\|_{C^{\alpha -
\deg}(K)} \le \|u\|_{C^\alpha(K)}$ holds with constant $1$ on every compact nonempty
$K \subseteq \Omega$. -/
theorem localIntrinsicHolder_galilean_characterization
    {Ω : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} (hΩ : IsOpen Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ}
    (hu : InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u)
    (k : ℕ) (γ β : Fin d → ℕ) (hdeg : homDeg θ k γ β < α) :
    localMixedDerivExists (galileanBlockDrift d) Ω k γ β u ∧
      InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ (α - homDeg θ k γ β)
        (mixedDerivB (galileanBlockDrift d) k γ β u) ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K θ (α - homDeg θ k γ β)
            (mixedDerivB (galileanBlockDrift d) k γ β u) ≤
          localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K θ α u := by
  let B := galileanBlockDrift d
  have hB : B.NonDegenerate := galileanBlockDrift_nonDegenerate d
  obtain ⟨hex, hreg⟩ :=
    (localPart1Qual_iff B Ω θ α u).mp (localPart1Qual_of_inLocalIntrinsicHolder hB hΩ hθ hα hu)
      k γ β hdeg
  refine ⟨hex, hreg, fun K hK hKne hKΩ ↦ ?_⟩
  have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < α := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    rw [homDeg_apply] at hdeg; linarith
  have hX_reg : InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ))
      (partialXB B γ u) :=
    ((localSpatialPart1Qual_iff B Ω θ α u).mp
      (localPart1Qual_of_inLocalIntrinsicHolder hB hΩ hθ hα hu).spatialPart1 γ hγ_lt).2
  have hX_sem : localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ))
      (partialXB B γ u) ≤ localIntrinsicHolderSeminorm B Ω K θ α u := by
    refine partialXB_seminorm_le_of_step_on hθ (fun {f δ} h1 _ hf ↦ ?_) hu hγ_lt K hK hKne hKΩ
    have hIH : ∀ {b : ℝ}, 0 < b → b ≤ δ - (1 + θ) →
        (∀ {g : KolmogorovGroup B.toCLM → ℝ},
          InLocalIntrinsicHolder B Ω θ b g → LocalPart1Qual B Ω θ b g) ∧
        (∀ (K' : Set (KolmogorovGroup B.toCLM)), IsCompact K' → K'.Nonempty → K' ⊆ Ω →
          ∀ γ' : Fin d → ℕ, (1 + θ) * (multiNorm γ' : ℝ) < b → ∃ C_γ ≥ (1 : ℝ),
            ∀ {g : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ b g →
              localInhomogeneousNorm B Ω K' θ (b - (1 + θ) * (multiNorm γ' : ℝ))
                (partialXB B γ' g) ≤
              C_γ * localInhomogeneousNorm B Ω K' θ b g) := by
      intro b hb _
      obtain ⟨hp_b, hx_b⟩ :=
        localPart1_induction_aux_loc hB hΩ hθ (Nat.ceil (b / (1 + θ))) b hb le_rfl
      exact ⟨hp_b, fun K' hK' hK'ne hK'Ω γ' hγ' ↦
        let ⟨C_γ, hCγ, hs⟩ := hx_b γ' hγ'
        ⟨C_γ, hCγ, fun hg ↦ (hs hg).2.2 K' hK' hK'ne hK'Ω⟩⟩
    obtain ⟨_, hXg_reg, hXg_sem⟩ := step_XBi_galilean_of_IH_loc hΩ hθ h1 hIH hf
    exact ⟨hXg_reg, hXg_sem⟩
  have hβ_lt : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨_, hV_reg, hV_sem, _⟩ := localPartialVExists_of_inLocalIntrinsicHolder hθ hX_reg hβ_lt
  have hk_lt : θ * (k : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨_, _, hY_sem, _⟩ := localIterYExists_of_inLocalIntrinsicHolder hθ hV_reg hk_lt
  have heq_exp : α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
      α - homDeg θ k γ β := by rw [homDeg_apply]; ring
  rw [heq_exp] at hY_sem
  rw [show mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) from
    funext fun z ↦ mixedDerivB_apply B k γ β u z]
  exact ((hY_sem K).trans (hV_sem K)).trans hX_sem

/-- Galilean sharp Part-2 Taylor approximation (`B = galileanBlockDrift d`): around every
$\zeta_0 \in \Omega$, there exist open connected neighborhoods $U, \Omega_0$ and $c > 0$
independent of $u$ with
$|u(z) - T_\alpha u(z_0; z)| \le c \|u\|_{C^\alpha(\overline{\Omega_0})}
\|z_0^{-1} \circ z\|_\vartheta^\alpha$ using the homogeneous seminorm. -/
theorem localTaylor_galilean_bound
    {Ω : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup (galileanBlockDrift d).toCLM) (hζ₀ : ζ₀ ∈ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ (U Ω₀ : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
        InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB (galileanBlockDrift d) θ α u z₀ z| ≤
            c * localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω (closure Ω₀) θ α u *
              quasiDistB θ (galileanBlockDrift d) z z₀ ^ α := by
  let B := galileanBlockDrift d
  have hB : B.NonDegenerate := galileanBlockDrift_nonDegenerate d
  obtain ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ, c, hc, hbd⟩ :=
    localTaylor_galilean_of_part1_nbhd hΩ ζ₀ hζ₀ hθ hα fun K hK hKne hKΩ γ hγ {u} hu ↦ by
      have hdeg0 : homDeg θ 0 γ 0 < α := by simpa [homDeg_apply, multiNorm_apply] using hγ
      have hchar := (localIntrinsicHolder_galilean_characterization hΩ hθ hα hu 0 γ 0 hdeg0).2.2
        K hK hKne hKΩ
      have hmd : mixedDerivB B 0 γ 0 u = partialXB B γ u := by
        ext z; rw [mixedDerivB_apply, iterYBDeriv_zero, partialVB_zero_idx]
      have hdeg0_eq : homDeg θ 0 γ 0 = (1 + θ) * (multiNorm γ : ℝ) := by
        simp [homDeg_apply, multiNorm_apply]
      rwa [hmd, hdeg0_eq] at hchar
  exact ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ, c, hc,
    fun {u} hu z₀ hz₀ z hz ↦
      hbd hu (localPart1Qual_of_inLocalIntrinsicHolder hB hΩ hθ hα hu) z₀ hz₀ z hz⟩

private lemma localIntrinsicHolderSeminorm_lincomb_finset {ι : Type*} {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (s : Finset ι) (c : ι → ℝ) (f : ι → KolmogorovGroup B.toCLM → ℝ)
    (hf : ∀ i ∈ s, InLocalIntrinsicHolder B Ω θ a (f i)) :
    InLocalIntrinsicHolder B Ω θ a (∑ i ∈ s, c i • f i) ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localIntrinsicHolderSeminorm B Ω K θ a (∑ i ∈ s, c i • f i) ≤
          ∑ i ∈ s, |c i| * localIntrinsicHolderSeminorm B Ω K θ a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := inLocalIntrinsicHolder_zero B Ω hθ ha
    exact ⟨h0.1, fun K _ _ _ ↦ (h0.2 K).1.le⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_reg, hs_sem⟩ := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    have hci := inLocalIntrinsicHolder_smul hΩ (c i) hfi
    refine ⟨inLocalIntrinsicHolder_add hΩ hci hs_reg, fun K hK hKne hKΩ ↦ ?_⟩
    have hadd := localIntrinsicHolderSeminorm_add_le hΩ hK hKne hKΩ hci hs_reg
    rw [localIntrinsicHolderSeminorm_smul hΩ hK hKne hKΩ (c i) hfi] at hadd
    exact hadd.trans (add_le_add le_rfl (hs_sem K hK hKne hKΩ))

/-- Homogeneous single-step spatial derivative identity and seminorm bound for arbitrary
rank-$d$ non-degenerate drift $B$ with $B_{22} = 0$: for $\delta > 1 + \vartheta$,
$\|X_{B, j} u\|_{C^{\delta - (1 + \vartheta)}(K)} \le C_B \|u\|_{C^\delta(K)}$ with
$C_B = 1 + 2 \sum_{j, i} |(B_{12}^{-1} e_j)_i|$ independent of $u, K, \Omega, \vartheta, \delta$. -/
theorem step_XBi_homogeneous_of_IH_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    (h22 : B.B₂₂ = 0) {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) →
      (∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ a f → LocalPart1Qual B Ω θ a f) ∧
      (∀ (K : Set (KolmogorovGroup B.toCLM)), IsCompact K → K.Nonempty → K ⊆ Ω →
        ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
          ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a f →
            localInhomogeneousNorm B Ω K θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ f) ≤
              C_γ * localInhomogeneousNorm B Ω K θ a f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ δ u) :
    (∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z ∧
      XBiDeriv B j u z = ∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i *
        (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z)) ∧
    (∀ j : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B j u)) ∧
    ∀ j : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B j u) ≤
        (1 + 2 * ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i|) *
          localIntrinsicHolderSeminorm B Ω K θ δ u := by
  obtain ⟨_, _, hstep⟩ := step_XBi_of_IH_loc hB hΩ hθ hδ hIH
  obtain ⟨hdiff_g, hX_reg, _⟩ := hstep hu
  have hB22_zero : ∀ i : Fin d, ∀ z : KolmogorovGroup B.toCLM,
      ZBDeriv B (B.B₂₂ (coordBasis i)) u z = 0 := fun i z ↦ by
    have h0 : B.B₂₂ (coordBasis i) = 0 := by simp [h22]
    rw [h0, ZBDeriv_def]
    have hconst : (fun τ : ℝ ↦ u (expZB B (0 : VecSpace d) τ z)) = fun _ ↦ u z :=
      funext fun τ ↦ by congr 1; ext <;> simp
    rw [hconst]; simp
  have hdiff : ∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z ∧
      XBiDeriv B j u z = ∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i *
        (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z) := fun j z hz ↦ by
    obtain ⟨hd, heq⟩ := hdiff_g j z hz
    refine ⟨hd, heq.trans ?_⟩
    simp_rw [hB22_zero, sub_zero]
  have hY_step := localStepYB_of_theta_lt hθ (by linarith : θ < δ) hu
  have hZ_step := localStepZBi_of_one_lt hθ (by linarith : 1 < δ) hu
  have hZY := localStepZBi_of_one_lt hθ (by linarith : 1 < δ - θ) hY_step.2.1
  have hYZ := fun i ↦ localStepYB_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_step.2.1 i)
  have hrem_pos : 0 < δ - (1 + θ) := sub_pos.mpr hδ
  refine ⟨hdiff, hX_reg, fun j K hK hKne hKΩ ↦ ?_⟩
  let term_i : Fin d → KolmogorovGroup B.toCLM → ℝ := fun i ↦
    ZBiDeriv B i (YBDeriv B u) + (-1 : ℝ) • YBDeriv B (ZBiDeriv B i u)
  have hZY_reg : ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (ZBiDeriv B i (YBDeriv B u)) := fun i ↦ by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.1 i
  have hYZ_reg : ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (YBDeriv B (ZBiDeriv B i u)) := fun i ↦ by
    simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.1
  have hterm_reg : ∀ i ∈ Finset.univ, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (term_i i) :=
    fun i _ ↦ inLocalIntrinsicHolder_add hΩ (hZY_reg i)
      (inLocalIntrinsicHolder_smul hΩ (-1) (hYZ_reg i))
  have hX_congr : Set.EqOn (XBiDeriv B j u)
      (∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i • term_i i) Ω := fun z hz ↦ by
    rw [(hdiff j z hz).2]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, term_i]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [localIntrinsicHolderSeminorm_congrOn hΩ hKΩ hθ hrem_pos hX_congr]
  have hlin := (localIntrinsicHolderSeminorm_lincomb_finset hΩ hθ hrem_pos Finset.univ
    (fun i ↦ (B.invB₁₂ hB (coordBasis j)).ofLp i) term_i hterm_reg).2 K hK hKne hKΩ
  have hterm_le : ∀ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (term_i i) ≤
      2 * localIntrinsicHolderSeminorm B Ω K θ δ u := fun i ↦ by
    have hadd := localIntrinsicHolderSeminorm_add_le hΩ hK hKne hKΩ (hZY_reg i)
      (inLocalIntrinsicHolder_smul hΩ (-1) (hYZ_reg i))
    rw [localIntrinsicHolderSeminorm_smul hΩ hK hKne hKΩ (-1) (hYZ_reg i), abs_neg, abs_one,
      one_mul] at hadd
    have hzy_le : localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
        (ZBiDeriv B i (YBDeriv B u)) ≤ localIntrinsicHolderSeminorm B Ω K θ δ u := by
      have h1 := (Finset.single_le_sum (fun m _ ↦ localIntrinsicHolderSeminorm_nonneg B Ω K θ
        (δ - θ - 1) (ZBiDeriv B m (YBDeriv B u))) (Finset.mem_univ i)).trans (hZY.2.2.1 K)
      rw [show δ - θ - 1 = δ - (1 + θ) by ring] at h1
      exact h1.trans (hY_step.2.2.1 K)
    have hyz_le : localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
        (YBDeriv B (ZBiDeriv B i u)) ≤ localIntrinsicHolderSeminorm B Ω K θ δ u := by
      have h1 : localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
          (YBDeriv B (ZBiDeriv B i u)) ≤
          localIntrinsicHolderSeminorm B Ω K θ (δ - 1) (ZBiDeriv B i u) := by
        simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.2.1 K
      have h2 := (Finset.single_le_sum (fun m _ ↦ localIntrinsicHolderSeminorm_nonneg B Ω K θ
        (δ - 1) (ZBiDeriv B m u)) (Finset.mem_univ i)).trans (hZ_step.2.2.1 K)
      exact h1.trans h2
    exact hadd.trans (by linarith)
  have hsum_le : ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
        localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (term_i i) ≤
      (2 * ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i|) *
        localIntrinsicHolderSeminorm B Ω K θ δ u := by
    calc ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
          localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (term_i i)
      _ ≤ ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
            (2 * localIntrinsicHolderSeminorm B Ω K θ δ u) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm_le i) (abs_nonneg _)
      _ = (2 * ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i|) *
            localIntrinsicHolderSeminorm B Ω K θ δ u := by
          rw [← Finset.sum_mul]; ring
  have hsingle : 2 * ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| ≤
      1 + 2 * ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i| := by
    have hle := Finset.single_le_sum
      (f := fun j' : Fin d ↦ ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i|)
      (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith
  exact hlin.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hsingle
    (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)))

/-- Homogeneous Part-1 characterization for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$: there exists $C \ge 1$ depending only on $B_{12}, d, \vartheta,
\alpha$ such that every $u \in C^\alpha(\Omega)$ satisfies the homogeneous-seminorm bound
$\|Y_B^k \partial_v^\beta \partial_x^\gamma u\|_{C^{\alpha - \deg}(K)} \le C \|u\|_{C^\alpha(K)}$
on every compact nonempty $K \subseteq \Omega$. -/
theorem localIntrinsicHolder_homogeneous_characterization {B : BlockDrift d}
    (hB : B.NonDegenerate) (_h11 : B.B₁₁ = 0) (_h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ C ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
      ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        localMixedDerivExists B Ω k γ β u ∧
          InLocalIntrinsicHolder B Ω θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            localIntrinsicHolderSeminorm B Ω K θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) ≤
              C * localIntrinsicHolderSeminorm B Ω K θ α u := by
  let C_step : ℝ := 1 + 2 * ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i|
  have hC1 : 1 ≤ C_step := by
    dsimp [C_step]
    have hnn : 0 ≤ ∑ j' : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j')).ofLp i| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let C : ℝ := C_step ^ (Nat.floor (α / (1 + θ)))
  have hC_ge1 : 1 ≤ C := one_le_pow₀ hC1
  refine ⟨C, hC_ge1, fun {u} hu k γ β hdeg ↦ ?_⟩
  obtain ⟨hex, hreg⟩ :=
    (localPart1Qual_iff B Ω θ α u).mp (localPart1Qual_of_inLocalIntrinsicHolder hB hΩ hθ hα hu)
      k γ β hdeg
  refine ⟨hex, hreg, fun K hK hKne hKΩ ↦ ?_⟩
  have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < α := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    rw [homDeg_apply] at hdeg; linarith
  have hX_reg : InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ))
      (partialXB B γ u) :=
    ((localSpatialPart1Qual_iff B Ω θ α u).mp
      (localPart1Qual_of_inLocalIntrinsicHolder hB hΩ hθ hα hu).spatialPart1 γ hγ_lt).2
  have hX_sem : localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ))
      (partialXB B γ u) ≤ C * localIntrinsicHolderSeminorm B Ω K θ α u := by
    have hstep_bd := partialXB_homogeneous_seminorm_le_of_step_on hθ hC1
      (fun {f δ} h1 _ hf ↦ by
        have hIH : ∀ {b : ℝ}, 0 < b → b ≤ δ - (1 + θ) →
            (∀ {g : KolmogorovGroup B.toCLM → ℝ},
              InLocalIntrinsicHolder B Ω θ b g → LocalPart1Qual B Ω θ b g) ∧
            (∀ (K' : Set (KolmogorovGroup B.toCLM)), IsCompact K' → K'.Nonempty → K' ⊆ Ω →
              ∀ γ' : Fin d → ℕ, (1 + θ) * (multiNorm γ' : ℝ) < b → ∃ C_γ ≥ (1 : ℝ),
                ∀ {g : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ b g →
                  localInhomogeneousNorm B Ω K' θ (b - (1 + θ) * (multiNorm γ' : ℝ))
                    (partialXB B γ' g) ≤
                  C_γ * localInhomogeneousNorm B Ω K' θ b g) := by
          intro b hb _
          obtain ⟨hp_b, hx_b⟩ :=
            localPart1_induction_aux_loc hB hΩ hθ (Nat.ceil (b / (1 + θ))) b hb le_rfl
          exact ⟨hp_b, fun K' hK' hK'ne hK'Ω γ' hγ' ↦
            let ⟨C_γ, hCγ, hs⟩ := hx_b γ' hγ'
            ⟨C_γ, hCγ, fun hg ↦ (hs hg).2.2 K' hK' hK'ne hK'Ω⟩⟩
        obtain ⟨_, hXg_reg, hXg_sem⟩ := step_XBi_homogeneous_of_IH_loc hB h22 hΩ hθ h1 hIH hf
        exact ⟨hXg_reg, hXg_sem⟩)
      hu hγ_lt K hK hKne hKΩ
    have hmn_le : multiNorm γ ≤ Nat.floor (α / (1 + θ)) := by
      refine Nat.le_floor ?_
      exact ((lt_div_iff₀' (by linarith : 0 < 1 + θ)).mpr hγ_lt).le
    have hpow_le : C_step ^ (multiNorm γ) ≤ C :=
      pow_right_mono₀ hC1 hmn_le
    exact hstep_bd.trans (mul_le_mul_of_nonneg_right hpow_le
      (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _))
  have hβ_lt : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) := by
    have : 0 ≤ θ * (k : ℝ) := by positivity
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨_, hV_reg, hV_sem, _⟩ := localPartialVExists_of_inLocalIntrinsicHolder hθ hX_reg hβ_lt
  have hk_lt : θ * (k : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
    rw [homDeg_apply] at hdeg; linarith
  obtain ⟨_, _, hY_sem, _⟩ := localIterYExists_of_inLocalIntrinsicHolder hθ hV_reg hk_lt
  have heq_exp : α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
      α - homDeg θ k γ β := by rw [homDeg_apply]; ring
  rw [heq_exp] at hY_sem
  rw [show mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) from
    funext fun z ↦ mixedDerivB_apply B k γ β u z]
  exact ((hY_sem K).trans (hV_sem K)).trans hX_sem

/-- Homogeneous Part-2 Taylor approximation for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$: around every $\zeta_0 \in \Omega$, there exist bounded domains
$U, \Omega_0$ and $c > 0$ independent of $u$ with
$|u(z) - T_\alpha u(z_0; z)| \le c \|u\|_{C^\alpha(\overline{\Omega_0})}
\|z_0^{-1} \circ z\|_\vartheta^\alpha$ using only the homogeneous seminorm. -/
theorem localTaylor_homogeneous_bound {B : BlockDrift d}
    (hB : B.NonDegenerate) (h11 : B.B₁₁ = 0) (h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup B.toCLM) (hζ₀ : ζ₀ ∈ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
            c * localIntrinsicHolderSeminorm B Ω (closure Ω₀) θ α u *
              quasiDistB θ B z z₀ ^ α := by
  obtain ⟨C, hC1, hchar⟩ :=
    localIntrinsicHolder_homogeneous_characterization hB h11 h21 h22 hΩ hθ hα
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  obtain ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ, c, hc, hbd⟩ :=
    localTaylor_homogeneous_of_part1_nbhd hB h11 h21 h22 hΩ ζ₀ hζ₀ hθ hα
      fun K hK hKne hKΩ γ hγ ↦ by
        refine ⟨C, hC0, fun {u} hu ↦ ?_⟩
        have hdeg0 : homDeg θ 0 γ 0 < α := by simpa [homDeg_apply, multiNorm_apply] using hγ
        have hch := (hchar hu 0 γ 0 hdeg0).2.2 K hK hKne hKΩ
        have hmd : mixedDerivB B 0 γ 0 u = partialXB B γ u := by
          ext z; rw [mixedDerivB_apply, iterYBDeriv_zero, partialVB_zero_idx]
        have hdeg0_eq : homDeg θ 0 γ 0 = (1 + θ) * (multiNorm γ : ℝ) := by
          simp [homDeg_apply, multiNorm_apply]
        rwa [hmd, hdeg0_eq] at hch
  exact ⟨U, Ω₀, hUo, hΩ₀o, hUc, hΩ₀c, hζ₀U, hUΩ₀, hclK, hclΩ, c, hc,
    fun {u} hu z₀ hz₀ z hz ↦
      hbd hu (localPart1Qual_of_inLocalIntrinsicHolder hB hΩ hθ hα hu) z₀ hz₀ z hz⟩

/-! ### 3. Erratum 2 Counterexamples (`B₂₂ ≠ 0`) and Non-Vacuity Witness -/

private lemma exp_smul_idemp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (A : W →L[ℝ] W) (hA2 : A * A = A) (τ : ℝ) (ξ : W) :
    ∃ c : ℝ, (NormedSpace.exp (τ • A)) ξ = ξ + c • A ξ := by
  have hApow : ∀ n : ℕ, A ^ (n + 1) = A := fun n ↦ by
    induction n with
    | zero => exact pow_one A
    | succ n ih => rw [pow_succ, ih, hA2]
  have hsum_op : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((τ • A) ^ n)) := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial ‖τ • A‖)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hn) (by positivity)
  have hsplit := hsum_op.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  have hsum_s : Summable (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ * τ ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial τ)).congr fun n ↦ by ring
  let c : ℝ := ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ * τ ^ (n + 1)
  have hop : NormedSpace.exp (τ • A) = 1 + c • A := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (τ • A), ← hsplit, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, pow_zero, ← (hsum_s.hasSum.smul_const A).tsum_eq]
    refine congrArg (1 + ·) (tsum_congr fun n ↦ ?_)
    rw [smul_pow, hApow n, smul_smul]
  refine ⟨c, ?_⟩
  rw [hop]; simp

private lemma langevin1_expYB_diff_eq (τ : ℝ) (ξ : VecSpace 1 × VecSpace 1) :
    ((NormedSpace.exp (τ • (langevinBlockDrift 1 1).toCLM)) ξ).1 -
      ((NormedSpace.exp (τ • (langevinBlockDrift 1 1).toCLM)) ξ).2 = ξ.1 - ξ.2 := by
  let A : (VecSpace 1 × VecSpace 1) →L[ℝ] (VecSpace 1 × VecSpace 1) :=
    (langevinBlockDrift 1 1).toCLM
  have hA2 : A * A = A := by ext p <;> simp [A]
  obtain ⟨c, hc⟩ := exp_smul_idemp A hA2 τ ξ
  have hAξ : A ξ = (ξ.2, ξ.2) := by
    rw [show A = (langevinBlockDrift 1 1).toCLM from rfl, langevinBlockDrift_toCLM_apply, one_smul]
  change ((NormedSpace.exp (τ • A)) ξ).1 - ((NormedSpace.exp (τ • A)) ξ).2 = ξ.1 - ξ.2
  rw [hc, hAξ]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  abel

private def langevinCounterU (z : KolmogorovGroup (langevinBlockDrift 1 1).toCLM) : ℝ :=
  (z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0) ^ 2

private def langevinCounterU1 (z : KolmogorovGroup (langevinBlockDrift 1 1).toCLM) : ℝ :=
  -2 * (z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0)

private lemma langevinCounter_expYB_invar (τ : ℝ)
    (z : KolmogorovGroup (langevinBlockDrift 1 1).toCLM) :
    ((expYB (langevinBlockDrift 1 1) τ z).ξ.1.ofLp 0 -
      (expYB (langevinBlockDrift 1 1) τ z).ξ.2.ofLp 0) =
      z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0 := by
  have h := congrArg (fun v : VecSpace 1 ↦ v.ofLp 0) (langevin1_expYB_diff_eq τ z.ξ)
  simpa [expYB_ξ] using h

private lemma inLocalIntrinsicHolder_const_le_min (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (hmin : a ≤ min 1 θ) (c : ℝ) :
    InLocalIntrinsicHolder B Ω θ a (fun _ ↦ c) ∧
      ∀ K, localIntrinsicHolderSeminorm B Ω K θ a (fun _ ↦ c) = 0 := by
  let f : KolmogorovGroup B.toCLM → ℝ := fun _ ↦ c
  have hfl : ∀ (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ),
      (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        BddAbove {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
          r = |f (flow τ z) - f z| / |τ| ^ e}) ∧
      ∀ K, sSup {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
        r = |f (flow τ z) - f z| / |τ| ^ e} = 0 := fun flow e ↦
    ⟨fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; simp [f]⟩,
      fun K ↦ le_antisymm
        (Real.sSup_le (by rintro _ ⟨_, _, _, _, _, rfl⟩; simp [f]) le_rfl)
        (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity))⟩
  refine ⟨(inLocalIntrinsicHolder_iff_le_min B Ω hθ ha hmin f).mpr ⟨?_, fun i ↦ ?_⟩, fun K ↦ ?_⟩
  · rw [inLocalYHolder_def]; exact (hfl (expYB B) (a / θ)).1
  · rw [inLocalZHolder_def]; exact (hfl (expZB B (coordBasis i)) a).1
  · rw [localIntrinsicHolderSeminorm_eq_le_min B Ω K hθ ha hmin f, localYHolderSeminorm_def]
    simp only [localZHolderSeminorm_def, (hfl _ _).2 K, Finset.sum_const_zero, add_zero]

private lemma langevinCounter_reg_and_seminorm :
    let B := langevinBlockDrift 1 1
    InLocalIntrinsicHolder B Set.univ 1 (5 / 2) langevinCounterU ∧
    (∀ K : Set (KolmogorovGroup B.toCLM),
      localIntrinsicHolderSeminorm B Set.univ K 1 (5 / 2) langevinCounterU = 0) ∧
    (∀ z : KolmogorovGroup B.toCLM,
      XBiDeriv B 0 langevinCounterU z = 2 * (z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0)) := by
  let B := langevinBlockDrift 1 1
  have hY_u : ∀ z : KolmogorovGroup B.toCLM,
      DifferentiableAt ℝ (fun τ : ℝ ↦ langevinCounterU (expYB B τ z)) 0 ∧
        YBDeriv B langevinCounterU z = 0 := fun z ↦ by
    have hfun : (fun τ : ℝ ↦ langevinCounterU (expYB B τ z)) = fun _ ↦ langevinCounterU z :=
      funext fun τ ↦ by dsimp only [langevinCounterU]; rw [langevinCounter_expYB_invar τ z]
    refine ⟨hfun ▸ differentiableAt_const _, ?_⟩
    rw [YBDeriv_def, hfun, deriv_const]
  have hZ_u : ∀ z : KolmogorovGroup B.toCLM,
      DifferentiableAt ℝ (fun τ : ℝ ↦ langevinCounterU (expZB B (coordBasis 0) τ z)) 0 ∧
        ZBiDeriv B 0 langevinCounterU z = langevinCounterU1 z := fun z ↦ by
    let α₀ : ℝ := z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0
    have hfun : (fun τ : ℝ ↦ langevinCounterU (expZB B (coordBasis 0) τ z)) =
        fun τ ↦ (α₀ - τ) ^ 2 := funext fun τ ↦ by
      simp only [langevinCounterU, expZB_ξ, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply,
        ↓reduceIte, smul_eq_mul, mul_one, α₀]; ring_nf
    have hd : HasDerivAt (fun τ : ℝ ↦ (α₀ - τ) ^ 2) (-2 * α₀) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ α₀ - τ) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub α₀
      have h2 := h1.fun_pow 2
      simpa using h2
    refine ⟨hfun ▸ hd.differentiableAt, ?_⟩
    rw [ZBiDeriv_apply, ZBDeriv_def, hfun, hd.deriv]; rfl
  have hY_u1 : ∀ z : KolmogorovGroup B.toCLM,
      DifferentiableAt ℝ (fun τ : ℝ ↦ langevinCounterU1 (expYB B τ z)) 0 ∧
        YBDeriv B langevinCounterU1 z = 0 := fun z ↦ by
    have hfun : (fun τ : ℝ ↦ langevinCounterU1 (expYB B τ z)) = fun _ ↦ langevinCounterU1 z :=
      funext fun τ ↦ by dsimp only [langevinCounterU1]; rw [langevinCounter_expYB_invar τ z]
    refine ⟨hfun ▸ differentiableAt_const _, ?_⟩
    rw [YBDeriv_def, hfun, deriv_const]
  have hZ_u1 : ∀ z : KolmogorovGroup B.toCLM,
      DifferentiableAt ℝ (fun τ : ℝ ↦ langevinCounterU1 (expZB B (coordBasis 0) τ z)) 0 ∧
        ZBiDeriv B 0 langevinCounterU1 z = 2 := fun z ↦ by
    let α₀ : ℝ := z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0
    have hfun : (fun τ : ℝ ↦ langevinCounterU1 (expZB B (coordBasis 0) τ z)) =
        fun τ ↦ -2 * α₀ + 2 * τ := funext fun τ ↦ by
      simp only [langevinCounterU1, expZB_ξ, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply,
        ↓reduceIte, smul_eq_mul, mul_one, α₀]; ring
    have hd : HasDerivAt (fun τ : ℝ ↦ -2 * α₀ + 2 * τ) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (-2 * α₀)
    refine ⟨hfun ▸ hd.differentiableAt, ?_⟩
    rw [ZBiDeriv_apply, ZBDeriv_def, hfun, hd.deriv]
  have hY0 : YBDeriv B langevinCounterU = 0 := funext fun z ↦ (hY_u z).2
  have hZ0 : ZBiDeriv B 0 langevinCounterU = langevinCounterU1 := funext fun z ↦ (hZ_u z).2
  have hYu1_0 : YBDeriv B langevinCounterU1 = 0 := funext fun z ↦ (hY_u1 z).2
  have hZu1_2 : ZBiDeriv B 0 langevinCounterU1 = fun _ ↦ 2 := funext fun z ↦ (hZ_u1 z).2
  have h2_reg := inLocalIntrinsicHolder_const_le_min B Set.univ zero_lt_one (by norm_num :
    (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ min 1 1) 2
  have hu1_reg : InLocalIntrinsicHolder B Set.univ 1 (3 / 2) langevinCounterU1 := by
    rw [inLocalIntrinsicHolder_iff_gt_max B Set.univ zero_lt_one (by norm_num :
      max (1 : ℝ) 1 < 3 / 2)]
    refine ⟨fun z _ ↦ (hY_u1 z).1, ?_, fun i z _ ↦ ?_, fun i ↦ ?_⟩
    · rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, hYu1_0]
      exact (inLocalIntrinsicHolder_zero B Set.univ zero_lt_one (by norm_num)).1
    · obtain rfl := Fin.eq_zero i; exact (hZ_u1 z).1
    · obtain rfl := Fin.eq_zero i
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, hZu1_2]
      exact h2_reg.1
  have hu_reg : InLocalIntrinsicHolder B Set.univ 1 (5 / 2) langevinCounterU := by
    rw [inLocalIntrinsicHolder_iff_gt_max B Set.univ zero_lt_one (by norm_num :
      max (1 : ℝ) 1 < 5 / 2)]
    refine ⟨fun z _ ↦ (hY_u z).1, ?_, fun i z _ ↦ ?_, fun i ↦ ?_⟩
    · rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, hY0]
      exact (inLocalIntrinsicHolder_zero B Set.univ zero_lt_one (by norm_num)).1
    · obtain rfl := Fin.eq_zero i; exact (hZ_u z).1
    · obtain rfl := Fin.eq_zero i
      rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, hZ0]
      exact hu1_reg
  have hsem : ∀ K : Set (KolmogorovGroup B.toCLM),
      localIntrinsicHolderSeminorm B Set.univ K 1 (5 / 2) langevinCounterU = 0 := fun K ↦ by
    rw [localIntrinsicHolderSeminorm_eq_gt_max B Set.univ K zero_lt_one (by norm_num :
        max (1 : ℝ) 1 < 5 / 2),
      show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, hY0,
      ((inLocalIntrinsicHolder_zero B Set.univ zero_lt_one (by norm_num)).2 K).1, zero_add,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hZ0,
      localIntrinsicHolderSeminorm_eq_gt_max B Set.univ K zero_lt_one (by norm_num :
        max (1 : ℝ) 1 < 3 / 2),
      show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, hYu1_0,
      ((inLocalIntrinsicHolder_zero B Set.univ zero_lt_one (by norm_num)).2 K).1, zero_add,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hZu1_2, h2_reg.2 K]
  have hX : ∀ z : KolmogorovGroup B.toCLM,
      XBiDeriv B 0 langevinCounterU z = 2 * (z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0) := fun z ↦ by
    let α₀ : ℝ := z.ξ.1.ofLp 0 - z.ξ.2.ofLp 0
    have hfun : (fun τ : ℝ ↦ langevinCounterU (expXB B (coordBasis 0) τ z)) =
        fun τ ↦ (α₀ + τ) ^ 2 := funext fun τ ↦ by
      simp only [langevinCounterU, expXB_ξ, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply,
        ↓reduceIte, smul_eq_mul, mul_one, α₀]; ring_nf
    have hd : HasDerivAt (fun τ : ℝ ↦ (α₀ + τ) ^ 2) (2 * α₀) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ α₀ + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add α₀
      have h2 := h1.fun_pow 2
      simpa using h2
    rw [XBiDeriv_apply, XBDeriv_def, hfun, hd.deriv]
  exact ⟨hu_reg, hsem, hX⟩

private lemma partialXB_single0_d1 (B : BlockDrift 1) (f : KolmogorovGroup B.toCLM → ℝ) :
    partialXB B (fun _ : Fin 1 ↦ 1) f = XBiDeriv B 0 f := by
  ext z; rw [partialXB_apply, List.finRange_succ, List.finRange_zero]; rfl

/-- Erratum 2 (Section `5`, Theorem `th:main_loc`, Part 1): for the viscous Langevin drift
$B = \mathrm{langevinBlockDrift}(1, 1)$ ($B_{22} = I_1 \ne 0$), connected open $\Omega$, bounded
connected open $\Omega_0$, $K = \overline{\Omega_0} \subseteq \Omega$, and
$u(t, x, v) = (x_0 - v_0)^2 \in C^{5/2}(\Omega)$, $\|u\|_{C^{5/2}(K)} = 0$ while
$\|X_{B, 0} u\|_{C^{1/2}(K)} > 0$, refuting the literal homogeneous-seminorm estimate in
Theorem `16` (`th:main_loc`). -/
theorem erratum_th_main_loc_part1_counterexample :
    ∃ (B : BlockDrift 1) (_hB : B.NonDegenerate)
      (Ω Ω₀ K : Set (KolmogorovGroup B.toCLM)) (_hΩ : IsOpen Ω) (_hΩc : IsConnected Ω)
      (_hΩ₀o : IsOpen Ω₀) (_hΩ₀c : IsConnected Ω₀) (_hK_eq : K = closure Ω₀)
      (_hK : IsCompact K) (_hKne : K.Nonempty) (_hKΩ : K ⊆ Ω)
      (θ α : ℝ) (_hθ : 0 < θ) (_hα : 0 < α)
      (u : KolmogorovGroup B.toCLM → ℝ) (_hu : InLocalIntrinsicHolder B Ω θ α u)
      (k : ℕ) (γ β : Fin 1 → ℕ) (_hdeg : homDeg θ k γ β < α),
      ∀ C : ℝ, C * localIntrinsicHolderSeminorm B Ω K θ α u <
        localIntrinsicHolderSeminorm B Ω K θ (α - homDeg θ k γ β)
          (mixedDerivB B k γ β u) := by
  let B := langevinBlockDrift 1 1
  have hB : B.NonDegenerate := langevinBlockDrift_nonDegenerate 1 1
  obtain ⟨hu_reg, hsem_zero, hX_eq⟩ := langevinCounter_reg_and_seminorm
  let e := homeomorphProdKolmogorovGroup B.toCLM
  let Ω₀ : Set (KolmogorovGroup B.toCLM) := e.symm '' Metric.ball (e 1) 1
  let K : Set (KolmogorovGroup B.toCLM) := closure Ω₀
  have hΩc : IsConnected (Set.univ : Set (KolmogorovGroup B.toCLM)) := by
    rw [← e.symm.surjective.range_eq, ← Set.image_univ]
    exact isConnected_univ.image e.symm e.symm.continuous.continuousOn
  have hΩ₀o : IsOpen Ω₀ := e.symm.isOpenMap _ Metric.isOpen_ball
  have hΩ₀c : IsConnected Ω₀ :=
    ((convex_ball (e 1) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)).image
      e.symm e.symm.continuous.continuousOn
  have hK_im : K = e.symm '' Metric.closedBall (e 1) 1 := by
    dsimp only [K]; rw [← e.symm.image_closure, closure_ball (e 1) one_ne_zero]
  have hKc : IsCompact K := by
    rw [hK_im]; exact (isCompact_closedBall (e 1) 1).image e.symm.continuous
  have h1K : (1 : KolmogorovGroup B.toCLM) ∈ K :=
    subset_closure ⟨e 1, Metric.mem_ball_self zero_lt_one, e.symm_apply_apply 1⟩
  have hKne : K.Nonempty := ⟨1, h1K⟩
  let γ : Fin 1 → ℕ := fun _ ↦ 1
  have hdeg : homDeg (1 : ℝ) 0 γ 0 < 5 / 2 := by
    simp [homDeg_apply, multiNorm_apply, γ]; norm_num
  have hmd_eq : mixedDerivB B 0 γ 0 langevinCounterU = XBiDeriv B 0 langevinCounterU := by
    ext z; rw [mixedDerivB_apply, iterYBDeriv_zero, partialVB_zero_idx, partialXB_single0_d1]
  have hdeg_eq : (5 / 2 : ℝ) - homDeg 1 0 γ 0 = 1 / 2 := by
    simp [homDeg_apply, multiNorm_apply, γ]; norm_num
  refine ⟨B, hB, Set.univ, Ω₀, K, isOpen_univ, hΩc, hΩ₀o, hΩ₀c, rfl,
    hKc, hKne, Set.subset_univ _, 1, 5 / 2, zero_lt_one, by norm_num, langevinCounterU, hu_reg,
    0, γ, 0, hdeg, fun C ↦ ?_⟩
  rw [hsem_zero K, mul_zero, hmd_eq, hdeg_eq]
  have hchar := (localIntrinsicHolder_characterization hB isOpen_univ zero_lt_one (by norm_num :
    (0 : ℝ) < 5 / 2))
  obtain ⟨_, _, hcs⟩ := hchar
  obtain ⟨_, hmd_reg, _⟩ := hcs hu_reg 0 γ 0 hdeg
  rw [hmd_eq, hdeg_eq] at hmd_reg
  have hz_reg := ((inLocalIntrinsicHolder_iff_le_min B Set.univ zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ min 1 1)
    (XBiDeriv B 0 langevinCounterU)).mp hmd_reg).2 0
  rw [inLocalZHolder_def] at hz_reg
  have hbdd := hz_reg K hKc hKne (Set.subset_univ _)
  have hExit : domainExitRadius B Set.univ K = 1 := domainExitRadius_univ B hKne
  have hq_mem : |XBiDeriv B 0 langevinCounterU (expZB B (coordBasis 0) (1 / 2) 1) -
        XBiDeriv B 0 langevinCounterU 1| / |(1 / 2 : ℝ)| ^ (1 / 2 : ℝ) ∈
      {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧
        |τ| < domainExitRadius B Set.univ K ∧
        r = |XBiDeriv B 0 langevinCounterU (expZB B (coordBasis 0) τ z) -
          XBiDeriv B 0 langevinCounterU z| / |τ| ^ (1 / 2 : ℝ)} :=
    ⟨1, h1K, 1 / 2, by norm_num, by rw [hExit]; norm_num, rfl⟩
  have hnum : |XBiDeriv B 0 langevinCounterU (expZB B (coordBasis 0) (1 / 2) 1) -
      XBiDeriv B 0 langevinCounterU 1| = 1 := by
    rw [hX_eq, hX_eq]; simp [expZB_ξ, coordBasis_apply]
  have hpos_mem : 0 < |XBiDeriv B 0 langevinCounterU (expZB B (coordBasis 0) (1 / 2) 1) -
      XBiDeriv B 0 langevinCounterU 1| / |(1 / 2 : ℝ)| ^ (1 / 2 : ℝ) := by
    rw [hnum]; positivity
  have hZ_pos : 0 < localZHolderSeminorm B Set.univ K 0 (1 / 2)
      (XBiDeriv B 0 langevinCounterU) := by
    rw [localZHolderSeminorm_def]
    exact hpos_mem.trans_le (le_csSup hbdd hq_mem)
  rw [localIntrinsicHolderSeminorm_eq_le_min B Set.univ K zero_lt_one (by norm_num :
    (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ min 1 1)]
  rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
  linarith [localYHolderSeminorm_nonneg B Set.univ K 1 (1 / 2) (XBiDeriv B 0 langevinCounterU),
    hZ_pos]

/-- Erratum 2 (Section `5`, Theorem `th:main_loc`, Part 2): for the same Langevin drift
$B = \mathrm{langevinBlockDrift}(1, 1)$, connected open $\Omega$, and
$u(t, x, v) = (x_0 - v_0)^2$, on every open neighborhood $U$ of $1$ and every $\Omega_0$,
$T_{5/2} u(1; z) = 0$ along spatial perturbations $z = (0, (\varepsilon e_0, 0)) \in U$ while
$u(z) = \varepsilon^2 > 0$ and $\|u\|_{C^{5/2}(\overline{\Omega_0})} = 0$, refuting the literal
homogeneous-seminorm Taylor bound in Theorem `16` (`th:main_loc`). -/
theorem erratum_th_main_loc_taylor_counterexample :
    ∃ (B : BlockDrift 1) (_hB : B.NonDegenerate)
      (Ω : Set (KolmogorovGroup B.toCLM)) (_hΩ : IsOpen Ω) (_hΩc : IsConnected Ω)
      (ζ₀ : KolmogorovGroup B.toCLM) (_hζ₀ : ζ₀ ∈ Ω)
      (θ α : ℝ) (_hθ : 0 < θ) (_hα : 0 < α)
      (u : KolmogorovGroup B.toCLM → ℝ) (_hu : InLocalIntrinsicHolder B Ω θ α u),
      ∀ (U Ω₀ : Set (KolmogorovGroup B.toCLM)), IsOpen U → ζ₀ ∈ U → ∀ c : ℝ,
        ∃ z₀ ∈ U, ∃ z ∈ U,
          c * localIntrinsicHolderSeminorm B Ω (closure Ω₀) θ α u *
              quasiDistB θ B z z₀ ^ α <
            |u z - intrinsicTaylorPolyB B θ α u z₀ z| := by
  let B := langevinBlockDrift 1 1
  have hB : B.NonDegenerate := langevinBlockDrift_nonDegenerate 1 1
  obtain ⟨hu_reg, hsem_zero, hX_eq⟩ := langevinCounter_reg_and_seminorm
  let e := homeomorphProdKolmogorovGroup B.toCLM
  have hΩc : IsConnected (Set.univ : Set (KolmogorovGroup B.toCLM)) := by
    rw [← e.symm.surjective.range_eq, ← Set.image_univ]
    exact isConnected_univ.image e.symm e.symm.continuous.continuousOn
  refine ⟨B, hB, Set.univ, isOpen_univ, hΩc, 1, Set.mem_univ 1, 1, 5 / 2,
    zero_lt_one, by norm_num, langevinCounterU, hu_reg, fun U Ω₀ hU h1U c ↦ ?_⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp (e.isOpenMap U hU) (e 1) ⟨1, h1U, rfl⟩
  let ε : ℝ := r / 2
  have hε : 0 < ε := by positivity
  let z : KolmogorovGroup B.toCLM := ⟨0, (EuclideanSpace.single 0 ε, 0)⟩
  have hz_U : z ∈ U := by
    have hmem : e z ∈ Metric.ball (e 1) r := by
      rw [Metric.mem_ball, homeomorphProdKolmogorovGroup_apply, homeomorphProdKolmogorovGroup_apply,
        Prod.dist_eq, Real.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      change max |0 - 0|
        (max ‖EuclideanSpace.single (0 : Fin 1) ε - 0‖ ‖(0 : VecSpace 1) - 0‖) < r
      have hsingle : ‖EuclideanSpace.single (0 : Fin 1) ε‖ = ε := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq hε.le]
      simp only [sub_zero, abs_zero, norm_zero]
      rw [hsingle, max_eq_left hε.le, max_eq_right hε.le]
      dsimp [ε]; linarith
    obtain ⟨w, hwU, hwe⟩ := hr_ball hmem
    rwa [e.injective hwe] at hwU
  have hT_zero : intrinsicTaylorPolyB B 1 (5 / 2) langevinCounterU 1 z = 0 := by
    rw [intrinsicTaylorPolyB_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨zero_lt_one, by norm_num⟩ h]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    split_ifs with hdeg
    · have hinv : ((1 : KolmogorovGroup B.toCLM)⁻¹ * z) = z := by rw [inv_one, one_mul]
      rw [hinv]
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hβ0 : β = 0
        · subst hβ0
          have hγ01 : γ 0 = 0 ∨ γ 0 = 1 := by
            simp only [homDeg_apply, multiNorm_apply, Finset.univ_unique, Finset.sum_singleton,
              Fin.default_eq_zero, Nat.cast_zero, mul_zero, zero_add] at hdeg
            have hlt : 2 * (γ 0 : ℝ) < 5 / 2 := by linarith
            have h2 : 2 * γ 0 < 3 := by
              by_contra hge; push Not at hge
              have : (3 : ℝ) ≤ ((2 * γ 0 : ℕ) : ℝ) := by exact_mod_cast hge
              push_cast at this; linarith
            omega
          rcases hγ01 with h0 | h1
          · have hγz : γ = 0 := funext fun i ↦ by rw [Fin.eq_zero i, h0]; rfl
            subst hγz
            have hu1 : langevinCounterU 1 = 0 := by simp [langevinCounterU]
            rw [mixedDerivB_apply, iterYBDeriv_zero, partialVB_zero_idx, partialXB_zero_idx, hu1]
            simp
          · have hγo : γ = fun _ : Fin 1 ↦ 1 := funext fun i ↦ by rw [Fin.eq_zero i, h1]
            subst hγo
            have hX1 : XBiDeriv B 0 langevinCounterU 1 = 0 := by rw [hX_eq]; simp
            rw [mixedDerivB_apply, iterYBDeriv_zero, partialVB_zero_idx, partialXB_single0_d1,
              hX1]
            simp
        · obtain ⟨j, hj⟩ : ∃ j : Fin 1, β j ≠ 0 := by
            by_contra ha; push Not at ha; exact hβ0 (funext ha)
          obtain rfl := Fin.eq_zero j
          have hmp : multiPow z.ξ.2 β = 0 := by
            rw [multiPow_apply, Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
            simp [z, zero_pow hj]
          rw [hmp]; ring
      · simp [z, zero_pow hk0]
    · rfl
  refine ⟨1, h1U, z, hz_U, ?_⟩
  rw [hsem_zero (closure Ω₀), mul_zero, zero_mul, hT_zero, sub_zero]
  have huz : langevinCounterU z = ε ^ 2 := by simp [langevinCounterU, z]
  rw [huz, abs_of_pos (sq_pos_of_pos hε)]
  exact sq_pos_of_pos hε

/-- Non-vacuity witness with $B_{22} \neq 0$: $B = \mathrm{langevinBlockDrift}(1, 1)$ satisfies
$B.\mathrm{NonDegenerate}$ and $B_{22} \neq 0$, and $u(t, x, v) = (x_0 - v_0)^2$ lies in
$C^{5/2}(\mathbb{R}^3)$ with strictly positive inhomogeneous norm on
$K = \{\langle 0, (e_0, 0) \rangle\}$. -/
theorem exists_nontrivial_inLocalIntrinsicHolder_langevin :
    let B := langevinBlockDrift 1 1
    let K : Set (KolmogorovGroup B.toCLM) := {⟨0, (EuclideanSpace.single 0 1, 0)⟩}
    B.NonDegenerate ∧ B.B₂₂ ≠ 0 ∧ IsCompact K ∧ K.Nonempty ∧
      ∃ u : KolmogorovGroup B.toCLM → ℝ,
        InLocalIntrinsicHolder B Set.univ 1 (5 / 2) u ∧
        0 < localInhomogeneousNorm B Set.univ K 1 (5 / 2) u := by
  let B := langevinBlockDrift 1 1
  let z₀ : KolmogorovGroup B.toCLM := ⟨0, (EuclideanSpace.single 0 1, 0)⟩
  let K : Set (KolmogorovGroup B.toCLM) := {z₀}
  have hB22 : B.B₂₂ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) (EuclideanSpace.single 0 1)
    simp [B] at this
  have hu_reg := langevinCounter_reg_and_seminorm.1
  have hcont : ContinuousOn langevinCounterU K :=
    continuousOn_of_inLocalIntrinsicHolder (langevinBlockDrift_nonDegenerate 1 1) isOpen_univ
      zero_lt_one (by norm_num) hu_reg |>.mono (Set.subset_univ K)
  have h1 : (1 : ℝ) ≤ localInhomogeneousNorm B Set.univ K 1 (5 / 2) langevinCounterU := by
    have hpt := abs_le_localInhomogeneousNorm (Ω := Set.univ) isCompact_singleton
      zero_lt_one (by norm_num : (0 : ℝ) < 5 / 2) hcont (Set.mem_singleton z₀)
    have hval : |langevinCounterU z₀| = 1 := by simp [langevinCounterU, z₀]
    rwa [hval] at hpt
  exact ⟨langevinBlockDrift_nonDegenerate 1 1, hB22, isCompact_singleton,
    Set.singleton_nonempty z₀, langevinCounterU, hu_reg, by linarith⟩

private def homCounterB : BlockDrift 1 where
  B₁₁ := 0
  B₁₂ := ((1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (VecSpace 1))
  B₂₁ := 0
  B₂₂ := 0

private lemma homCounterB_nonDegenerate : homCounterB.NonDegenerate := by
  rw [BlockDrift.nonDegenerate_def]
  have htop : LinearMap.range homCounterB.B₁₂.toLinearMap = ⊤ := by
    rw [eq_top_iff]; intro v _
    refine ⟨(10 : ℝ) • v, ?_⟩
    change ((1 / 10 : ℝ) • ContinuousLinearMap.id ℝ (VecSpace 1)) ((10 : ℝ) • v) = v
    simp [smul_smul]
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

private lemma homCounterB_expYB (τ : ℝ) (z : KolmogorovGroup homCounterB.toCLM) :
    expYB homCounterB τ z = ⟨z.t + τ, (z.ξ.1 + ((1 / 10 : ℝ) * τ) • z.ξ.2, z.ξ.2)⟩ := by
  have hsq : homCounterB.toCLM ^ 2 = 0 :=
    ContinuousLinearMap.ext fun p ↦ by simp [pow_two, BlockDrift.toCLM_apply, homCounterB]
  have hexp : NormedSpace.exp (τ • homCounterB.toCLM) = 1 + τ • homCounterB.toCLM := by
    have hsum : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((τ • homCounterB.toCLM) ^ n)) := by
      refine Summable.of_norm_bounded_eventually_nat
        (Real.summable_pow_div_factorial ‖τ • homCounterB.toCLM‖)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hn) (by positivity)
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (τ • homCounterB.toCLM)]
    have hsplit := hsum.sum_add_tsum_nat_add 2
    have hterm : ∀ n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • ((τ • homCounterB.toCLM) ^ (n + 2)) =
        0 := fun n ↦ by
      have hpow : homCounterB.toCLM ^ (n + 2) = 0 := by
        rw [add_comm, pow_add, hsq, zero_mul]
      rw [smul_pow, hpow, smul_zero, smul_zero]
    have hrest : (∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • ((τ • homCounterB.toCLM) ^ (n + 2))) =
        0 := (tsum_congr hterm).trans tsum_zero
    rw [← hsplit, hrest, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [expYB_def, hexp]
  congr 1
  ext <;> simp [BlockDrift.toCLM_apply, homCounterB, smul_smul, mul_comm]

private def homCounterU (z : KolmogorovGroup homCounterB.toCLM) : ℝ :=
  (z.ξ.1.ofLp 0) ^ 2

/-- For arbitrary invertible $B_{12}$ with $B_{11} = B_{21} = B_{22} = 0$, the literal constant-$1$
homogeneous seminorm inequality of `th:main_loc` (`eq:maintheorem_part1_loc`) fails when
$B_{12} \neq I_d$: for $d = 1$, $B_{12} = \frac{1}{10} I_1$, $\vartheta = 1$, $\alpha = 5/2$,
$K = \{\langle 0, (0, e_0) \rangle\}$, and $u(t, x, v) = x_0^2$, we have
$\|u\|_{C^{5/2}(K)} \le \frac{8}{100} < \frac{10}{100} \le \|X_{B, 0} u\|_{C^{1/2}(K)}$,
confirming that the drift-dependent constant $C \ge 1$ in
`localIntrinsicHolder_homogeneous_characterization` is strictly needed whenever $B_{12} \neq I_d$.
-/
theorem erratum_th_main_loc_const_one_B12_counterexample :
    ∃ (B : BlockDrift 1) (_hB : B.NonDegenerate)
      (_h11 : B.B₁₁ = 0) (_h21 : B.B₂₁ = 0) (_h22 : B.B₂₂ = 0)
      (Ω K : Set (KolmogorovGroup B.toCLM)) (_hΩ : IsOpen Ω)
      (_hK : IsCompact K) (_hKne : K.Nonempty) (_hKΩ : K ⊆ Ω)
      (θ α : ℝ) (_hθ : 0 < θ) (_hα : 0 < α)
      (u : KolmogorovGroup B.toCLM → ℝ) (_hu : InLocalIntrinsicHolder B Ω θ α u)
      (k : ℕ) (γ β : Fin 1 → ℕ) (_hdeg : homDeg θ k γ β < α),
      localIntrinsicHolderSeminorm B Ω K θ α u <
        localIntrinsicHolderSeminorm B Ω K θ (α - homDeg θ k γ β) (mixedDerivB B k γ β u) := by
  let B := homCounterB
  let z₀ : KolmogorovGroup B.toCLM := ⟨0, (0, EuclideanSpace.single 0 1)⟩
  let K : Set (KolmogorovGroup B.toCLM) := {z₀}
  let c : ℝ := 1 / 10
  let u1 : KolmogorovGroup B.toCLM → ℝ := fun z ↦ 2 * c * z.ξ.1.ofLp 0 * z.ξ.2.ofLp 0
  let u2 : KolmogorovGroup B.toCLM → ℝ := fun z ↦ 2 * c ^ 2 * (z.ξ.2.ofLp 0) ^ 2
  let u3 : KolmogorovGroup B.toCLM → ℝ := fun z ↦ 2 * c * z.ξ.1.ofLp 0
  have hYu : ∀ z, YBDifferentiableAt B homCounterU z ∧ YBDeriv B homCounterU z = u1 z := fun z ↦ by
    have hfun : (fun τ : ℝ ↦ homCounterU (expYB B τ z)) =
        fun τ ↦ (z.ξ.1.ofLp 0 + c * τ * z.ξ.2.ofLp 0) ^ 2 := funext fun τ ↦ by
      dsimp only [B, homCounterU]
      rw [homCounterB_expYB]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c]
    have hd : HasDerivAt (fun τ : ℝ ↦ (z.ξ.1.ofLp 0 + c * τ * z.ξ.2.ofLp 0) ^ 2) (u1 z) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ z.ξ.1.ofLp 0 + (c * z.ξ.2.ofLp 0) * τ)
          (c * z.ξ.2.ofLp 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c * z.ξ.2.ofLp 0)).const_add
          (z.ξ.1.ofLp 0)
      have hpow := hlin.fun_pow 2
      have heq_f : (fun τ : ℝ ↦ (z.ξ.1.ofLp 0 + c * τ * z.ξ.2.ofLp 0) ^ 2) =
          (fun τ ↦ (z.ξ.1.ofLp 0 + (c * z.ξ.2.ofLp 0) * τ) ^ 2) := funext fun τ ↦ by ring
      rw [heq_f]
      convert hpow using 1
      simp only [mul_zero, add_zero, u1]; ring
    refine ⟨(yBDifferentiableAt_def B homCounterU z).mpr (hfun ▸ hd.differentiableAt), ?_⟩
    rw [YBDeriv_def, hfun, hd.deriv]
  have hZu : ∀ z, ZBiDifferentiableAt B 0 homCounterU z ∧ ZBiDeriv B 0 homCounterU z = 0 :=
    fun z ↦ by
      have hfun : (fun τ : ℝ ↦ homCounterU (expZB B (coordBasis 0) τ z)) = fun _ ↦ homCounterU z :=
        funext fun τ ↦ by simp [homCounterU, expZB_ξ]
      refine ⟨(zBiDifferentiableAt_def B 0 homCounterU z).mpr
        (hfun ▸ differentiableAt_const (homCounterU z)), ?_⟩
      rw [ZBiDeriv_apply, ZBDeriv_def, hfun, deriv_const]
  have hYu1 : ∀ z, YBDifferentiableAt B u1 z ∧ YBDeriv B u1 z = u2 z := fun z ↦ by
    have hfun : (fun τ : ℝ ↦ u1 (expYB B τ z)) =
        fun τ ↦ 2 * c * z.ξ.1.ofLp 0 * z.ξ.2.ofLp 0 + 2 * c ^ 2 * (z.ξ.2.ofLp 0) ^ 2 * τ :=
      funext fun τ ↦ by
        dsimp only [B, u1]
        rw [homCounterB_expYB]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c]; ring
    have hd : HasDerivAt
        (fun τ : ℝ ↦ 2 * c * z.ξ.1.ofLp 0 * z.ξ.2.ofLp 0 + 2 * c ^ 2 * (z.ξ.2.ofLp 0) ^ 2 * τ)
        (u2 z) 0 := by
      simpa [u2] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c ^ 2 * (z.ξ.2.ofLp 0) ^ 2)).const_add
          (2 * c * z.ξ.1.ofLp 0 * z.ξ.2.ofLp 0)
    refine ⟨(yBDifferentiableAt_def B u1 z).mpr (hfun ▸ hd.differentiableAt), ?_⟩
    rw [YBDeriv_def, hfun, hd.deriv]
  have hZu1 : ∀ z, ZBiDifferentiableAt B 0 u1 z ∧ ZBiDeriv B 0 u1 z = u3 z := fun z ↦ by
    have hfun : (fun τ : ℝ ↦ u1 (expZB B (coordBasis 0) τ z)) =
        fun τ ↦ 2 * c * z.ξ.1.ofLp 0 * z.ξ.2.ofLp 0 + 2 * c * z.ξ.1.ofLp 0 * τ :=
      funext fun τ ↦ by
        simp only [u1, expZB_ξ, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte,
          smul_eq_mul, mul_one]; ring
    have hd : HasDerivAt
        (fun τ : ℝ ↦ 2 * c * z.ξ.1.ofLp 0 * z.ξ.2.ofLp 0 + 2 * c * z.ξ.1.ofLp 0 * τ)
        (u3 z) 0 := by
      simpa [u3] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c * z.ξ.1.ofLp 0)).const_add
          (2 * c * z.ξ.1.ofLp 0 * z.ξ.2.ofLp 0)
    refine ⟨(zBiDifferentiableAt_def B 0 u1 z).mpr (hfun ▸ hd.differentiableAt), ?_⟩
    rw [ZBiDeriv_apply, ZBDeriv_def, hfun, hd.deriv]
  have hYu_eq : YBDeriv B homCounterU = u1 := funext fun z ↦ (hYu z).2
  have hZu_eq : ZBiDeriv B 0 homCounterU = 0 := funext fun z ↦ (hZu z).2
  have hYu1_eq : YBDeriv B u1 = u2 := funext fun z ↦ (hYu1 z).2
  have hZu1_eq : ZBiDeriv B 0 u1 = u3 := funext fun z ↦ (hZu1 z).2
  have hExit : domainExitRadius B Set.univ K = 1 :=
    domainExitRadius_univ B (Set.singleton_nonempty z₀)
  have hbdd_u2Y : InLocalYHolder B Set.univ 1 (1 / 2) u2 ∧
      localYHolderSeminorm B Set.univ K 1 (1 / 2) u2 = 0 := by
    have hfl : ∀ K' : Set (KolmogorovGroup B.toCLM),
        {r : ℝ | ∃ z ∈ K', ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Set.univ K' ∧
          r = |u2 (expYB B τ z) - u2 z| / |τ| ^ ((1 / 2 : ℝ) / 1)} ⊆ {0} := by
      rintro K' _ ⟨z, _, τ, _, _, rfl⟩
      dsimp only [B, u2]; rw [homCounterB_expYB]; simp
    refine ⟨(inLocalYHolder_def B Set.univ 1 (1 / 2) u2).mpr fun K' _ _ _ ↦
        ⟨0, fun r hr ↦ by rw [Set.mem_singleton_iff.mp (hfl K' hr)]⟩, ?_⟩
    rw [localYHolderSeminorm_def]
    exact le_antisymm (Real.sSup_le (fun r hr ↦ by rw [Set.mem_singleton_iff.mp (hfl K hr)]) le_rfl)
      (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity))
  have hbdd_u2Z : InLocalZHolder B Set.univ 0 (1 / 2) u2 ∧
      localZHolderSeminorm B Set.univ K 0 (1 / 2) u2 ≤ 6 * c ^ 2 := by
    have hdiff : ∀ z : KolmogorovGroup B.toCLM, ∀ τ : ℝ,
        |u2 (expZB B (coordBasis 0) τ z) - u2 z| =
          2 * c ^ 2 * |τ| * |2 * z.ξ.2.ofLp 0 + τ| := fun z τ ↦ by
      have heq : u2 (expZB B (coordBasis 0) τ z) - u2 z =
          2 * c ^ 2 * τ * (2 * z.ξ.2.ofLp 0 + τ) := by
        simp only [u2, expZB_ξ, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte,
          smul_eq_mul, mul_one]; ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2)]
    have hbdd : InLocalZHolder B Set.univ 0 (1 / 2) u2 := by
      rw [inLocalZHolder_def]
      intro K' hK' hK'ne _
      have hξ := hK'.bddAbove_image (continuous_kolmogorovGroup_ξ B.toCLM).continuousOn.norm
      let M : ℝ := sSup ((fun z : KolmogorovGroup B.toCLM ↦ ‖z.ξ‖) '' K')
      refine ⟨2 * c ^ 2 * (2 * M + 1), ?_⟩
      rintro r ⟨z, hz, τ, hτ0, hτlt, rfl⟩
      have hτ1 : |τ| ≤ 1 := hτlt.le.trans (domainExitRadius_univ B hK'ne).le
      have hv_le : |z.ξ.2.ofLp 0| ≤ M :=
        ((PiLp.norm_apply_le z.ξ.2 0).trans (norm_snd_le z.ξ)).trans (le_csSup hξ ⟨z, hz, rfl⟩)
      have hfac1 : |2 * z.ξ.2.ofLp 0 + τ| ≤ 2 * M + 1 :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos two_pos]; linarith)
      have htau_half : |τ| / |τ| ^ (1 / 2 : ℝ) ≤ 1 := by
        rw [div_le_one (Real.rpow_pos_of_pos hτ0 _)]
        calc |τ| = |τ| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |τ| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
      rw [hdiff z τ]
      calc 2 * c ^ 2 * |τ| * |2 * z.ξ.2.ofLp 0 + τ| / |τ| ^ (1 / 2 : ℝ)
          = 2 * c ^ 2 * ((|τ| / |τ| ^ (1 / 2 : ℝ)) * |2 * z.ξ.2.ofLp 0 + τ|) := by ring
        _ ≤ 2 * c ^ 2 * (1 * (2 * M + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul htau_half hfac1 (abs_nonneg _) zero_le_one)
            (by positivity)
        _ = 2 * c ^ 2 * (2 * M + 1) := by ring
    refine ⟨hbdd, ?_⟩
    rw [localZHolderSeminorm_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro r ⟨z, hz, τ, hτ0, hτlt, rfl⟩
    rw [Set.mem_singleton_iff.mp hz]
    have hz0v : z₀.ξ.2.ofLp 0 = 1 := by simp [z₀]
    have hτ1 : |τ| ≤ 1 := hτlt.le.trans hExit.le
    have hfac1 : |2 * z₀.ξ.2.ofLp 0 + τ| ≤ 3 :=
      (abs_add_le _ _).trans (by rw [hz0v]; norm_num; linarith)
    have htau_half : |τ| / |τ| ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hτ0 _)]
      calc |τ| = |τ| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |τ| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
    rw [hdiff z₀ τ]
    calc 2 * c ^ 2 * |τ| * |2 * z₀.ξ.2.ofLp 0 + τ| / |τ| ^ (1 / 2 : ℝ)
        = 2 * c ^ 2 * ((|τ| / |τ| ^ (1 / 2 : ℝ)) * |2 * z₀.ξ.2.ofLp 0 + τ|) := by ring
      _ ≤ 2 * c ^ 2 * (1 * 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul htau_half hfac1 (abs_nonneg _) zero_le_one)
          (by positivity)
      _ = 6 * c ^ 2 := by ring
  have hbdd_u3Y : InLocalYHolder B Set.univ 1 (1 / 2) u3 ∧
      localYHolderSeminorm B Set.univ K 1 (1 / 2) u3 ≤ 2 * c ^ 2 := by
    have hdiff : ∀ z : KolmogorovGroup B.toCLM, ∀ τ : ℝ,
        |u3 (expYB B τ z) - u3 z| = 2 * c ^ 2 * |τ| * |z.ξ.2.ofLp 0| := fun z τ ↦ by
      have heq : u3 (expYB B τ z) - u3 z = 2 * c ^ 2 * τ * z.ξ.2.ofLp 0 := by
        dsimp only [B, u3]; rw [homCounterB_expYB]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c]; ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2)]
    have hbdd : InLocalYHolder B Set.univ 1 (1 / 2) u3 := by
      rw [inLocalYHolder_def]
      intro K' hK' hK'ne _
      have hξ := hK'.bddAbove_image (continuous_kolmogorovGroup_ξ B.toCLM).continuousOn.norm
      let M : ℝ := sSup ((fun z : KolmogorovGroup B.toCLM ↦ ‖z.ξ‖) '' K')
      refine ⟨2 * c ^ 2 * M, ?_⟩
      rintro r ⟨z, hz, τ, hτ0, hτlt, rfl⟩
      have hτ1 : |τ| ≤ 1 := hτlt.le.trans (domainExitRadius_univ B hK'ne).le
      have hv_le : |z.ξ.2.ofLp 0| ≤ M :=
        ((PiLp.norm_apply_le z.ξ.2 0).trans (norm_snd_le z.ξ)).trans (le_csSup hξ ⟨z, hz, rfl⟩)
      have htau_half : |τ| / |τ| ^ ((1 / 2 : ℝ) / 1) ≤ 1 := by
        rw [div_one, div_le_one (Real.rpow_pos_of_pos hτ0 _)]
        calc |τ| = |τ| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |τ| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
      rw [hdiff z τ]
      calc 2 * c ^ 2 * |τ| * |z.ξ.2.ofLp 0| / |τ| ^ ((1 / 2 : ℝ) / 1)
          = 2 * c ^ 2 * ((|τ| / |τ| ^ ((1 / 2 : ℝ) / 1)) * |z.ξ.2.ofLp 0|) := by ring
        _ ≤ 2 * c ^ 2 * (1 * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul htau_half hv_le (abs_nonneg _) zero_le_one)
            (by positivity)
        _ = 2 * c ^ 2 * M := by ring
    refine ⟨hbdd, ?_⟩
    rw [localYHolderSeminorm_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro r ⟨z, hz, τ, hτ0, hτlt, rfl⟩
    rw [Set.mem_singleton_iff.mp hz]
    have hz0v : z₀.ξ.2.ofLp 0 = 1 := by simp [z₀]
    have hτ1 : |τ| ≤ 1 := hτlt.le.trans hExit.le
    have htau_half : |τ| / |τ| ^ ((1 / 2 : ℝ) / 1) ≤ 1 := by
      rw [div_one, div_le_one (Real.rpow_pos_of_pos hτ0 _)]
      calc |τ| = |τ| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |τ| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
    rw [hdiff z₀ τ, hz0v, abs_one, mul_one]
    calc 2 * c ^ 2 * |τ| / |τ| ^ ((1 / 2 : ℝ) / 1)
        = 2 * c ^ 2 * (|τ| / |τ| ^ ((1 / 2 : ℝ) / 1)) := by ring
      _ ≤ 2 * c ^ 2 * 1 := mul_le_mul_of_nonneg_left htau_half (by positivity)
      _ = 2 * c ^ 2 := mul_one _
  have hbdd_u3Z : InLocalZHolder B Set.univ 0 (1 / 2) u3 ∧
      localZHolderSeminorm B Set.univ K 0 (1 / 2) u3 = 0 := by
    have hfl : ∀ K' : Set (KolmogorovGroup B.toCLM),
        {r : ℝ | ∃ z ∈ K', ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Set.univ K' ∧
          r = |u3 (expZB B (coordBasis 0) τ z) - u3 z| / |τ| ^ (1 / 2 : ℝ)} ⊆ {0} := by
      rintro K' _ ⟨z, _, τ, _, _, rfl⟩
      simp [u3, expZB_ξ]
    refine ⟨(inLocalZHolder_def B Set.univ 0 (1 / 2) u3).mpr fun K' _ _ _ ↦
        ⟨0, fun r hr ↦ by rw [Set.mem_singleton_iff.mp (hfl K' hr)]⟩, ?_⟩
    rw [localZHolderSeminorm_def]
    exact le_antisymm (Real.sSup_le (fun r hr ↦ by rw [Set.mem_singleton_iff.mp (hfl K hr)]) le_rfl)
      (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity))
  have hu2_reg : InLocalIntrinsicHolder B Set.univ 1 (1 / 2) u2 :=
    (inLocalIntrinsicHolder_iff_le_min B Set.univ zero_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ min 1 1) u2).mpr
      ⟨hbdd_u2Y.1, fun i ↦ Fin.eq_zero i ▸ hbdd_u2Z.1⟩
  have hu3_reg : InLocalIntrinsicHolder B Set.univ 1 (1 / 2) u3 :=
    (inLocalIntrinsicHolder_iff_le_min B Set.univ zero_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ min 1 1) u3).mpr
      ⟨hbdd_u3Y.1, fun i ↦ Fin.eq_zero i ▸ hbdd_u3Z.1⟩
  have hu1_reg : InLocalIntrinsicHolder B Set.univ 1 (3 / 2) u1 := by
    rw [inLocalIntrinsicHolder_iff_gt_max B Set.univ zero_lt_one
      (by norm_num : max (1 : ℝ) 1 < 3 / 2)]
    refine ⟨fun z _ ↦ (yBDifferentiableAt_def B u1 z).mp (hYu1 z).1, ?_,
      fun i z _ ↦ (zBiDifferentiableAt_def B i u1 z).mp (Fin.eq_zero i ▸ (hZu1 z).1), fun i ↦ ?_⟩
    · rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, hYu1_eq]; exact hu2_reg
    · obtain rfl := Fin.eq_zero i
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, hZu1_eq]; exact hu3_reg
  have hu_reg : InLocalIntrinsicHolder B Set.univ 1 (5 / 2) homCounterU := by
    rw [inLocalIntrinsicHolder_iff_gt_max B Set.univ zero_lt_one
      (by norm_num : max (1 : ℝ) 1 < 5 / 2)]
    refine ⟨fun z _ ↦ (yBDifferentiableAt_def B homCounterU z).mp (hYu z).1, ?_,
      fun i z _ ↦ (zBiDifferentiableAt_def B i homCounterU z).mp (Fin.eq_zero i ▸ (hZu z).1),
      fun i ↦ ?_⟩
    · rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, hYu_eq]; exact hu1_reg
    · obtain rfl := Fin.eq_zero i
      rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, hZu_eq]
      exact (inLocalIntrinsicHolder_zero B Set.univ zero_lt_one (by norm_num)).1
  have hsem_u : localIntrinsicHolderSeminorm B Set.univ K 1 (5 / 2) homCounterU ≤ 8 * c ^ 2 := by
    rw [localIntrinsicHolderSeminorm_eq_gt_max B Set.univ K zero_lt_one
        (by norm_num : max (1 : ℝ) 1 < 5 / 2),
      show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, hYu_eq,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hZu_eq,
      ((inLocalIntrinsicHolder_zero B Set.univ zero_lt_one (by norm_num)).2 K).1, add_zero,
      localIntrinsicHolderSeminorm_eq_gt_max B Set.univ K zero_lt_one
        (by norm_num : max (1 : ℝ) 1 < 3 / 2),
      show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, hYu1_eq,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hZu1_eq,
      localIntrinsicHolderSeminorm_eq_le_min B Set.univ K zero_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ min 1 1),
      localIntrinsicHolderSeminorm_eq_le_min B Set.univ K zero_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ min 1 1)]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hbdd_u2Y.2,
      hbdd_u3Z.2, zero_add, add_zero]
    linarith [hbdd_u2Z.2, hbdd_u3Y.2]
  let γ : Fin 1 → ℕ := fun _ ↦ 1
  have hdeg : homDeg (1 : ℝ) 0 γ 0 < 5 / 2 := by
    simp [homDeg_apply, multiNorm_apply, γ]; norm_num
  have hdeg_eq : (5 / 2 : ℝ) - homDeg 1 0 γ 0 = 1 / 2 := by
    simp [homDeg_apply, multiNorm_apply, γ]; norm_num
  have hX_eq : ∀ z : KolmogorovGroup B.toCLM,
      XBiDeriv B 0 homCounterU z = 2 * z.ξ.1.ofLp 0 := fun z ↦ by
    have hfun : (fun τ : ℝ ↦ homCounterU (expXB B (coordBasis 0) τ z)) =
        fun τ ↦ (z.ξ.1.ofLp 0 + τ) ^ 2 := funext fun τ ↦ by
      simp only [homCounterU, expXB_ξ, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply,
        ↓reduceIte, smul_eq_mul, mul_one]
    have hd : HasDerivAt (fun τ : ℝ ↦ (z.ξ.1.ofLp 0 + τ) ^ 2) (2 * z.ξ.1.ofLp 0) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ z.ξ.1.ofLp 0 + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.ξ.1.ofLp 0)
      simpa using h1.fun_pow 2
    rw [XBiDeriv_apply, XBDeriv_def, hfun, hd.deriv]
  have hmd_eq : mixedDerivB B 0 γ 0 homCounterU = XBiDeriv B 0 homCounterU := by
    ext z; rw [mixedDerivB_apply, iterYBDeriv_zero, partialVB_zero_idx, partialXB_single0_d1]
  have hchar := (localIntrinsicHolder_homogeneous_characterization homCounterB_nonDegenerate rfl rfl
    rfl isOpen_univ zero_lt_one (by norm_num : (0 : ℝ) < 5 / 2))
  obtain ⟨_, _, hcs⟩ := hchar
  obtain ⟨_, hmd_reg, _⟩ := hcs hu_reg 0 γ 0 hdeg
  rw [hmd_eq, hdeg_eq] at hmd_reg
  have hy_reg := ((inLocalIntrinsicHolder_iff_le_min B Set.univ zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ min 1 1)
    (XBiDeriv B 0 homCounterU)).mp hmd_reg).1
  rw [inLocalYHolder_def] at hy_reg
  have hbdd_X := hy_reg K isCompact_singleton (Set.singleton_nonempty z₀) (Set.subset_univ _)
  have hq_mem : |XBiDeriv B 0 homCounterU (expYB B (1 / 4) z₀) -
        XBiDeriv B 0 homCounterU z₀| / |(1 / 4 : ℝ)| ^ ((1 / 2 : ℝ) / 1) ∈
      {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧
        |τ| < domainExitRadius B Set.univ K ∧
        r = |XBiDeriv B 0 homCounterU (expYB B τ z) -
          XBiDeriv B 0 homCounterU z| / |τ| ^ ((1 / 2 : ℝ) / 1)} :=
    ⟨z₀, Set.mem_singleton z₀, 1 / 4, by norm_num, by rw [hExit]; norm_num, rfl⟩
  have hq_val : |XBiDeriv B 0 homCounterU (expYB B (1 / 4) z₀) -
        XBiDeriv B 0 homCounterU z₀| / |(1 / 4 : ℝ)| ^ ((1 / 2 : ℝ) / 1) = c := by
    rw [hX_eq, hX_eq]
    dsimp only [B]; rw [homCounterB_expYB]
    have hnum : |2 * (z₀.ξ.1 + ((1 / 10 : ℝ) * (1 / 4)) • z₀.ξ.2).ofLp 0 -
        2 * z₀.ξ.1.ofLp 0| = c / 2 := by
      simp [z₀, c]; norm_num
    have hden : |(1 / 4 : ℝ)| ^ ((1 / 2 : ℝ) / 1) = 1 / 2 := by
      rw [div_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hnum, hden]; ring
  have hY_ge : c ≤ localYHolderSeminorm B Set.univ K 1 (1 / 2) (XBiDeriv B 0 homCounterU) := by
    rw [localYHolderSeminorm_def, ← hq_val]; exact le_csSup hbdd_X hq_mem
  have hX_ge :
      c ≤ localIntrinsicHolderSeminorm B Set.univ K 1 (1 / 2) (XBiDeriv B 0 homCounterU) := by
    rw [localIntrinsicHolderSeminorm_eq_le_min B Set.univ K zero_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ min 1 1)]
    have hZ0 := localZHolderSeminorm_nonneg B Set.univ K 0 (1 / 2) (XBiDeriv B 0 homCounterU)
    rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    linarith
  refine ⟨B, homCounterB_nonDegenerate, rfl, rfl, rfl, Set.univ, K, isOpen_univ,
    isCompact_singleton, Set.singleton_nonempty z₀, Set.subset_univ _, 1, 5 / 2, zero_lt_one,
    by norm_num, homCounterU, hu_reg, 0, γ, 0, hdeg, ?_⟩
  rw [hmd_eq, hdeg_eq]
  have hnum_lt : 8 * c ^ 2 < c := by dsimp [c]; norm_num
  exact hsem_u.trans_lt (hnum_lt.trans_le hX_ge)

end Papers.arxiv_2309_16350
