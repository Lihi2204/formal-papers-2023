module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.SelfDualIrIfQipm
public import Papers.arxiv_2312_11253.InexactFeasibleQIPMWitnesses

/-!
# Section 5.3: Self-Dual IF-QIPM Non-Vacuity Witnesses and Algorithm 4 Errata

Formalizes non-vacuity of the repaired Theorem 6 NT parameter inequality
(`repaired_sdThm6_params_hold`), an active `Fin 2` trajectory satisfying `IsSelfDualIfQipmRun`
(`exists_selfDualIfQipmRun_pos_neg_fin_two`), concrete `Fin 2` witnesses refuting Algorithm 4
literal lines 1088 and 1098 (`exists_literal_alg4_and_thm6_errata_fin_two`), and a `Fin 2`
de-homogenization witness (`exists_selfDualIfQipm_dehom_breaks_alg2_fin_two`) showing that
finite-precision Algorithm 4 iterates (`θ k > 0`) have nonzero dual residual when `sdCBar ≠ 0`,
explaining why Theorem 7 (`sn-article.tex`, line 1136) invokes infeasible-interior IR (Theorem 10)
rather than exact Algorithm 2.

## Main declarations

- `repaired_sdThm6_params_hold`: non-vacuity of the repaired Theorem 6 NT parameter inequality for
  `γ = 1 / 4`, `δ = 1 / 5`, `β = 1 / 50`, and every `(n, mCard)`.
- `exists_selfDualIfQipmRun_pos_neg_fin_two`: concrete active `Fin 2` (`m = Fin 1`) trajectory
  satisfying `IsSelfDualIfQipmRun` from the canonical self-dual interior initialization with
  `μ 0 = 1`, strict active first step `μ 1 < μ 0`, and eventual termination `≤ 1 / 2`.
- `exists_literal_alg4_and_thm6_errata_fin_two`: concrete `Fin 2` witnesses refuting Algorithm 4
  literal line 1088 (`σ = 1 - δ / √n` vs. `1 - δ / √(n + |m| + 2)`) and line 1098 (un-incremented
  `(k)`-indexed Step 5 update on an active `IsSelfDualIfQipmRun` step).
- `exists_selfDualIfQipm_dehom_breaks_alg2_fin_two`: concrete `Fin 2` witness showing that along
  an active `IsSelfDualIfQipmRun` with `sdCBar ≠ 0`, every finite-precision de-homogenized iterate
  has nonzero dual residual and is therefore not exact dual feasible for Algorithm 2.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

section SelfDualIfQipmWitnesses

/-- Non-vacuity of the repaired Theorem 6 NT parameter inequality for `γ = 1 / 4`, `δ = 1 / 5`,
`β = 1 / 50`, and every `(n, mCard)`. -/
theorem repaired_sdThm6_params_hold (n mCard : ℕ) :
    let γ : ℝ := 1 / 4
    let δ : ℝ := 1 / 5
    let β : ℝ := 1 / 50
    0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 ≤ β ∧ β < δ ∧
      β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) ≤
        γ * (1 - (δ + β) / Real.sqrt (Nsd n mCard)) :=
  repaired_thm4_params_hold (two_le_Nsd n mCard)

private lemma exists_exact_sdNtStep {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ β : ℝ} {y u : m → ℝ} {X S : Matrix (Fin n) (Fin n) ℝ} {τ θ φ ρ μ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hNF : IsSelfDualFrobeniusNeighborhood A b C γ y X τ θ u S φ ρ)
    (hμ : (X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ = (Nsd n (Fintype.card m) : ℝ) * μ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 ≤ β)
    (hparam : β + (Real.sqrt (γ ^ 2 + δ ^ 2) + β) ^ 2 / (2 * (1 - γ)) ≤
      γ * (1 - (δ + β) / Real.sqrt (Nsd n (Fintype.card m)))) :
    ∃ (lam : SdIdx n m → ℝ) (Δy : m → ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δτ Δθ : ℝ)
      (Δu : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ) (Δφ Δρ : ℝ),
      IsInexactSdOssStep A b C (sdpNtScalingG X S) y X τ θ u S φ ρ
        (1 - δ / Real.sqrt (Nsd n (Fintype.card m))) μ β
        lam Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ 0 0 0 0 ∧
      IsSelfDualFrobeniusNeighborhood A b C γ
        (y + Δy) (X + ΔX) (τ + Δτ) (θ + Δθ) (u + Δu) (S + ΔS) (φ + Δφ) (ρ + Δρ) := by
  have hInt := (isSelfDualFrobeniusNeighborhood_iff.mp hNF).1
  have hμ_pos : 0 < μ := by
    rcases isSelfDualFrobeniusNeighborhood_iff.mp hNF with ⟨_, μ', hμ', htr', -⟩
    have hN_pos : (0 : ℝ) < Nsd n (Fintype.card m) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_Nsd n (Fintype.card m)))
    rw [hμ] at htr'
    exact (mul_left_cancel₀ hN_pos.ne' htr').symm ▸ hμ'
  set σ : ℝ := 1 - δ / Real.sqrt (Nsd n (Fintype.card m))
  obtain ⟨lam, hlam, -⟩ := existsUnique_sdOssSolution_nt σ μ hA hC hInt
  let w : SdIdx n m → ℝ := (sdNullBasisV A b C *ᵥ lam) ∘ Sum.inl
  let z : SdIdx n m → ℝ := (sdNullBasisV A b C *ᵥ lam) ∘ Sum.inr
  let Δu : m → ℝ := fun i ↦ w (Sum.inl i)
  let ΔS : Matrix (Fin n) (Fin n) ℝ := svecInv (fun k ↦ w (Sum.inr (Sum.inl k)))
  let Δφ : ℝ := w (Sum.inr (Sum.inr 0))
  let Δρ : ℝ := w (Sum.inr (Sum.inr 1))
  let Δy : m → ℝ := fun i ↦ z (Sum.inl i)
  let ΔX : Matrix (Fin n) (Fin n) ℝ := svecInv (fun k ↦ z (Sum.inr (Sum.inl k)))
  let Δτ : ℝ := z (Sum.inr (Sum.inr 0))
  let Δθ : ℝ := z (Sum.inr (Sum.inr 1))
  have hΔX_symm : ΔX.IsSymm := isSymm_svecInv _
  have hΔS_symm : ΔS.IsSymm := isSymm_svecInv _
  have hV_eq : sdNullBasisV A b C *ᵥ lam =
      Sum.elim (sdVec Δu ΔS.svec Δφ Δρ) (sdVec Δy ΔX.svec Δτ Δθ) := by
    ext (r | r)
    · rcases r with i | (k | j)
      · simp [Δu, w]
      · simp [ΔS, w, svec_svecInv]
      · fin_cases j <;> simp [Δφ, Δρ, w]
    · rcases r with i | (k | j)
      · simp [Δy, z]
      · simp [ΔX, z, svec_svecInv]
      · fin_cases j <;> simp [Δτ, Δθ, z]
  have hzero_vec : sdVec (0 : m → ℝ) (0 : Matrix (Fin n) (Fin n) ℝ).svec 0 0 = 0 := by
    ext r; rcases r with i | (k | j)
    · simp
    · simp [svec_zero]
    · fin_cases j <;> simp
  have hstep : IsInexactSdOssStep A b C (sdpNtScalingG X S) y X τ θ u S φ ρ σ μ β
      lam Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ 0 0 0 0 := by
    refine isInexactSdOssStep_iff.mpr ⟨isSymm_zero, ?_, ?_, hV_eq, hΔX_symm, hΔS_symm⟩
    · simp only [dotProduct_zero, matrixFrobNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero]
      exact mul_nonneg hβ0 hμ_pos.le
    · rw [hzero_vec, add_zero]; exact isSdOssSolution_iff.mp hlam
  have hμ_eq : ((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) / Nsd n (Fintype.card m) = μ := by
    have hN_pos : (0 : ℝ) < Nsd n (Fintype.card m) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_Nsd n (Fintype.card m)))
    rw [hμ, mul_div_cancel_left₀ _ hN_pos.ne']
  have hstep' : IsInexactSdOssStep A b C (sdpNtScalingG X S) y X τ θ u S φ ρ σ
      (((X * S).trace + y ⬝ᵥ u + τ * φ + θ * ρ) / Nsd n (Fintype.card m)) β
      lam Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ 0 0 0 0 := hμ_eq.symm ▸ hstep
  have hconv := inexactSdNtStep_converges hA hC hNF hγ0 hγ1 hδ0 hδ1 hβ0 hparam hstep'
  exact ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, hstep, hconv.1⟩

private structure SdState (n : ℕ) (m : Type*) where
  y : m → ℝ
  X : Matrix (Fin n) (Fin n) ℝ
  τ : ℝ
  θ : ℝ
  u : m → ℝ
  S : Matrix (Fin n) (Fin n) ℝ
  φ : ℝ
  ρ : ℝ
  μ : ℝ

/-- **Non-vacuity of Algorithm 4 and repaired Theorem 6 (`Fin 2`, `m = Fin 1`)**: exhibits a
concrete symmetric SDO instance (`A 0 = !![0, 1; 1, 0]`, `b = ![1]`, `C = !![1, 0; 0, 2]`) and an
active `IsSelfDualIfQipmRun` trajectory starting at `(e, I, 1, 1, e, I, 1, 1)` with `μ 0 = 1`,
taking a strictly contracting active first step (`(Nsd 2 1 : ℝ) * μ 0 > 1 / 2` and `μ 1 < μ 0`),
and reaching complementarity `≤ 1 / 2` within `selfDualIfQipmIterBound 2 1 (1 / 5) (1 / 50) 1
(1 / 2)` iterations. -/
theorem exists_selfDualIfQipmRun_pos_neg_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (γ δ β ε : ℝ) (y : ℕ → Fin 1 → ℝ) (X : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (τ θ : ℕ → ℝ)
      (u : ℕ → Fin 1 → ℝ) (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (φ ρ μ : ℕ → ℝ),
      0 < ε ∧ IsSelfDualIfQipmRun A b C γ δ β ε y X τ θ u S φ ρ μ ∧
      μ 0 = 1 ∧ (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * μ 0 > ε ∧ μ 1 < μ 0 ∧
      (X (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε) *
          S (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε)).trace +
        y (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε) ⬝ᵥ
          u (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε) +
        τ (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε) *
          φ (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε) +
        θ (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε) *
          ρ (selfDualIfQipmIterBound 2 (Fintype.card (Fin 1)) δ β (μ 0) ε) ≤ ε := by
  classical
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; 1, 0]
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  have hA : ∀ i, (A i).IsSymm := fun i ↦ by
    fin_cases i; ext a c; fin_cases a <;> fin_cases c <;> rfl
  have hC : C.IsSymm := by ext a c; fin_cases a <;> fin_cases c <;> rfl
  let γ : ℝ := 1 / 4
  let δ : ℝ := 1 / 5
  let β : ℝ := 1 / 50
  let ε : ℝ := 1 / 2
  obtain ⟨hγ0, hγ1, hδ0, hδ1, hβ0, hβδ, hparam⟩ :=
    repaired_sdThm6_params_hold 2 (Fintype.card (Fin 1))
  let Inv : SdState 2 (Fin 1) → Prop := fun s ↦
    IsSelfDualFrobeniusNeighborhood A b C γ s.y s.X s.τ s.θ s.u s.S s.φ s.ρ ∧
    (s.X * s.S).trace + s.y ⬝ᵥ s.u + s.τ * s.φ + s.θ * s.ρ =
      (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * s.μ
  let s0 : { s : SdState 2 (Fin 1) // Inv s } :=
    ⟨⟨fun _ ↦ 1, 1, 1, 1, fun _ ↦ 1, 1, 1, 1, 1⟩,
      selfDualInit_isSelfDualFrobeniusNeighborhood A b C hγ0.le,
      by simp [Nsd_def, trace_one, dotProduct]; norm_num⟩
  have hstep_fn : ∀ p : { s : SdState 2 (Fin 1) // Inv s },
      ∃ q : { s : SdState 2 (Fin 1) // Inv s },
        IsSelfDualIfQipmStep A b C γ δ β ε p.1.y q.1.y p.1.X q.1.X p.1.τ q.1.τ p.1.θ q.1.θ
          p.1.u q.1.u p.1.S q.1.S p.1.φ q.1.φ p.1.ρ q.1.ρ p.1.μ q.1.μ := by
    intro ⟨s, hNF, hμ⟩
    by_cases hle : (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * s.μ ≤ ε
    · refine ⟨⟨s, hNF, hμ⟩, isSelfDualIfQipmStep_iff.mpr
        ⟨fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun hgt ↦ absurd hgt (not_lt.mpr hle)⟩⟩
    · push Not at hle
      obtain ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, hoss, hNF1⟩ :=
        exists_exact_sdNtStep hA hC hNF hμ hγ0 hγ1 hδ0 hδ1 hβ0 hparam
      let tr1 : ℝ := ((s.X + ΔX) * (s.S + ΔS)).trace + (s.y + Δy) ⬝ᵥ (s.u + Δu) +
        (s.τ + Δτ) * (s.φ + Δφ) + (s.θ + Δθ) * (s.ρ + Δρ)
      let μ1 : ℝ := tr1 / (Nsd 2 (Fintype.card (Fin 1)) : ℝ)
      have hN_ne : (Nsd 2 (Fintype.card (Fin 1)) : ℝ) ≠ 0 := by simp [Nsd_def]
      have hμ1 : tr1 = (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * μ1 := by
        dsimp [μ1]; field_simp [hN_ne]
      let s1 : SdState 2 (Fin 1) :=
        ⟨s.y + Δy, s.X + ΔX, s.τ + Δτ, s.θ + Δθ, s.u + Δu, s.S + ΔS, s.φ + Δφ, s.ρ + Δρ, μ1⟩
      refine ⟨⟨s1, hNF1, hμ1⟩, isSelfDualIfQipmStep_iff.mpr
        ⟨fun h ↦ absurd h (not_le.mpr hle), fun _ ↦
          ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, 0, 0, 0, 0, hoss,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hμ1, hNF1⟩⟩⟩
  let seq : ℕ → { s : SdState 2 (Fin 1) // Inv s } :=
    Nat.rec s0 fun _ cur ↦ (hstep_fn cur).choose
  have hseq_step : ∀ k : ℕ,
      IsSelfDualIfQipmStep A b C γ δ β ε (seq k).1.y (seq (k + 1)).1.y
        (seq k).1.X (seq (k + 1)).1.X (seq k).1.τ (seq (k + 1)).1.τ
        (seq k).1.θ (seq (k + 1)).1.θ (seq k).1.u (seq (k + 1)).1.u
        (seq k).1.S (seq (k + 1)).1.S (seq k).1.φ (seq (k + 1)).1.φ
        (seq k).1.ρ (seq (k + 1)).1.ρ (seq k).1.μ (seq (k + 1)).1.μ :=
    fun k ↦ (hstep_fn (seq k)).choose_spec
  have hrun : IsSelfDualIfQipmRun A b C γ δ β ε
      (fun k ↦ (seq k).1.y) (fun k ↦ (seq k).1.X) (fun k ↦ (seq k).1.τ) (fun k ↦ (seq k).1.θ)
      (fun k ↦ (seq k).1.u) (fun k ↦ (seq k).1.S) (fun k ↦ (seq k).1.φ) (fun k ↦ (seq k).1.ρ)
      (fun k ↦ (seq k).1.μ) :=
    isSelfDualIfQipmRun_iff.mpr ⟨hγ0, hγ1, hδ0, hδ1, hβ0, hβδ, hA, hC, s0.2.1, s0.2.2, hseq_step⟩
  have hμ0_eq : (seq 0).1.μ = 1 := rfl
  have hact0 : (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * (seq 0).1.μ > ε := by
    simp [Nsd_def, hμ0_eq, ε]; norm_num
  have hμ1_lt : (seq 1).1.μ < (seq 0).1.μ := by
    obtain ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, rMat, rVec, rτ, rθ,
        hoss, hy1, hX1, hτ1, hθ1, hu1, hS1, hφ1, hρ1, hμ1_eq, -⟩ :=
      (isSelfDualIfQipmStep_iff.mp (hseq_step 0)).2 hact0
    have hbd := (sdTrace_update_bounds_of_isInexactSdOssStep
      (isUnit_sdpNtScalingG (isSelfDualInterior_iff.mp (isSelfDualFrobeniusNeighborhood_iff.mp
        (seq 0).2.1).1).2.1
        (isSelfDualInterior_iff.mp (isSelfDualFrobeniusNeighborhood_iff.mp
        (seq 0).2.1).1).2.2.2.2.2.1)
      hA hC
      (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp (isSelfDualFrobeniusNeighborhood_iff.mp
        (seq 0).2.1).1).2.1.isHermitian)
      (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp (isSelfDualFrobeniusNeighborhood_iff.mp
        (seq 0).2.1).1).2.2.2.2.2.1.isHermitian)
      (seq 0).2.2 hoss).2
    rw [← hy1, ← hX1, ← hτ1, ← hθ1, ← hu1, ← hS1, ← hφ1, ← hρ1, hμ1_eq, (seq 0).2.2] at hbd
    have hN_pos : (0 : ℝ) < Nsd 2 (Fintype.card (Fin 1)) := by simp [Nsd_def]
    have hrt_pos : 0 < Real.sqrt (Nsd 2 (Fintype.card (Fin 1))) := Real.sqrt_pos.mpr hN_pos
    have hfac_lt : 1 - (δ - β) / Real.sqrt (Nsd 2 (Fintype.card (Fin 1))) < 1 := by
      have : 0 < (δ - β) / Real.sqrt (Nsd 2 (Fintype.card (Fin 1))) :=
        div_pos (sub_pos.mpr hβδ) hrt_pos
      linarith
    have hlt : (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * (seq 1).1.μ <
        (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * (seq 0).1.μ :=
      lt_of_le_of_lt hbd (mul_lt_of_lt_one_left (mul_pos hN_pos (by norm_num [hμ0_eq])) hfac_lt)
    exact lt_of_mul_lt_mul_left hlt hN_pos.le
  exact ⟨A, b, C, γ, δ, β, ε,
    fun k ↦ (seq k).1.y, fun k ↦ (seq k).1.X, fun k ↦ (seq k).1.τ, fun k ↦ (seq k).1.θ,
    fun k ↦ (seq k).1.u, fun k ↦ (seq k).1.S, fun k ↦ (seq k).1.φ, fun k ↦ (seq k).1.ρ,
    fun k ↦ (seq k).1.μ, by norm_num [ε], hrun, hμ0_eq, hact0, hμ1_lt,
    selfDualIfQipm_converges (by norm_num [ε]) hrun le_rfl⟩

/-- **Counterexamples to Algorithm 4 literal lines 1088 and 1098 (`sn-article.tex`, Section 5.3)**:
1. Line 1088 writes $\sigma = 1 - \delta / \sqrt{n}$ (`sdIfQipmLiteralSigma`) instead of
   $1 - \delta / \sqrt{n + |m| + 2}$: at `n = 2`, `m = Fin 1`, `δ = 1 / 5`, the two values differ
   strictly; and at `n = 2`, `m = Fin 20` (`Nsd 2 20 = 24`), `δ = 1 / 2`, the literal central-path
   centering shift norm $(\delta / \sqrt{n}) \sqrt{n + |m| + 2} > 1$ exceeds the unit barrier
   radius (whereas the repaired shift norm is $\delta = 1 / 2 < 1$).
2. Line 1098 writes `\mu^{(k)} \gets (X^{(k)} \bullet S^{(k)} + \cdots)/(n+m+2)` using
   un-incremented `(k)`-indexed iterates on both sides (and omits `k \gets k + 1`): along the
   active `Fin 2` `IsSelfDualIfQipmRun` trajectory, evaluating the `(k)`-indexed RHS at `k = 0`
   yields `μ 0 = 1 > μ 1`, strictly exceeding the true post-step complementarity average at `k = 1`
   and failing to stop at threshold `ε_lag = (Nsd 2 1) * μ 1 > 0` already met by the step-1
   iterate. -/
theorem exists_literal_alg4_and_thm6_errata_fin_two :
    sdIfQipmLiteralSigma 2 (1 / 5) ≠ 1 - (1 / 5 : ℝ) / Real.sqrt (Nsd 2 (Fintype.card (Fin 1))) ∧
    1 < (1 - sdIfQipmLiteralSigma 2 (1 / 2)) * Real.sqrt (Nsd 2 (Fintype.card (Fin 20))) ∧
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (γ δ β ε : ℝ) (y : ℕ → Fin 1 → ℝ) (X : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (τ θ : ℕ → ℝ)
      (u : ℕ → Fin 1 → ℝ) (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (φ ρ μ : ℕ → ℝ) (ε_lag : ℝ),
      IsSelfDualIfQipmRun A b C γ δ β ε y X τ θ u S φ ρ μ ∧
      0 < ε_lag ∧
      ((X 1 * S 1).trace + y 1 ⬝ᵥ u 1 + τ 1 * φ 1 + θ 1 * ρ 1) /
          (Nsd 2 (Fintype.card (Fin 1)) : ℝ) <
        ((X 0 * S 0).trace + y 0 ⬝ᵥ u 0 + τ 0 * φ 0 + θ 0 * ρ 0) /
          (Nsd 2 (Fintype.card (Fin 1)) : ℝ) ∧
      (X 1 * S 1).trace + y 1 ⬝ᵥ u 1 + τ 1 * φ 1 + θ 1 * ρ 1 ≤ ε_lag ∧
      ¬ ((X 0 * S 0).trace + y 0 ⬝ᵥ u 0 + τ 0 * φ 0 + θ 0 * ρ 0 ≤ ε_lag) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sdIfQipmLiteralSigma_def]
    simp only [Nsd_def, Fintype.card_fin, Nat.cast_ofNat]
    have h25 : Real.sqrt 2 < Real.sqrt ((2 + 1 + 2 : ℕ) : ℝ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt : (1 / 5 : ℝ) / Real.sqrt ((2 + 1 + 2 : ℕ) : ℝ) < (1 / 5 : ℝ) / Real.sqrt 2 :=
      div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) h25
    linarith
  · rw [sdIfQipmLiteralSigma_def]
    simp only [Nsd_def, Fintype.card_fin, Nat.cast_ofNat, sub_sub_cancel]
    have h24 : ((2 + 20 + 2 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24]
    have hval : (1 / 2 : ℝ) / Real.sqrt 2 * Real.sqrt 24 = Real.sqrt 3 := by
      have hsq : ((1 / 2 : ℝ) / Real.sqrt 2 * Real.sqrt 24) ^ 2 = 3 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) / Real.sqrt 2 * Real.sqrt 24), hsq]
    rw [hval, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  · obtain ⟨A, b, C, γ, δ, β, ε, y, X, τ, θ, u, S, φ, ρ, μ, _, hrun, _, _, hμ1_lt, -⟩ :=
      exists_selfDualIfQipmRun_pos_neg_fin_two
    have hinv := (selfDualIfQipm_invariants hrun).1
    have hN_pos : (0 : ℝ) < Nsd 2 (Fintype.card (Fin 1)) := by simp [Nsd_def]
    have htr0 := (hinv 0).2
    have htr1 := (hinv 1).2
    have hμ1_pos : 0 < μ 1 := by
      rcases isSelfDualFrobeniusNeighborhood_iff.mp (hinv 1).1 with ⟨_, μ', hμ', htr', -⟩
      rw [htr1] at htr'
      exact (mul_left_cancel₀ hN_pos.ne' htr').symm ▸ hμ'
    refine ⟨A, b, C, γ, δ, β, ε, y, X, τ, θ, u, S, φ, ρ, μ,
      (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * μ 1, hrun, mul_pos hN_pos hμ1_pos, ?_, ?_, ?_⟩
    · rw [htr0, htr1, mul_div_cancel_left₀ _ hN_pos.ne', mul_div_cancel_left₀ _ hN_pos.ne']
      exact hμ1_lt
    · rw [htr1]
    · rw [htr0, not_le]; exact mul_lt_mul_of_pos_left hμ1_lt hN_pos

/-- **De-homogenization of finite-precision Algorithm 4 breaks exact Algorithm 2 feasibility**:
on the concrete `Fin 2` (`m = Fin 1`) instance `A 0 = !![0, 1; 1, 0]`, `b = ![1]`,
`C = !![1, 0; 0, 2]` with `sdCBar A C ≠ 0`, every finite iterate `k` of the active
`IsSelfDualIfQipmRun` satisfies `0 < τ k` and `0 < θ k`, so the de-homogenized iterate
`(τ k)⁻¹ • X k, (τ k)⁻¹ • y k, (τ k)⁻¹ • S k` has strictly nonzero dual residual
`(θ k / τ k) • sdCBar A C ≠ 0` and is therefore not exact dual feasible for Algorithm 2 —
explaining why Theorem 7 (`sn-article.tex`, line 1136) invokes infeasible-interior IR
(Algorithm 6 / Theorem 10). -/
theorem exists_selfDualIfQipm_dehom_breaks_alg2_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (γ δ β ε : ℝ) (y : ℕ → Fin 1 → ℝ) (X : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (τ θ : ℕ → ℝ)
      (u : ℕ → Fin 1 → ℝ) (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (φ ρ μ : ℕ → ℝ),
      0 < ε ∧ IsSelfDualIfQipmRun A b C γ δ β ε y X τ θ u S φ ρ μ ∧
      sdCBar A C ≠ 0 ∧
      ∀ k : ℕ, 0 < τ k ∧ 0 < θ k ∧
        infeasibleDualResidual A C ((τ k)⁻¹ • y k) ((τ k)⁻¹ • S k) ≠ 0 ∧
        ¬ IsSdoDualFeasible A C ((τ k)⁻¹ • y k) ((τ k)⁻¹ • S k) := by
  classical
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1; 1, 0]
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  have hA : ∀ i, (A i).IsSymm := fun i ↦ by
    fin_cases i; ext a c; fin_cases a <;> fin_cases c <;> rfl
  have hC : C.IsSymm := by ext a c; fin_cases a <;> fin_cases c <;> rfl
  have hCBar_ne : sdCBar A C ≠ 0 := fun h0 ↦ by
    have h11 := congrFun (congrFun h0 1) 1
    simp [A, C] at h11
    norm_num at h11
  let γ : ℝ := 1 / 4; let δ : ℝ := 1 / 5; let β : ℝ := 1 / 50; let ε : ℝ := 1 / 2
  obtain ⟨hγ0, hγ1, hδ0, hδ1, hβ0, hβδ, hparam⟩ :=
    repaired_sdThm6_params_hold 2 (Fintype.card (Fin 1))
  let Inv : SdState 2 (Fin 1) → Prop := fun s ↦
    IsSelfDualFrobeniusNeighborhood A b C γ s.y s.X s.τ s.θ s.u s.S s.φ s.ρ ∧
    (s.X * s.S).trace + s.y ⬝ᵥ s.u + s.τ * s.φ + s.θ * s.ρ =
      (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * s.μ
  let s0 : { s : SdState 2 (Fin 1) // Inv s } :=
    ⟨⟨fun _ ↦ 1, 1, 1, 1, fun _ ↦ 1, 1, 1, 1, 1⟩,
      selfDualInit_isSelfDualFrobeniusNeighborhood A b C hγ0.le,
      by simp [Nsd_def, trace_one, dotProduct]; norm_num⟩
  have hstep_fn : ∀ p : { s : SdState 2 (Fin 1) // Inv s },
      ∃ q : { s : SdState 2 (Fin 1) // Inv s },
        IsSelfDualIfQipmStep A b C γ δ β ε p.1.y q.1.y p.1.X q.1.X p.1.τ q.1.τ p.1.θ q.1.θ
          p.1.u q.1.u p.1.S q.1.S p.1.φ q.1.φ p.1.ρ q.1.ρ p.1.μ q.1.μ := by
    intro ⟨s, hNF, hμ⟩
    by_cases hle : (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * s.μ ≤ ε
    · refine ⟨⟨s, hNF, hμ⟩, isSelfDualIfQipmStep_iff.mpr
        ⟨fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun hgt ↦ absurd hgt (not_lt.mpr hle)⟩⟩
    · push Not at hle
      obtain ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, hoss, hNF1⟩ :=
        exists_exact_sdNtStep hA hC hNF hμ hγ0 hγ1 hδ0 hδ1 hβ0 hparam
      let tr1 : ℝ := ((s.X + ΔX) * (s.S + ΔS)).trace + (s.y + Δy) ⬝ᵥ (s.u + Δu) +
        (s.τ + Δτ) * (s.φ + Δφ) + (s.θ + Δθ) * (s.ρ + Δρ)
      let μ1 : ℝ := tr1 / (Nsd 2 (Fintype.card (Fin 1)) : ℝ)
      have hN_ne : (Nsd 2 (Fintype.card (Fin 1)) : ℝ) ≠ 0 := by simp [Nsd_def]
      have hμ1 : tr1 = (Nsd 2 (Fintype.card (Fin 1)) : ℝ) * μ1 := by
        dsimp [μ1]; field_simp [hN_ne]
      let s1 : SdState 2 (Fin 1) :=
        ⟨s.y + Δy, s.X + ΔX, s.τ + Δτ, s.θ + Δθ, s.u + Δu, s.S + ΔS, s.φ + Δφ, s.ρ + Δρ, μ1⟩
      refine ⟨⟨s1, hNF1, hμ1⟩, isSelfDualIfQipmStep_iff.mpr
        ⟨fun h ↦ absurd h (not_le.mpr hle), fun _ ↦
          ⟨lam, Δy, ΔX, Δτ, Δθ, Δu, ΔS, Δφ, Δρ, 0, 0, 0, 0, hoss,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hμ1, hNF1⟩⟩⟩
  let seq : ℕ → { s : SdState 2 (Fin 1) // Inv s } :=
    Nat.rec s0 fun _ cur ↦ (hstep_fn cur).choose
  have hrun : IsSelfDualIfQipmRun A b C γ δ β ε
      (fun k ↦ (seq k).1.y) (fun k ↦ (seq k).1.X) (fun k ↦ (seq k).1.τ) (fun k ↦ (seq k).1.θ)
      (fun k ↦ (seq k).1.u) (fun k ↦ (seq k).1.S) (fun k ↦ (seq k).1.φ) (fun k ↦ (seq k).1.ρ)
      (fun k ↦ (seq k).1.μ) :=
    isSelfDualIfQipmRun_iff.mpr ⟨hγ0, hγ1, hδ0, hδ1, hβ0, hβδ, hA, hC, s0.2.1, s0.2.2,
      fun k ↦ (hstep_fn (seq k)).choose_spec⟩
  refine ⟨A, b, C, γ, δ, β, ε,
    fun k ↦ (seq k).1.y, fun k ↦ (seq k).1.X, fun k ↦ (seq k).1.τ, fun k ↦ (seq k).1.θ,
    fun k ↦ (seq k).1.u, fun k ↦ (seq k).1.S, fun k ↦ (seq k).1.φ, fun k ↦ (seq k).1.ρ,
    fun k ↦ (seq k).1.μ, by norm_num [ε], hrun, hCBar_ne, fun k ↦ ?_⟩
  have hInt := (isSelfDualFrobeniusNeighborhood_iff.mp ((selfDualIfQipm_invariants hrun).1 k).1).1
  have hτ_pos : 0 < (seq k).1.τ := (isSelfDualInterior_iff.mp hInt).2.2.1
  have hθ_pos : 0 < (seq k).1.θ := (isSelfDualInterior_iff.mp hInt).2.2.2.1
  have hres := (sdDehomogenize_residuals hInt.isSelfDualFeasible hτ_pos).2.2.1
  have hres_ne : infeasibleDualResidual A C ((seq k).1.τ⁻¹ • (seq k).1.y)
      ((seq k).1.τ⁻¹ • (seq k).1.S) ≠ 0 := by
    rw [hres, smul_ne_zero_iff]
    exact ⟨(div_pos hθ_pos hτ_pos).ne', hCBar_ne⟩
  refine ⟨hτ_pos, hθ_pos, hres_ne, fun hD ↦ hres_ne ?_⟩
  rw [infeasibleDualResidual_eq_sdoDualSlack_sub, (isSdoDualFeasible_iff.mp hD).1, sub_self]

end SelfDualIfQipmWitnesses

end Papers.arxiv_2312_11253
