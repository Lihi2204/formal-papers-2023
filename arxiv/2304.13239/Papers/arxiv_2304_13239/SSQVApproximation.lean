module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.MMSSQVMinimizer
public import Papers.arxiv_2304_13239.TruncatedConvergence

/-!
# `Theorem 2` and Optimal Sign-Choice Ambiguity (`arXiv:2304.13239`)

This module completes Section 3 (`Theorem 2`) and the Section 5 sign-choice remark of Rimerman
and Strawn, *Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*
(`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean axioms:

1. **`thm2` and `thm2_of_minimizer`**: every `L²`-orthonormal family of truncated eigenfunctions
   for the `d` lowest nonzero eigenvalues of `truncSSQVOp α N` defines `L²`-isometries `Φ_N`
   whose `mmssqv` converges to the optimal value, and which after per-mode `±1` sign alignment
   converge in `AddCircle.Sobolev 1 1` (`H¹`), `Lp ℝ 2 haarAddCircle` (`L²`), and
   `C(AddCircle 1, ℝ)` (`C⁰`) to any signed MMSSQV solution (and hence to every minimizer when
   singular values are distinct and positive).
2. **`OptimalMMSSQVIsometry`, `signFlipSetoid`, `optimalSignChoices_card`, and
   `optimalSignChoices_quotient_card`**: there are `2^d` optimal `L²`-isometric MMSSQV
   embeddings (`2^{d - 1}` equivalence classes modulo global negation `Φ ↔ -Φ` when `1 ≤ d`,
   as remarked in Section 5).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Matrix Real

namespace Papers.arxiv_2304_13239

local instance instFactZeroLtOneSSQVApprox : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma tendsto_finset_sum_loc {ι β α : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lt_two_mul_add_one_of_le {d N : ℕ} (hN : d ≤ N) (m : Fin d) :
    m.1 < 2 * N + 1 := by
  omega

/-- **Theorem 2 (`thm2`, `numericalAndrews.tex:387-394`)**: for `α > 0`, `n ≥ 1`, data
`x_0, …, x_{n-1} ∈ ℝ^d` with left singular basis `(u_m)`, any family of `L²`-orthonormal
truncated Sobolev eigenfunctions `(φ_m(N))_{m < d}` (`N ≥ d`) for the `d` lowest nonzero
eigenvalues of `truncSSQVOp α N`, and any target sign vector `ε : Fin d → {1, -1}`:
1. each embedding `Φ_N(y) = ∑ m, ⟪u_m, y⟫ φ_m(N)` is an `L²`-isometry;
2. `mmssqv α x (Φ_N) = n⁻¹ ∑_{m < d} λ_m(B_α^{(N)}) σ_m(X)² → n⁻¹ ∑_{m < d} λ_m(B_α) σ_m(X)²`
   (the optimal MMSSQV value) as `N → ∞`;
3. there exist signs `ξ : ℕ → Fin d → {1, -1}` such that the sign-aligned approximations
   `Φ'_N(y) = ∑ m, ⟪u_m, y⟫ (ξ_m(N) φ_m(N))` are `L²`-isometries with the same `mmssqv`
   converging to the optimal value, and for every `y ∈ ℝ^d`, `Φ'_N(y) → Φ_ε(y)` in
   `AddCircle.Sobolev 1 1` (`H¹`), `Lp ℝ 2 haarAddCircle` (`L²`), and `C(AddCircle 1, ℝ)` (`C⁰`),
   where `Φ_ε(y) = ∑ m, ⟪u_m, y⟫ (ε_m ssqvEigenSobolev hα m)`. -/
theorem thm2 {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (φSeq : ∀ N : ℕ, d ≤ N → Fin d → AddCircle.Sobolev 1 1)
    (hφ_ortho : ∀ (N : ℕ) (hN : d ≤ N),
      Orthonormal ℝ (fun m : Fin d ↦ AddCircle.Sobolev.toLp 1 1 (φSeq N hN m)))
    (hφ_eig : ∀ (N : ℕ) (hN : d ≤ N) (m : Fin d),
      truncSSQVOp α N (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
        (φSeq N hN m))) =
        (truncSSQVEigenvalue α N ⟨m.1, Nat.lt_of_lt_of_le m.2 (by omega)⟩ : ℂ) •
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN m)))
    (ε : Fin d → ℝ) (hε : ∀ m : Fin d, ε m = 1 ∨ ε m = -1) :
    let u := leftSingularBasis (dataMatrix x)
    let Φ_opt : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
      { toFun y := ∑ m : Fin d, ⟪u m, y⟫_ℝ • (ε m • ssqvEigenSobolev hα m.1)
        map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
        map_smul' r y := by
          simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum, mul_assoc] }
    let ΦSeq : ∀ N : ℕ, d ≤ N → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
      fun N hN ↦
        { toFun y := ∑ m : Fin d, ⟪u m, y⟫_ℝ • φSeq N hN m
          map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
          map_smul' r y := by
            simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum] }
    (∀ (N : ℕ) (hN : d ≤ N) (y : EuclideanSpace ℝ (Fin d)),
      ‖AddCircle.Sobolev.toLp 1 1 (ΦSeq N hN y)‖ = ‖y‖) ∧
    Tendsto (fun N : ℕ ↦
      if hN : d ≤ N then mmssqv α x (ΦSeq N hN) else 0)
      atTop
      (𝓝 ((n : ℝ)⁻¹ * ∑ m : Fin d,
        (wholeLineSSQVOp α).sortedEigenvalue m.1 * sigmaPad (dataMatrix x) m ^ 2)) ∧
    ∃ ξ : ℕ → Fin d → ℝ, (∀ N m, ξ N m = 1 ∨ ξ N m = -1) ∧
      let ΦAligned : ∀ N : ℕ, d ≤ N → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
        fun N hN ↦
          { toFun y := ∑ m : Fin d, ⟪u m, y⟫_ℝ • (ξ N m • φSeq N hN m)
            map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
            map_smul' r y := by
              simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum,
                mul_assoc] }
      (∀ (N : ℕ) (hN : d ≤ N) (y : EuclideanSpace ℝ (Fin d)),
        ‖AddCircle.Sobolev.toLp 1 1 (ΦAligned N hN y)‖ = ‖y‖) ∧
      Tendsto (fun N : ℕ ↦
        if hN : d ≤ N then mmssqv α x (ΦAligned N hN) else 0)
        atTop
        (𝓝 ((n : ℝ)⁻¹ * ∑ m : Fin d,
          (wholeLineSSQVOp α).sortedEigenvalue m.1 * sigmaPad (dataMatrix x) m ^ 2)) ∧
      (∀ y : EuclideanSpace ℝ (Fin d),
        Tendsto (fun N : ℕ ↦ if hN : d ≤ N then ΦAligned N hN y else 0)
          atTop (𝓝 (Φ_opt y)) ∧
        Tendsto (fun N : ℕ ↦ AddCircle.Sobolev.toLp 1 1
          (if hN : d ≤ N then ΦAligned N hN y else 0))
          atTop (𝓝 (AddCircle.Sobolev.toLp 1 1 (Φ_opt y))) ∧
        Tendsto (fun N : ℕ ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl
          (if hN : d ≤ N then ΦAligned N hN y else 0))
          atTop (𝓝 (AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ_opt y)))) := by
  intro u Φ_opt ΦSeq
  have hiso_of : ∀ (ψ : ∀ N : ℕ, d ≤ N → Fin d → AddCircle.Sobolev 1 1),
      (∀ N hN, Orthonormal ℝ (fun m : Fin d ↦ AddCircle.Sobolev.toLp 1 1 (ψ N hN m))) →
      ∀ (N : ℕ) (hN : d ≤ N) (y : EuclideanSpace ℝ (Fin d)),
        ‖AddCircle.Sobolev.toLp 1 1 (∑ m : Fin d, ⟪u m, y⟫_ℝ • ψ N hN m)‖ = ‖y‖ := by
    intro ψ hψ N hN y
    have htoLp : AddCircle.Sobolev.toLp 1 1 (∑ m : Fin d, ⟪u m, y⟫_ℝ • ψ N hN m) =
        isoOfBasis u (fun m ↦ AddCircle.Sobolev.toLp 1 1 (ψ N hN m)) (hψ N hN) y := by
      simp [map_sum, map_smul, isoOfBasis_apply]
    rw [htoLp, (isoOfBasis u (fun m ↦ AddCircle.Sobolev.toLp 1 1 (ψ N hN m)) (hψ N hN)).norm_map]
  have hmmssqv_eval : ∀ (ψ : ∀ N : ℕ, d ≤ N → Fin d → AddCircle.Sobolev 1 1),
      (∀ N hN, Orthonormal ℝ (fun m : Fin d ↦ AddCircle.Sobolev.toLp 1 1 (ψ N hN m))) →
      (∀ N hN m, truncSSQVOp α N (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
          (ψ N hN m))) =
        (truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ : ℂ) •
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (ψ N hN m))) →
      ∀ (N : ℕ) (hN : d ≤ N),
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          spatialSpectralQuadForm α (∑ m : Fin d, ⟪u m, x i⟫_ℝ • ψ N hN m) =
        (n : ℝ)⁻¹ * ∑ m : Fin d,
          truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ *
            sigmaPad (dataMatrix x) m ^ 2 := by
    intro ψ hψ hψ_eig N hN
    let ψ_f : Fin d → lp (fun _ : ℤ ↦ ℂ) 2 := fun m ↦
      fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (ψ N hN m))
    have hψ_supp : ∀ (m : Fin d) (k : ℤ), N < k.natAbs → ψ_f m k = 0 := fun m k hk ↦ by
      have hrow := congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z k) (hψ_eig N hN m)
      have hnot : ¬ k.natAbs ≤ N := Nat.not_le_of_gt hk
      dsimp only [ψ_f] at hrow ⊢
      rw [truncSSQVOp_apply, ite_eq_right hnot, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (truncSSQVEigenvalue_pos hα N _).ne')
    have hψ_ortho : Orthonormal ℂ ψ_f := by
      rw [orthonormal_iff_ite]
      intro m₁ m₂
      have hre : (⟪ψ_f m₁, ψ_f m₂⟫_ℂ).re = if m₁ = m₂ then 1 else 0 := by
        dsimp only [ψ_f]
        rw [inner_fourierSeqCLM_re, ← (AddCircle.Sobolev.equivLpZero 1).inner_map_map]
        simp only [← AddCircle.Sobolev.toLp_zero 1,
          AddCircle.Sobolev.toLp_inclusion 1 (Nat.zero_le 1)]
        exact orthonormal_iff_ite.mp (hψ N hN) m₁ m₂
      have him : (⟪ψ_f m₁, ψ_f m₂⟫_ℂ).im = 0 := inner_fourierSeqCLM_im _ _
      by_cases h12 : m₁ = m₂
      · rw [ite_eq_left h12] at hre ⊢
        exact Complex.ext (hre.trans Complex.one_re.symm) (him.trans Complex.one_im.symm)
      · rw [ite_eq_right h12] at hre ⊢
        exact Complex.ext (hre.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm)
    have hterm : ∀ i : Fin n,
        spatialSpectralQuadForm α (∑ m : Fin d, ⟪u m, x i⟫_ℝ • ψ N hN m) =
          ∑ m : Fin d, truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ *
            ⟪u m, x i⟫_ℝ ^ 2 := fun i ↦ by
      let f_i := ∑ m : Fin d, ⟪u m, x i⟫_ℝ • ψ N hN m
      have hf_supp : ∀ k : ℤ, N < k.natAbs → f_i.coeff k = 0 := fun k hk ↦ by
        simp only [f_i, AddCircle.Sobolev.coeff_sum, AddCircle.Sobolev.coeff_smul,
          Complex.real_smul]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hm0 : ψ_f m k = 0 := hψ_supp m k hk
        simp only [ψ_f, fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion] at hm0
        rw [hm0, mul_zero]
      rw [spatialSpectralQuadForm_eq_re_inner_truncSSQVOp_of_support hα.le N hf_supp]
      have hf_eq : fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f_i) =
          ∑ m : Fin d, (⟪u m, x i⟫_ℝ : ℂ) • ψ_f m := by
        simp only [f_i, map_sum, map_smul, ψ_f]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact (Complex.coe_smul _ _).symm
      have hTf : truncSSQVOp α N (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f_i)) =
          ∑ m : Fin d,
            ((⟪u m, x i⟫_ℝ * truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ :
              ℝ) : ℂ) • ψ_f m := by
        rw [hf_eq, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, hψ_eig N hN m, smul_smul, ← Complex.ofReal_mul]
      rw [hTf, hf_eq, sum_inner, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single m]
      · rw [inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp hψ_ortho m m, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
          Complex.ofReal_re]
        ring
      · intro l _ hlm
        rw [inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp hψ_ortho m l, ite_eq_right_iff.mpr (fun h ↦ absurd h hlm.symm),
          mul_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    rw [mul_right_inj' hn0]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsq := sum_inner_leftSingularVec_mul x m m
    simp only [↓reduceIte, ← sq, ← leftSingularBasis_apply] at hsq
    rw [hsq]
  have htend_mmssqv_of : ∀ (ψ : ∀ N : ℕ, d ≤ N → Fin d → AddCircle.Sobolev 1 1),
      (∀ N hN, Orthonormal ℝ (fun m : Fin d ↦ AddCircle.Sobolev.toLp 1 1 (ψ N hN m))) →
      (∀ N hN m, truncSSQVOp α N (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
          (ψ N hN m))) =
        (truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ : ℂ) •
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (ψ N hN m))) →
      Tendsto (fun N : ℕ ↦
        if hN : d ≤ N then (n : ℝ)⁻¹ * ∑ i : Fin n,
          spatialSpectralQuadForm α (∑ m : Fin d, ⟪u m, x i⟫_ℝ • ψ N hN m) else 0)
        atTop
        (𝓝 ((n : ℝ)⁻¹ * ∑ m : Fin d,
          (wholeLineSSQVOp α).sortedEigenvalue m.1 * sigmaPad (dataMatrix x) m ^ 2)) := by
    intro ψ hψ hψ_eig
    have hlim : Tendsto (fun N : ℕ ↦ (n : ℝ)⁻¹ * ∑ m : Fin d,
        (if hN : m.1 < 2 * N + 1 then truncSSQVEigenvalue α N ⟨m.1, hN⟩ else 0) *
          sigmaPad (dataMatrix x) m ^ 2)
        atTop
        (𝓝 ((n : ℝ)⁻¹ * ∑ m : Fin d,
          (wholeLineSSQVOp α).sortedEigenvalue m.1 * sigmaPad (dataMatrix x) m ^ 2)) := by
      refine tendsto_const_nhds.mul (tendsto_finset_sum_loc _ fun m _ ↦ ?_)
      exact (tendsto_truncSSQVEigenvalue hα m.1).mul tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N hN
    rw [dite_eq_left hN, hmmssqv_eval ψ hψ hψ_eig N hN]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left (lt_two_mul_add_one_of_le hN m)]
  have hmode_conv : ∀ m : Fin d,
      ∃ ξm : ℕ → ℝ, (∀ N : ℕ, ξm N = 1 ∨ ξm N = -1) ∧
        Tendsto (fun N : ℕ ↦
          if hN : d ≤ N then ξm N • φSeq N hN m else 0)
          atTop (𝓝 (ssqvEigenSobolev hα m.1)) := fun m ↦ by
    obtain ⟨ξm, hξm, htend, _, _⟩ := exists_sign_aligned_tendsto_truncSSQVEigenSobolev hα m.1 d
      (fun N hN ↦ φSeq N hN m) (fun N hN ↦ lt_two_mul_add_one_of_le hN m)
      (fun N hN ↦ (hφ_ortho N hN).1 m) (fun N hN ↦ hφ_eig N hN m)
    exact ⟨ξm, hξm, htend⟩
  refine ⟨fun N hN y ↦ hiso_of φSeq hφ_ortho N hN y,
    by simpa only [mmssqv_def, ΦSeq, LinearMap.coe_mk, AddHom.coe_mk] using
      htend_mmssqv_of φSeq hφ_ortho hφ_eig,
    ?_⟩
  let ξ : ℕ → Fin d → ℝ := fun N m ↦ ε m * (hmode_conv m).choose N
  have hξ_pm : ∀ N m, ξ N m = 1 ∨ ξ N m = -1 := fun N m ↦ by
    rcases hε m with h1 | h1 <;> rcases (hmode_conv m).choose_spec.1 N with h2 | h2 <;>
      simp [ξ, h1, h2]
  let ψA : ∀ N : ℕ, d ≤ N → Fin d → AddCircle.Sobolev 1 1 := fun N hN m ↦ ξ N m • φSeq N hN m
  have hψA_ortho : ∀ (N : ℕ) (hN : d ≤ N),
      Orthonormal ℝ (fun m : Fin d ↦ AddCircle.Sobolev.toLp 1 1 (ψA N hN m)) := by
    intro N hN
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    dsimp only [ψA]
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp (hφ_ortho N hN) m₁ m₂]
    by_cases h12 : m₁ = m₂
    · subst h12; simp only [↓reduceIte, mul_one]
      rcases hξ_pm N m₁ with h | h <;> rw [h] <;> norm_num
    · simp [h12]
  have hψA_eig : ∀ (N : ℕ) (hN : d ≤ N) (m : Fin d),
      truncSSQVOp α N (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1)
        (ψA N hN m))) =
        (truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ : ℂ) •
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (ψA N hN m)) := by
    intro N hN m
    dsimp only [ψA]
    rw [map_smul, map_smul]
    calc truncSSQVOp α N ((ξ N m : ℝ) •
          fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN m)))
        = truncSSQVOp α N ((ξ N m : ℂ) •
            fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN m))) := by
          congr 1
      _ = (ξ N m : ℂ) • truncSSQVOp α N
            (fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN m))) :=
          map_smul _ _ _
      _ = (ξ N m : ℂ) • ((truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ : ℂ) •
            fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN m))) := by
          rw [hφ_eig N hN m]
      _ = (truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ : ℂ) •
            ((ξ N m : ℂ) •
              fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN m))) :=
          smul_comm _ _ _
      _ = (truncSSQVEigenvalue α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩ : ℂ) •
            ((ξ N m : ℝ) •
              fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) (φSeq N hN m))) := by
          congr 1
  refine ⟨ξ, hξ_pm, ?_, ?_, ?_⟩
  · exact fun N hN y ↦ hiso_of ψA hψA_ortho N hN y
  · simpa only [mmssqv_def, LinearMap.coe_mk, AddHom.coe_mk] using
      htend_mmssqv_of ψA hψA_ortho hψA_eig
  · intro y
    have hH1 : Tendsto (fun N : ℕ ↦
        if hN : d ≤ N then ∑ m : Fin d, ⟪u m, y⟫_ℝ • (ξ N m • φSeq N hN m) else 0)
        atTop (𝓝 (Φ_opt y)) := by
      have ht_sum : Tendsto (fun N : ℕ ↦ ∑ m : Fin d, ⟪u m, y⟫_ℝ • (ε m •
          (if hN : d ≤ N then (hmode_conv m).choose N • φSeq N hN m else 0)))
          atTop (𝓝 (∑ m : Fin d, ⟪u m, y⟫_ℝ • (ε m • ssqvEigenSobolev hα m.1))) :=
        tendsto_finset_sum_loc _ fun m _ ↦
          tendsto_const_nhds.smul (tendsto_const_nhds.smul (hmode_conv m).choose_spec.2)
      refine ht_sum.congr' ?_
      filter_upwards [eventually_ge_atTop d] with N hN
      rw [dite_eq_left hN]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dite_eq_left hN, smul_smul, smul_smul, smul_smul]
      congr 1
      dsimp only [ξ]
      ring
    refine ⟨hH1, ?_, ?_⟩
    · exact (AddCircle.Sobolev.toLp 1 1).continuous.continuousAt.tendsto.comp hH1
    · exact (AddCircle.Sobolev.toContinuousMap 1 le_rfl).continuous.continuousAt.tendsto.comp hH1

/-- **Theorem 2 (`thm2`, arbitrary minimizer version)**: when the singular values of `X` are
distinct and positive, every `L²`-isometric minimizer `Φ` of `mmssqv α x` (`α > 0`) is the
`H¹`, `L²`, and `C⁰` limit of truncated eigenbasis isometries constructed from
`truncSSQVEigenSobolev`. -/
theorem thm2_of_minimizer {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ m : Fin d, 0 < sigmaPad (dataMatrix x) m)
    (Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
    (hiso : ∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖)
    (hmin : mmssqv α x Φ =
      (n : ℝ)⁻¹ * ∑ m : Fin d,
        (wholeLineSSQVOp α).sortedEigenvalue m * sigmaPad (dataMatrix x) m ^ 2) :
    let u := leftSingularBasis (dataMatrix x)
    ∃ ξ : ℕ → Fin d → ℝ, (∀ N m, ξ N m = 1 ∨ ξ N m = -1) ∧
      let ΦSeq : ∀ N : ℕ, d ≤ N → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 :=
        fun N hN ↦
          { toFun y := ∑ m : Fin d, ⟪u m, y⟫_ℝ •
              (ξ N m • truncSSQVEigenSobolev hα N
                ⟨m.1, Nat.lt_of_lt_of_le m.2 (by omega)⟩)
            map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
            map_smul' r y := by
              simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum,
                mul_assoc] }
      (∀ (N : ℕ) (hN : d ≤ N) (y : EuclideanSpace ℝ (Fin d)),
        ‖AddCircle.Sobolev.toLp 1 1 (ΦSeq N hN y)‖ = ‖y‖) ∧
      Tendsto (fun N : ℕ ↦ if hN : d ≤ N then mmssqv α x (ΦSeq N hN) else 0)
        atTop (𝓝 (mmssqv α x Φ)) ∧
      (∀ y : EuclideanSpace ℝ (Fin d),
        Tendsto (fun N : ℕ ↦ if hN : d ≤ N then ΦSeq N hN y else 0) atTop (𝓝 (Φ y)) ∧
        Tendsto (fun N : ℕ ↦ AddCircle.Sobolev.toLp 1 1
          (if hN : d ≤ N then ΦSeq N hN y else 0))
          atTop (𝓝 (AddCircle.Sobolev.toLp 1 1 (Φ y))) ∧
        Tendsto (fun N : ℕ ↦ AddCircle.Sobolev.toContinuousMap 1 le_rfl
          (if hN : d ≤ N then ΦSeq N hN y else 0))
          atTop (𝓝 (AddCircle.Sobolev.toContinuousMap 1 le_rfl (Φ y)))) := by
  intro u
  have hpm := (mmssqv_unique_minimizer hα hn Φ hiso x hstrict hpos).mp hmin
  obtain ⟨ε, hε, hΦ_eq⟩ := eq_sum_sign_ssqvEigenSobolev_of_minimizer hα Φ x hpm
  obtain ⟨_, _, ξ, hξ, hiso_A, htend_A, hconv⟩ := thm2 hα hn x
    (fun N hN m ↦ truncSSQVEigenSobolev hα N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩)
    (fun N hN ↦ by
      rw [orthonormal_iff_ite]
      intro m₁ m₂
      have hor := orthonormal_iff_ite.mp (orthonormal_toLp_truncSSQVEigenSobolev hα N)
        ⟨m₁.1, lt_two_mul_add_one_of_le hN m₁⟩ ⟨m₂.1, lt_two_mul_add_one_of_le hN m₂⟩
      by_cases h12 : m₁ = m₂
      · subst h12; simp at hor; simpa
      · have hne : (⟨m₁.1, lt_two_mul_add_one_of_le hN m₁⟩ : Fin (2 * N + 1)) ≠
            ⟨m₂.1, lt_two_mul_add_one_of_le hN m₂⟩ := fun h ↦
          h12 (Fin.ext (Fin.mk.inj h))
        simpa [h12, hne] using hor)
    (fun N hN m ↦ by
      rw [fourierSeqCLM_truncSSQVEigenSobolev]
      exact truncSSQVOp_eigenvector α N ⟨m.1, lt_two_mul_add_one_of_le hN m⟩)
    ε hε
  refine ⟨ξ, hξ, hiso_A, hmin ▸ htend_A, fun y ↦ ?_⟩
  have hy := hΦ_eq y
  simpa only [u, ← hy, LinearMap.coe_mk, AddHom.coe_mk] using hconv y

/-- Subtype of `L²`-isometric linear embeddings `Φ : ℝ^d → AddCircle.Sobolev 1 1` attaining
the optimal MMSSQV value on dataset `x` for smoothing weight `α`. -/
@[expose] def OptimalMMSSQVIsometry {d n : ℕ} (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Type :=
  {Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 //
    (∀ y : EuclideanSpace ℝ (Fin d), ‖AddCircle.Sobolev.toLp 1 1 (Φ y)‖ = ‖y‖) ∧
    mmssqv α x Φ =
      (n : ℝ)⁻¹ * ∑ m : Fin d,
        (wholeLineSSQVOp α).sortedEigenvalue m * sigmaPad (dataMatrix x) m ^ 2}

private def signedSSQVMap {d n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1}) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1 where
  toFun y := ∑ m : Fin d, ⟪leftSingularBasis (dataMatrix x) m, y⟫_ℝ •
    (ε.1 m • ssqvEigenSobolev hα m.1)
  map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum, mul_assoc]

private lemma signedSSQVMap_apply {d n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1})
    (y : EuclideanSpace ℝ (Fin d)) :
    signedSSQVMap hα x ε y = ∑ m : Fin d, ⟪leftSingularBasis (dataMatrix x) m, y⟫_ℝ •
      (ε.1 m • ssqvEigenSobolev hα m.1) :=
  rfl

private def toOptimalMMSSQVIsometry {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1}) :
    OptimalMMSSQVIsometry α x :=
  ⟨signedSSQVMap hα x ε, by
    simpa only [signedSSQVMap, LinearMap.coe_mk, AddHom.coe_mk] using
      mmssqv_attained hα hn x ε.1 ε.2⟩

private def negSignTuple {d : ℕ}
    (ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1}) :
    {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1} :=
  ⟨fun m ↦ -ε.1 m, fun m ↦ (ε.2 m).elim
    (fun h ↦ Or.inr (by dsimp only; rw [h]))
    (fun h ↦ Or.inl (by dsimp only; rw [h, neg_neg]))⟩

private lemma signedSSQVMap_negSignTuple {d n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1}) :
    signedSSQVMap hα x (negSignTuple ε) = -signedSSQVMap hα x ε := by
  ext y
  simp only [LinearMap.neg_apply, signedSSQVMap_apply, negSignTuple, neg_smul, smul_neg,
    Finset.sum_neg_distrib]

private lemma toOptimalMMSSQVIsometry_bijective {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ m : Fin d, 0 < sigmaPad (dataMatrix x) m) :
    Function.Bijective (toOptimalMMSSQVIsometry hα hn x) := by
  refine ⟨?_, ?_⟩
  · intro ε₁ ε₂ heq
    refine Subtype.ext (funext fun m ↦ ?_)
    have hval := congrArg (fun Φ : OptimalMMSSQVIsometry α x ↦
      Φ.1 (leftSingularBasis (dataMatrix x) m)) heq
    dsimp only [toOptimalMMSSQVIsometry, signedSSQVMap_apply] at hval
    have hsum_eval : ∀ ε : Fin d → ℝ,
        (∑ j : Fin d, ⟪leftSingularBasis (dataMatrix x) j,
            leftSingularBasis (dataMatrix x) m⟫_ℝ • (ε j • ssqvEigenSobolev hα j.1)) =
          ε m • ssqvEigenSobolev hα m.1 := fun ε ↦ by
      rw [Finset.sum_eq_single m]
      · rw [orthonormal_iff_ite.mp (leftSingularBasis (dataMatrix x)).orthonormal m m,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
      · intro j _ hjm
        rw [orthonormal_iff_ite.mp (leftSingularBasis (dataMatrix x)).orthonormal j m,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjm), zero_smul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_eval ε₁.1, hsum_eval ε₂.1] at hval
    have hnorm1 : AddCircle.Sobolev.toLp 1 1 (ssqvEigenSobolev hα m.1) ≠ 0 := fun h0 ↦ by
      have hn1 := (orthonormal_toLp_ssqvEigenSobolev hα).1 m.1
      dsimp only at hn1
      rw [h0, norm_zero] at hn1
      exact zero_ne_one hn1
    have hsobolev_ne : ssqvEigenSobolev hα m.1 ≠ 0 := fun h0 ↦ by
      apply hnorm1; rw [h0, map_zero]
    exact smul_left_injective ℝ hsobolev_ne hval
  · intro Φ
    have hpm := (mmssqv_unique_minimizer hα hn Φ.1 Φ.2.1 x hstrict hpos).mp Φ.2.2
    obtain ⟨ε, hε, hΦ_eq⟩ := eq_sum_sign_ssqvEigenSobolev_of_minimizer hα Φ.1 x hpm
    refine ⟨⟨ε, hε⟩, Subtype.ext (LinearMap.ext fun y ↦ ?_)⟩
    exact (hΦ_eq y).symm

private def signTupleEquiv (d : ℕ) :
    {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1} ≃ (Fin d → Bool) where
  toFun ε m := decide (ε.1 m = 1)
  invFun b := ⟨fun m ↦ if b m then 1 else -1, fun m ↦ by
    by_cases hb : b m <;> simp [hb]⟩
  left_inv ε := Subtype.ext <| funext fun m ↦ by
    rcases ε.2 m with hm | hm
    · simp only [hm, decide_true, ↓reduceIte]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hm, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
  right_inv b := funext fun m ↦ by
    by_cases hb : b m
    · simp only [hb, ↓reduceIte, decide_true]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hne, decide_false]

private lemma signTupleEquiv_negSignTuple {d : ℕ}
    (ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1}) :
    signTupleEquiv d (negSignTuple ε) = fun m ↦ !(signTupleEquiv d ε m) := by
  funext m
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases ε.2 m with hm | hm
  · simp [signTupleEquiv, negSignTuple, hm, hne]
  · simp [signTupleEquiv, negSignTuple, hm, hne]

private def boolFlipSetoid (d : ℕ) : Setoid (Fin d → Bool) where
  r a b := a = b ∨ a = fun m ↦ !(b m)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm)
       (fun hneg ↦ Or.inr (funext fun m ↦ by rw [hneg, Bool.not_not])),
     fun h1 h2 ↦ by
       rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
       · exact Or.inl rfl
       · exact Or.inr h2
       · exact Or.inr h1
       · exact Or.inl (funext fun m ↦ by simp [h1, h2])⟩

/-- **Section 5 sign ambiguity (`numericalAndrews.tex:766`)**: when singular values are distinct
and positive (`α > 0`, `n ≥ 1`), the type `OptimalMMSSQVIsometry α x` of optimal `L²`-isometric
MMSSQV embeddings has cardinality `2^d` and is in bijection with sign vectors
`ε : Fin d → {1, -1}` via `y ↦ ∑ m, ⟪u_m, y⟫ (ε_m ssqvEigenSobolev hα m)`. -/
theorem optimalSignChoices_card {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ m : Fin d, 0 < sigmaPad (dataMatrix x) m) :
    Nat.card (OptimalMMSSQVIsometry α x) = 2 ^ d ∧
      Function.Bijective
        (fun ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1} ↦
          (Subtype.mk
            ({ toFun y := ∑ m : Fin d, ⟪leftSingularBasis (dataMatrix x) m, y⟫_ℝ •
                (ε.1 m • ssqvEigenSobolev hα m.1)
               map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
               map_smul' r y := by
                 simp only [inner_smul_right, RingHom.id_apply, smul_smul,
                   Finset.smul_sum, mul_assoc] } :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
            (mmssqv_attained hα hn x ε.1 ε.2) : OptimalMMSSQVIsometry α x)) := by
  classical
  have hbij := toOptimalMMSSQVIsometry_bijective hα hn x hstrict hpos
  have heq : (fun ε : {ε : Fin d → ℝ // ∀ m : Fin d, ε m = 1 ∨ ε m = -1} ↦
      (Subtype.mk
        ({ toFun y := ∑ m : Fin d, ⟪leftSingularBasis (dataMatrix x) m, y⟫_ℝ •
            (ε.1 m • ssqvEigenSobolev hα m.1)
           map_add' y z := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
           map_smul' r y := by
             simp only [inner_smul_right, RingHom.id_apply, smul_smul,
               Finset.smul_sum, mul_assoc] } :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] AddCircle.Sobolev 1 1)
        (mmssqv_attained hα hn x ε.1 ε.2) : OptimalMMSSQVIsometry α x)) =
      toOptimalMMSSQVIsometry hα hn x := by
    funext ε; rfl
  refine ⟨?_, heq ▸ hbij⟩
  have e := (Equiv.ofBijective _ hbij).symm.trans (signTupleEquiv d)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Equivalence relation on optimal MMSSQV embeddings identifying each embedding `Φ` with its
global plot negation `-Φ` (`Φ₁ = Φ₂ ∨ Φ₁ = -Φ₂`). -/
def signFlipSetoid {d n : ℕ} (α : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Setoid (OptimalMMSSQVIsometry α x) where
  r Φ₁ Φ₂ := Φ₁.1 = Φ₂.1 ∨ Φ₁.1 = -Φ₂.1
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm)
       (fun hneg ↦ Or.inr (by rw [hneg, neg_neg])),
     fun h₁ h₂ ↦ by
       rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
       · exact Or.inl (h₁.trans h₂)
       · exact Or.inr (h₁.trans h₂)
       · exact Or.inr (by rw [h₁, h₂])
       · exact Or.inl (by rw [h₁, h₂, neg_neg])⟩

/-- **Section 5 projective sign count (`numericalAndrews.tex:766`)**: for `α > 0`, `n ≥ 1`, and
`1 ≤ d`, when singular values are distinct and positive, identifying each optimal MMSSQV
embedding with its global negation `Φ ↔ -Φ` yields `2^{d - 1}` equivalence classes. -/
theorem optimalSignChoices_quotient_card {d n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hd : 1 ≤ d) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hstrict : StrictAnti (sigmaPad (dataMatrix x)))
    (hpos : ∀ m : Fin d, 0 < sigmaPad (dataMatrix x) m) :
    Nat.card (Quotient (signFlipSetoid α x)) = 2 ^ (d - 1) := by
  let eOpt := Equiv.ofBijective _ (toOptimalMMSSQVIsometry_bijective hα hn x hstrict hpos)
  let eBool : OptimalMMSSQVIsometry α x ≃ (Fin d → Bool) :=
    eOpt.symm.trans (signTupleEquiv d)
  have hrel : ∀ Φ₁ Φ₂ : OptimalMMSSQVIsometry α x,
      (signFlipSetoid α x).r Φ₁ Φ₂ ↔ (boolFlipSetoid d).r (eBool Φ₁) (eBool Φ₂) := by
    intro Φ₁ Φ₂
    constructor
    · rintro (h | h)
      · left; exact congrArg eBool (Subtype.ext h)
      · right
        have h1 : Φ₁ = eOpt (negSignTuple (eOpt.symm Φ₂)) := by
          refine Subtype.ext (h.trans ?_)
          have h2 : Φ₂.1 = signedSSQVMap hα x (eOpt.symm Φ₂) := by
            have he := congrArg Subtype.val (eOpt.apply_symm_apply Φ₂)
            exact he.symm
          rw [h2, ← signedSSQVMap_negSignTuple]
          rfl
        have h1' : eOpt.symm Φ₁ = negSignTuple (eOpt.symm Φ₂) := by
          rw [h1, eOpt.symm_apply_apply]
        dsimp only [eBool, Equiv.trans_apply]
        rw [h1', signTupleEquiv_negSignTuple]
    · rintro (h | h)
      · left; exact congrArg Subtype.val (eBool.injective h)
      · right
        have h1' : eOpt.symm Φ₁ = negSignTuple (eOpt.symm Φ₂) := by
          apply (signTupleEquiv d).injective
          calc signTupleEquiv d (eOpt.symm Φ₁) = eBool Φ₁ := rfl
            _ = fun m ↦ !(eBool Φ₂ m) := h
            _ = signTupleEquiv d (negSignTuple (eOpt.symm Φ₂)) :=
              (signTupleEquiv_negSignTuple (eOpt.symm Φ₂)).symm
        have h1 : Φ₁ = eOpt (negSignTuple (eOpt.symm Φ₂)) :=
          eOpt.symm.injective (h1'.trans (eOpt.symm_apply_apply _).symm)
        have h2 : Φ₂.1 = signedSSQVMap hα x (eOpt.symm Φ₂) :=
          (congrArg Subtype.val (eOpt.apply_symm_apply Φ₂)).symm
        rw [congrArg Subtype.val h1, h2]
        exact signedSSQVMap_negSignTuple hα x (eOpt.symm Φ₂)
  let qEquiv : Quotient (signFlipSetoid α x) ≃ Quotient (boolFlipSetoid d) :=
    { toFun := Quotient.lift (fun Φ ↦ Quotient.mk _ (eBool Φ)) fun _ _ hab ↦
        Quotient.sound ((hrel _ _).mp hab)
      invFun := Quotient.lift (fun b ↦ Quotient.mk _ (eBool.symm b)) fun _ _ hab ↦
        Quotient.sound ((hrel _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hab))
      left_inv q := by
        induction q using Quotient.inductionOn with | _ Φ =>
        simp
      right_inv q := by
        induction q using Quotient.inductionOn with | _ b =>
        simp }
  let i₀ : Fin d := ⟨0, hd⟩
  let toDiff : (Fin d → Bool) → (Fin (d - 1) → Bool) := fun a i ↦
    xor (a i₀) (a ⟨i.1 + 1, by omega⟩)
  have hinv : ∀ a b : Fin d → Bool, boolFlipSetoid d a b → toDiff a = toDiff b := by
    intro a b hab
    funext i
    rcases hab with rfl | hneg
    · rfl
    · simp only [toDiff, hneg, Bool.not_xor_not]
  let f : Quotient (boolFlipSetoid d) → (Fin (d - 1) → Bool) := Quotient.lift toDiff hinv
  have hinj : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | _ a =>
    induction q₂ using Quotient.inductionOn with | _ b =>
    refine Quotient.sound ?_
    change toDiff a = toDiff b at hq
    by_cases h0 : a i₀ = b i₀
    · left
      funext j
      by_cases hj : j.1 = 0
      · exact (congrArg a (Fin.ext hj)).trans (h0.trans (congrArg b (Fin.ext hj)).symm)
      · have hj' : j.1 - 1 < d - 1 := by omega
        have hi := congrFun hq ⟨j.1 - 1, hj'⟩
        have hidx : (⟨(j.1 - 1) + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
        simp only [toDiff, h0, hidx] at hi
        cases ha : a j <;> cases hb : b i₀ <;> cases hbj : b j <;>
          simp only [ha, hb, hbj] at hi ⊢ <;>
          (revert hi; decide)
    · right
      funext j
      have h0n : a i₀ = !(b i₀) := by cases ha : a i₀ <;> cases hb : b i₀ <;> simp_all
      by_cases hj : j.1 = 0
      · exact (congrArg a (Fin.ext hj)).trans (h0n.trans (congrArg (fun x ↦ !(b x))
          (Fin.ext hj)).symm)
      · have hj' : j.1 - 1 < d - 1 := by omega
        have hi := congrFun hq ⟨j.1 - 1, hj'⟩
        have hidx : (⟨(j.1 - 1) + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
        simp only [toDiff, h0n, hidx] at hi
        cases ha : a j <;> cases hb : b i₀ <;> cases hbj : b j <;>
          simp only [ha, hb, hbj] at hi ⊢ <;>
          (revert hi; decide)
  have hsurj : Function.Surjective f := fun g ↦ by
    let a : Fin d → Bool := fun j ↦ if hj : j.1 = 0 then false else g ⟨j.1 - 1, by omega⟩
    refine ⟨Quotient.mk _ a, ?_⟩
    funext i
    have hi0 : i₀.1 = 0 := rfl
    have his : ((⟨i.1 + 1, by omega⟩ : Fin d)).1 ≠ 0 := by simp
    change xor (a i₀) (a ⟨i.1 + 1, by omega⟩) = g i
    simp only [a, hi0, his, ↓reduceDIte, Bool.false_xor, Nat.add_sub_cancel]
  rw [Nat.card_congr (qEquiv.trans (Equiv.ofBijective f ⟨hinj, hsurj⟩)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end Papers.arxiv_2304_13239
