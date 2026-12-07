module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v2),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2308_13887.PGSTAndPST

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Real.Irrational

/-!
# Periodicity in Blow-Up Graphs (Section 6)

This module formalizes Section 6 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v2`), under standard Lean axioms.

## Main declarations

- **Theorem 5**:
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_iff`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_forall_iff`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_of_exists_two_le`,
  `Papers.arxiv_2308_13887.isPeriodicAt_of_isPeriodicAt_blowUp`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_one_coneGraph_cycleGraph_four`,
  `Papers.arxiv_2308_13887.not_isPeriodicAt_blowUp_two_coneGraph_cycleGraph_four`,
  `Papers.arxiv_2308_13887.not_isPeriodicAt_blowUp_two_pathGraph_two_half_pi`.
- **Example 3**:
  `Papers.arxiv_2308_13887.spectralProj_coneGraph_apex_pos`,
  `Papers.arxiv_2308_13887.spectralProj_coneGraph_apex_neg`,
  `Papers.arxiv_2308_13887.spectralProj_coneGraph_apex_ne`,
  `Papers.arxiv_2308_13887.eigenvalueSupport_coneGraph_apex`,
  `Papers.arxiv_2308_13887.isPeriodicAt_coneGraph_apex`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_coneGraph_apex_iff`,
  `Papers.arxiv_2308_13887.not_isPeriodicAt_blowUp_coneGraph_apex_claimed_time`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_coneGraph_apex_of_isSquare`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_coneGraph_apex_of_zero`,
  `Papers.arxiv_2308_13887.not_isPeriodicAt_blowUp_coneGraph_apex_of_pos_of_not_isSquare`.
- **Proposition 3 — counterexample and sharp repair**:
  `Papers.arxiv_2308_13887.not_prop3_blowUp_periodicity`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_forall_iff_quantumWalk_eq_one`,
  `Papers.arxiv_2308_13887.isPeriodicGraph_blowUp_of_quantumWalk_eq_one`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v2`),
Section 6.

## Formalization Notes

- **Theorem 5 (`\label{per}`, `arXiv_Version_2.tex:344`)**: The statement omits `n ≥ 2` for the
  squarefree-multiple characterization and `n`-independence (when `n = 1`, `blowUp 1 G ≃g G`,
  which can be periodic even when `blowUp 2 G` is not, e.g., `coneGraph (cycleGraph 4)`), and
  requires phase factor `+1` (`G.quantumWalk τ u u = 1`) for periodicity at `τ / n`.
- **Example 3 (`\label{cone}`, `arXiv_Version_2.tex:353`)**: The paper correctly notes that
  `blowUp n (coneGraph H)` is periodic at `(j, none)` iff `IsSquare (k^2 + 4m) ∨ k = 0` (`n ≥ 2`),
  but incorrectly states that the period in both cases is `2π / (n √(k^2 + 4m))` (in fact
  `0 < λ₊ < √(k^2 + 4m)` forces `(coneGraph H).quantumWalk (2π / √(k^2 + 4m)) none none ≠ 1`,
  so `2π / (n √(k^2 + 4m))` fails for all `n ≥ 2` and `m ≥ 1`). The sharp period is
  `2π / (n * gcd((k + r)/2, (k - r)/2))` when `k^2 + 4m = r^2`, and `2π / (n √m)` when `k = 0`.
- **Proposition 3 (`\label{p4}`, `arXiv_Version_2.tex:359`)**: The unqualified claim that
  periodicity of `G` at `τ` implies periodicity of `blowUp n G` at `τ / n` is false for
  `G = pathGraph 2` at `τ = π` and `n = 2` (`pathGraph 2` has phase factor `-1` at `τ = π`).
  We refute the literal statement and prove the sharp repair: for `n ≥ 2`, `blowUp n G` is
  periodic at `τ / n` iff `0 < τ` and `∀ u, G.quantumWalk τ u u = 1`.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2308_13887

/-! ### 1. Theorem 5 — Periodicity in Blow-Up Graphs -/

section TheoremFive

private lemma exp_eq_one_of_sum_weighted_eq_one {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (φ : ι → ℝ) (hw_pos : ∀ i ∈ S, 0 < w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (heq : ∑ i ∈ S, Complex.exp (Complex.I * (φ i : ℂ)) * (w i : ℂ) = 1) :
    ∀ i ∈ S, Complex.exp (Complex.I * (φ i : ℂ)) = 1 := by
  have hre := congrArg Complex.re heq
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.one_re] at hre
  have hcos_eq : ∀ i ∈ S, (Complex.exp (Complex.I * (φ i : ℂ))).re = Real.cos (φ i) := fun i _ ↦ by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hdiff : ∑ i ∈ S, (1 - Real.cos (φ i)) * w i = 0 := by
    have hsum1 : ∑ i ∈ S, (1 : ℝ) * w i = 1 := by simpa using hw_sum
    have hsum2 : ∑ i ∈ S, Real.cos (φ i) * w i = 1 := by
      rw [← hre]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hcos_eq i hi]
    calc ∑ i ∈ S, (1 - Real.cos (φ i)) * w i
        = ∑ i ∈ S, (1 * w i - Real.cos (φ i) * w i) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ i ∈ S, 1 * w i) - ∑ i ∈ S, Real.cos (φ i) * w i := Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by rw [hsum1, hsum2]
      _ = 0 := sub_self 1
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (φ i))) (le_of_lt (hw_pos i hi))).mp hdiff
  intro i hi
  have hcos : Real.cos (φ i) = 1 := by
    rcases mul_eq_zero.mp (hzero i hi) with h1 | h2
    · linarith
    · exact absurd h2 (ne_of_gt (hw_pos i hi))
  have hsin : Real.sin (φ i) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (φ i)
    rw [hcos, one_pow] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  rw [mul_comm, Complex.exp_ofReal_mul_I, hcos, hsin]
  norm_num

private lemma quantumWalk_diag_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (τ : ℝ) :
    G.quantumWalk τ u u = 1 ↔
      ∀ θ ∈ G.eigenvalueSupport u, Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = 1 := by
  constructor
  · intro hwalk
    rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport] at hwalk
    have hexp := exp_eq_one_of_sum_weighted_eq_one (G.eigenvalueSupport u)
      (fun θ ↦ G.spectralProj θ u u) (fun θ ↦ τ * θ)
      (fun θ hθ ↦ (G.mem_eigenvalueSupport_iff_spectralProj_diag_pos u θ).mp hθ)
      (G.sum_spectralProj_eigenvalueSupport_diag u)
      (by simpa [mul_assoc, Complex.ofReal_mul] using hwalk)
    intro θ hθ
    simpa [mul_assoc, Complex.ofReal_mul] using hexp θ hθ
  · intro hall
    rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport]
    have hcongr : ∑ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) =
        ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) :=
      Finset.sum_congr rfl fun θ hθ ↦ by rw [hall θ hθ, one_mul]
    rw [hcongr]
    exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u

/-- **Theorem 5, time characterization**: For `n ≥ 2`, `blowUp n G` is periodic
at `(j, u)` at time `t` iff `0 < t` and `G.quantumWalk (n * t) u u = 1` (i.e., `u` is periodic
in `G` at `n * t` with phase factor `+1`). -/
theorem isPeriodicAt_blowUp_iff {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : ZMod n) (u : V) (t : ℝ) :
    (blowUp n G).IsPeriodicAt (j, u) t ↔ 0 < t ∧ G.quantumWalk ((n : ℝ) * t) u u = 1 := by
  rw [(blowUp n G).isPeriodicAt_def, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨γ, hγ_norm, hwalk⟩
    have hdiag : (blowUp n G).quantumWalk t (j, u) (j, u) = γ :=
      (((blowUp n G).quantumWalk_mulVec_single_eq_smul_iff t (j, u) (j, u) γ).mp hwalk).1
    have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ_norm
    rw [(blowUp n G).quantumWalk_apply_eq_sum_eigenvalueSupport] at hdiag
    have hw_sum : ∑ μ ∈ (blowUp n G).eigenvalueSupport (j, u),
        (blowUp n G).spectralProj μ (j, u) (j, u) = 1 :=
      (blowUp n G).sum_spectralProj_eigenvalueSupport_diag (j, u)
    have heq_one : ∑ μ ∈ (blowUp n G).eigenvalueSupport (j, u),
        (γ⁻¹ * Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ))) *
          ((blowUp n G).spectralProj μ (j, u) (j, u) : ℂ) = 1 := by
      have h1 : γ⁻¹ * ∑ μ ∈ (blowUp n G).eigenvalueSupport (j, u),
          Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ)) *
            ((blowUp n G).spectralProj μ (j, u) (j, u) : ℂ) = 1 := by
        rw [hdiag, inv_mul_cancel₀ hγ_ne]
      rw [← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    obtain ⟨φ, hφ_arg⟩ : ∃ φ : ℝ, γ = Complex.exp (Complex.I * (φ : ℂ)) := by
      refine ⟨Complex.arg γ, ?_⟩
      have hpolar := Complex.norm_mul_exp_arg_mul_I γ
      rw [hγ_norm, Complex.ofReal_one, one_mul] at hpolar
      simpa [mul_comm] using hpolar.symm
    have heq_exp : ∀ μ ∈ (blowUp n G).eigenvalueSupport (j, u),
        Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ)) = γ := by
      have hcongr : ∑ μ ∈ (blowUp n G).eigenvalueSupport (j, u),
          Complex.exp (Complex.I * ((t * μ - φ : ℝ) : ℂ)) *
            ((blowUp n G).spectralProj μ (j, u) (j, u) : ℂ) = 1 := by
        rw [← heq_one]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [hφ_arg, ← Complex.exp_neg, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hcongr' := exp_eq_one_of_sum_weighted_eq_one ((blowUp n G).eigenvalueSupport (j, u))
        (fun μ ↦ (blowUp n G).spectralProj μ (j, u) (j, u)) (fun μ ↦ t * μ - φ)
        (fun μ hμ ↦ ((blowUp n G).mem_eigenvalueSupport_iff_spectralProj_diag_pos (j, u) μ).mp hμ)
        hw_sum hcongr
      intro μ hμ
      have hm := hcongr' μ hμ
      have hinv := congrArg (· * γ) hm
      rw [one_mul, hφ_arg, ← Complex.exp_add] at hinv
      convert hinv using 2
      push_cast; ring
    have hmem0 : (0 : ℝ) ∈ (blowUp n G).eigenvalueSupport (j, u) := by
      rw [eigenvalueSupport_blowUp hn G j u]; exact Finset.mem_insert_self 0 _
    have hγ1 : γ = 1 := by
      have h0 := heq_exp 0 hmem0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
      exact h0.symm
    rw [quantumWalk_diag_eq_one_iff]
    intro θ hθ
    by_cases hθ0 : θ = 0
    · subst hθ0; simp
    · have hmemn : (n : ℝ) * θ ∈ (blowUp n G).eigenvalueSupport (j, u) := by
        rw [eigenvalueSupport_blowUp hn G j u]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hθ)
      have hval := heq_exp ((n : ℝ) * θ) hmemn
      rw [hγ1] at hval
      convert hval using 2
      push_cast; ring
  · intro hwalk
    refine ⟨1, by simp, ((blowUp n G).quantumWalk_mulVec_single_eq_smul_iff t (j, u) (j, u) 1).mpr
      ⟨?_, by simp⟩⟩
    rw [quantumWalk_blowUp_apply_diag hn G t j u]
    have hall := (quantumWalk_diag_eq_one_iff G u ((n : ℝ) * t)).mp hwalk
    have hsum0 : ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) - 1) *
          (G.spectralProj θ u u : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun θ hθ ↦ ?_
      have h1 : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ) * (t : ℂ)) = 1 := by
        convert hall θ hθ using 2
        push_cast; ring
      rw [h1, sub_self, zero_mul]
    rw [hsum0, mul_zero, add_zero]

/-- **Theorem 5, algebraic characterization**: For `n ≥ 2`, all vertices in the
fiber `S_u = {(j, u) : j ∈ ZMod n}` are periodic in `blowUp n G` iff there exists `Δ = 1` or
squarefree `Δ > 1` such that every `θ ∈ G.eigenvalueSupport u` is an integer multiple of
`√Δ`. -/
theorem isPeriodicAt_blowUp_forall_iff {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (∀ j : ZMod n, ∃ τ : ℝ, (blowUp n G).IsPeriodicAt (j, u) τ) ↔
      ∃ Δ : ℕ, (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
        ∀ θ ∈ G.eigenvalueSupport u, ∃ b : ℤ, θ = (b : ℝ) * Real.sqrt Δ := by
  constructor
  · intro hall
    obtain ⟨τ, hτ⟩ := hall 0
    obtain ⟨hτ_pos, hwalk⟩ := (isPeriodicAt_blowUp_iff hn G 0 u τ).mp hτ
    have hexp := (quantumWalk_diag_eq_one_iff G u ((n : ℝ) * τ)).mp hwalk
    by_cases hzero : ∀ θ ∈ G.eigenvalueSupport u, θ = 0
    · exact ⟨1, Or.inl rfl, fun θ hθ ↦ ⟨0, by simp [hzero θ hθ]⟩⟩
    · push Not at hzero
      obtain ⟨θ₀, hθ₀_supp, hθ₀_ne⟩ := hzero
      have hmul_twopi : ∀ θ ∈ G.eigenvalueSupport u,
          ∃ m : ℤ, ((n : ℝ) * τ) * θ = (m : ℝ) * (2 * Real.pi) := by
        intro θ hθ
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hexp θ hθ)
        refine ⟨m, ?_⟩
        have him := congrArg Complex.im hm
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        linarith
      obtain ⟨m₀, hm₀⟩ := hmul_twopi θ₀ hθ₀_supp
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hnt_pos : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ_pos
      have hm₀_ne : m₀ ≠ 0 := fun hm0 ↦ by
        rw [hm0, Int.cast_zero, zero_mul] at hm₀
        exact (mul_ne_zero hnt_pos.ne' hθ₀_ne) hm₀
      have hrat : ∀ θ ∈ G.eigenvalueSupport u, ∃ q : ℚ, θ = (q : ℝ) * θ₀ := by
        intro θ hθ
        obtain ⟨m, hm⟩ := hmul_twopi θ hθ
        refine ⟨(m : ℚ) / (m₀ : ℚ), ?_⟩
        have h1 : ((n : ℝ) * τ) * (θ * (m₀ : ℝ)) = ((n : ℝ) * τ) * (θ₀ * (m : ℝ)) := by
          calc ((n : ℝ) * τ) * (θ * (m₀ : ℝ))
              = (((n : ℝ) * τ) * θ) * (m₀ : ℝ) := by ring
            _ = (((n : ℝ) * τ) * θ₀) * (m : ℝ) := by rw [hm, hm₀]; ring
            _ = ((n : ℝ) * τ) * (θ₀ * (m : ℝ)) := by ring
        have h2 := mul_left_cancel₀ hnt_pos.ne' h1
        have hm₀_r : (m₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₀_ne
        push_cast; rw [div_mul_eq_mul_div, eq_div_iff hm₀_r]; linarith
      obtain ⟨Δ, hΔ, _, _, _, hgal⟩ :=
        exists_squarefree_sqrt_of_eigenvalueSupport_rat_mul G hθ₀_supp hθ₀_ne hrat
      refine ⟨Δ, hΔ, fun θ hθ ↦ ?_⟩
      obtain ⟨q, hq⟩ := hrat θ hθ
      obtain ⟨b, _, hb_eq⟩ := hgal θ hθ q hq
      exact ⟨b, hb_eq⟩
  · rintro ⟨Δ, hΔ, hθ_rep⟩ j
    have hΔ_pos : 0 < (Δ : ℝ) := by rcases hΔ with rfl | ⟨h1, _⟩ <;> positivity
    have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let τ : ℝ := 2 * Real.pi / ((n : ℝ) * Real.sqrt Δ)
    have hτ_pos : 0 < τ := by positivity
    refine ⟨τ, (isPeriodicAt_blowUp_iff hn G j u τ).mpr ⟨hτ_pos, ?_⟩⟩
    rw [quantumWalk_diag_eq_one_iff]
    intro θ hθ
    obtain ⟨b, rfl⟩ := hθ_rep θ hθ
    have harg : Complex.I * (((n : ℝ) * τ : ℝ) : ℂ) * (((b : ℝ) * Real.sqrt Δ : ℝ) : ℂ) =
        (b : ℂ) * (2 * Real.pi * Complex.I) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsqrt_ne : Real.sqrt Δ ≠ 0 := hsqrt_pos.ne'
      have hreal : (n : ℝ) * τ * ((b : ℝ) * Real.sqrt Δ) = (b : ℝ) * (2 * Real.pi) := by
        dsimp [τ]; field_simp [hn_ne, hsqrt_ne]
      have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
      push_cast at h1 ⊢; linear_combination h1
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma isPeriodicAt_blowUp_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (τ : ℝ) :
    (blowUp 1 G).IsPeriodicAt (0, u) τ ↔ G.IsPeriodicAt u τ := by
  let e : blowUp 1 G ≃g G :=
    ⟨⟨Prod.snd, fun v ↦ (0, v), fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl, fun _ ↦ rfl⟩,
      Iff.rfl⟩
  exact (e.isPeriodicAt_iff (0, u) τ).symm

/-- **Theorem 5, `m`-independence**: If `blowUp n G` is periodic at some `(j, u)`
for some `n ≥ 2`, then for every `m ≥ 1` (`[NeZero m]`) and every `l : ZMod m`, `(l, u)` is
periodic in `blowUp m G`. -/
theorem isPeriodicAt_blowUp_of_exists_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {n m : ℕ} [NeZero n] [NeZero m] (hn : 2 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hex : ∃ (j : ZMod n) (τ : ℝ), (blowUp n G).IsPeriodicAt (j, u) τ) (l : ZMod m) :
    ∃ τ' : ℝ, (blowUp m G).IsPeriodicAt (l, u) τ' := by
  obtain ⟨j, τ, hτ⟩ := hex
  obtain ⟨hτ_pos, hwalk⟩ := (isPeriodicAt_blowUp_iff hn G j u τ).mp hτ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let τ' : ℝ := (n : ℝ) * τ / (m : ℝ)
  have hτ'_pos : 0 < τ' := by positivity
  by_cases hm1 : m = 1
  · subst hm1
    have hl0 : l = 0 := Subsingleton.elim l 0
    subst hl0
    refine ⟨τ', (isPeriodicAt_blowUp_one_iff G u τ').mpr ?_⟩
    refine ((G.isPeriodicAt_def u τ').mpr ⟨hτ'_pos, 1, by simp,
      (G.quantumWalk_mulVec_single_eq_smul_iff τ' u u 1).mpr ⟨?_, by simp⟩⟩)
    simpa [τ'] using hwalk
  · have hm2 : 2 ≤ m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
    refine ⟨τ', (isPeriodicAt_blowUp_iff hm2 G l u τ').mpr ⟨hτ'_pos, ?_⟩⟩
    have hmul : (m : ℝ) * τ' = (n : ℝ) * τ := by
      dsimp [τ']; field_simp [hm_pos.ne']
    rwa [hmul]

/-- **Theorem 5, descent to base graph**: If `n ≥ 2` and `(j, u)` is periodic in
`blowUp n G` at time `t`, then `u` is periodic in `G` at time `n * t` (with phase factor `1`). -/
theorem isPeriodicAt_of_isPeriodicAt_blowUp {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj]
    {j : ZMod n} {u : V} {t : ℝ} (h : (blowUp n G).IsPeriodicAt (j, u) t) :
    G.IsPeriodicAt u ((n : ℝ) * t) := by
  obtain ⟨ht_pos, hwalk⟩ := (isPeriodicAt_blowUp_iff hn G j u t).mp h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact (G.isPeriodicAt_def u ((n : ℝ) * t)).mpr ⟨mul_pos hn_pos ht_pos, 1, by simp,
    (G.quantumWalk_mulVec_single_eq_smul_iff ((n : ℝ) * t) u u 1).mpr ⟨hwalk, by simp⟩⟩

end TheoremFive

/-! ### 2. Example 3 — Cones over Regular Graphs -/

section ConeApex

private lemma dotProduct_eq_zero_of_eigenvector_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) {v₁ v₂ : V → ℝ}
    (hv₁ : G.adjMatrix ℝ *ᵥ v₁ = lam₁ • v₁) (hv₂ : G.adjMatrix ℝ *ᵥ v₂ = lam₂ • v₂) :
    v₁ ⬝ᵥ v₂ = 0 := by
  have h1 : lam₁ * (v₁ ⬝ᵥ v₂) = (G.adjMatrix ℝ *ᵥ v₁) ⬝ᵥ v₂ := by
    rw [hv₁, smul_dotProduct, smul_eq_mul]
  have h2 : (G.adjMatrix ℝ *ᵥ v₁) ⬝ᵥ v₂ = lam₂ * (v₁ ⬝ᵥ v₂) := by
    calc (G.adjMatrix ℝ *ᵥ v₁) ⬝ᵥ v₂
        = v₁ ⬝ᵥ (G.adjMatrix ℝ *ᵥ v₂) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [adjMatrix_apply, G.adj_comm]; ring
      _ = lam₂ * (v₁ ⬝ᵥ v₂) := by rw [hv₂, dotProduct_smul, smul_eq_mul]
  have hdiff : (lam₁ - lam₂) * (v₁ ⬝ᵥ v₂) = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private noncomputable def coneApexVec {V : Type*} (m : ℕ) (lam : ℝ) : Option V → ℝ
  | none => (m : ℝ) / ((m : ℝ) + lam ^ 2)
  | some _ => lam / ((m : ℝ) + lam ^ 2)

private lemma adjMatrix_mulVec_coneApexVec {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) {lam : ℝ}
    (hquad : lam ^ 2 = (k : ℝ) * lam + (Fintype.card V : ℝ)) :
    (coneGraph H).adjMatrix ℝ *ᵥ coneApexVec (Fintype.card V) lam =
      lam • coneApexVec (Fintype.card V) lam := by
  classical
  let m : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  ext x
  rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
  change (∑ y : Option V, (coneGraph H).adjMatrix ℝ x y * coneApexVec m lam y) =
    lam * coneApexVec m lam x
  rw [Fintype.sum_option]
  cases x with
  | none =>
    simp only [adjMatrix_apply, coneGraph_adj_none_none, ↓reduceIte, zero_mul, zero_add,
      coneGraph_adj_none_some, one_mul, coneApexVec, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  | some v =>
    have hdeg : ∑ y : V, (if H.Adj v y then (1 : ℝ) else 0) = (k : ℝ) := by
      have hnb : (∑ y : V, if H.Adj v y then (1 : ℝ) else 0) = ((H.neighborFinset v).card : ℝ) := by
        rw [Finset.sum_boole, H.neighborFinset_def]
        simp
      rw [hnb, H.card_neighborFinset_eq_degree, hk v]
    have hsum_H : ∑ y : V, (coneGraph H).adjMatrix ℝ (some v) (some y) *
        coneApexVec m lam (some y) = (k : ℝ) * (lam / ((m : ℝ) + lam ^ 2)) := by
      have hcongr : ∀ y : V, (coneGraph H).adjMatrix ℝ (some v) (some y) *
          coneApexVec m lam (some y) =
          (if H.Adj v y then (1 : ℝ) else 0) * (lam / ((m : ℝ) + lam ^ 2)) := fun y ↦ by
        simp [adjMatrix_apply, coneGraph_adj_some_some, coneApexVec]
      simp_rw [hcongr, ← Finset.sum_mul, hdeg]
    rw [hsum_H]
    simp only [adjMatrix_apply, coneGraph_adj_some_none, ↓reduceIte, one_mul, coneApexVec]
    have hden : (m : ℝ) + lam ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hquad' : lam ^ 2 = (k : ℝ) * lam + (m : ℝ) := hquad
    calc (m : ℝ) / ((m : ℝ) + lam ^ 2) + (k : ℝ) * (lam / ((m : ℝ) + lam ^ 2))
        = ((m : ℝ) + (k : ℝ) * lam) / ((m : ℝ) + lam ^ 2) := by ring
      _ = (lam * lam) / ((m : ℝ) + lam ^ 2) := by rw [← sq, hquad']; ring
      _ = lam * (lam / ((m : ℝ) + lam ^ 2)) := by ring

private lemma coneApexVec_add_coneApexVec {V : Type*} [DecidableEq V] (m : ℕ) (hm : 1 ≤ m)
    (k : ℕ) :
    let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
    let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
    let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
    coneApexVec (V := V) m lp + coneApexVec (V := V) m lm = Pi.single none 1 := by
  intro D lp lm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hden_p : 0 < (m : ℝ) + lp ^ 2 := by positivity
  have hden_m : 0 < (m : ℝ) + lm ^ 2 := by positivity
  have hsum_l : lp + lm = k := by dsimp [lp, lm]; ring
  have hprod_l : lp * lm = -(m : ℝ) := by
    dsimp [lp, lm]
    calc (((k : ℝ) + Real.sqrt D) / 2) * (((k : ℝ) - Real.sqrt D) / 2)
        = ((k : ℝ) ^ 2 - Real.sqrt D ^ 2) / 4 := by ring
      _ = ((k : ℝ) ^ 2 - ((k : ℝ) ^ 2 + 4 * (m : ℝ))) / 4 := by rw [hsqD]
      _ = -(m : ℝ) := by ring
  have hsum_sq : lp ^ 2 + lm ^ 2 = (k : ℝ) ^ 2 + 2 * (m : ℝ) := by
    calc lp ^ 2 + lm ^ 2 = (lp + lm) ^ 2 - 2 * (lp * lm) := by ring
      _ = (k : ℝ) ^ 2 - 2 * (-(m : ℝ)) := by rw [hsum_l, hprod_l]
      _ = (k : ℝ) ^ 2 + 2 * (m : ℝ) := by ring
  ext x
  cases x with
  | none =>
    simp only [Pi.add_apply, coneApexVec, Pi.single_eq_same]
    have hnum_eq : (m : ℝ) * ((m : ℝ) + lm ^ 2) + (m : ℝ) * ((m : ℝ) + lp ^ 2) =
        ((m : ℝ) + lp ^ 2) * ((m : ℝ) + lm ^ 2) := by
      calc (m : ℝ) * ((m : ℝ) + lm ^ 2) + (m : ℝ) * ((m : ℝ) + lp ^ 2)
          = (m : ℝ) * (2 * (m : ℝ) + (lp ^ 2 + lm ^ 2)) := by ring
        _ = (m : ℝ) * (4 * (m : ℝ) + (k : ℝ) ^ 2) := by rw [hsum_sq]; ring
        _ = (m : ℝ) ^ 2 + (m : ℝ) * (lp ^ 2 + lm ^ 2) + (lp * lm) ^ 2 := by
            rw [hsum_sq, hprod_l]; ring
        _ = ((m : ℝ) + lp ^ 2) * ((m : ℝ) + lm ^ 2) := by ring
    field_simp [hden_p.ne', hden_m.ne']
    linarith
  | some v =>
    simp only [Pi.add_apply, coneApexVec, Pi.single_eq_of_ne (Option.some_ne_none v)]
    have hnum_eq : lp * ((m : ℝ) + lm ^ 2) + lm * ((m : ℝ) + lp ^ 2) = 0 := by
      calc lp * ((m : ℝ) + lm ^ 2) + lm * ((m : ℝ) + lp ^ 2)
          = (m : ℝ) * (lp + lm) + (lp * lm) * (lp + lm) := by ring
        _ = (m : ℝ) * (k : ℝ) + (-(m : ℝ)) * (k : ℝ) := by rw [hsum_l, hprod_l]
        _ = 0 := by ring
    field_simp [hden_p.ne', hden_m.ne']
    linarith

private lemma cone_quad_pos {m k : ℕ} :
    let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
    let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
    lp ^ 2 = (k : ℝ) * lp + (m : ℝ) := by
  intro D lp
  have hD_nn : 0 ≤ D := by positivity
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
  dsimp [lp]
  calc (((k : ℝ) + Real.sqrt D) / 2) ^ 2
      = ((k : ℝ) ^ 2 + 2 * (k : ℝ) * Real.sqrt D + Real.sqrt D ^ 2) / 4 := by ring
    _ = ((k : ℝ) ^ 2 + 2 * (k : ℝ) * Real.sqrt D + ((k : ℝ) ^ 2 + 4 * (m : ℝ))) / 4 := by
        rw [hsqD]
    _ = (k : ℝ) * (((k : ℝ) + Real.sqrt D) / 2) + (m : ℝ) := by ring

private lemma cone_quad_neg {m k : ℕ} :
    let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
    let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
    lm ^ 2 = (k : ℝ) * lm + (m : ℝ) := by
  intro D lm
  have hD_nn : 0 ≤ D := by positivity
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
  dsimp [lm]
  calc (((k : ℝ) - Real.sqrt D) / 2) ^ 2
      = ((k : ℝ) ^ 2 - 2 * (k : ℝ) * Real.sqrt D + Real.sqrt D ^ 2) / 4 := by ring
    _ = ((k : ℝ) ^ 2 - 2 * (k : ℝ) * Real.sqrt D + ((k : ℝ) ^ 2 + 4 * (m : ℝ))) / 4 := by
        rw [hsqD]
    _ = (k : ℝ) * (((k : ℝ) - Real.sqrt D) / 2) + (m : ℝ) := by ring

private lemma coneApexVec_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) :
    let m : ℕ := Fintype.card V
    let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
    let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
    let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
    (coneGraph H).adjMatrix ℝ *ᵥ coneApexVec m lp = lp • coneApexVec m lp ∧
      (coneGraph H).adjMatrix ℝ *ᵥ coneApexVec m lm = lm • coneApexVec m lm ∧
      coneApexVec (V := V) m lp + coneApexVec (V := V) m lm = Pi.single none 1 :=
  ⟨adjMatrix_mulVec_coneApexVec hk hm cone_quad_pos,
    adjMatrix_mulVec_coneApexVec hk hm cone_quad_neg,
    coneApexVec_add_coneApexVec (Fintype.card V) hm k⟩

/-- Spectral projection of `coneGraph H` at `λ₊ = (k + √(k^2 + 4m)) / 2` evaluated on the apex
`(none, none)`. -/
theorem spectralProj_coneGraph_apex_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) :
    let m : ℕ := Fintype.card V
    let lp : ℝ := ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * (m : ℝ))) / 2
    (coneGraph H).spectralProj lp none none = (m : ℝ) / ((m : ℝ) + lp ^ 2) := by
  intro m lp
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hne : lm ≠ lp := by
    have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    dsimp [lp, lm]; linarith
  obtain ⟨heig_p, heig_m, hsum⟩ := coneApexVec_decomp hk hm
  have hproj : (coneGraph H).spectralProj lp *ᵥ Pi.single none 1 = coneApexVec m lp := by
    refine (coneGraph H).spectralProj_mulVec_eq_of_eigenvector heig_p fun z hz ↦ ?_
    have hsub : Pi.single (none : Option V) (1 : ℝ) - coneApexVec m lp = coneApexVec m lm := by
      rw [← hsum]; ring
    rw [hsub]
    exact dotProduct_eq_zero_of_eigenvector_ne (coneGraph H) hne heig_m hz
  have hentry := congrFun hproj none
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, coneApexVec] using hentry

/-- Spectral projection of `coneGraph H` at `λ₋ = (k - √(k^2 + 4m)) / 2` evaluated on the apex
`(none, none)`. -/
theorem spectralProj_coneGraph_apex_neg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) :
    let m : ℕ := Fintype.card V
    let lm : ℝ := ((k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 4 * (m : ℝ))) / 2
    (coneGraph H).spectralProj lm none none = (m : ℝ) / ((m : ℝ) + lm ^ 2) := by
  intro m lm
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hne : lp ≠ lm := by
    have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    dsimp [lp, lm]; linarith
  obtain ⟨heig_p, heig_m, hsum⟩ := coneApexVec_decomp hk hm
  have hproj : (coneGraph H).spectralProj lm *ᵥ Pi.single none 1 = coneApexVec m lm := by
    refine (coneGraph H).spectralProj_mulVec_eq_of_eigenvector heig_m fun z hz ↦ ?_
    have hsub : Pi.single (none : Option V) (1 : ℝ) - coneApexVec m lm = coneApexVec m lp := by
      rw [← hsum]; ring
    rw [hsub]
    exact dotProduct_eq_zero_of_eigenvector_ne (coneGraph H) hne heig_p hz
  have hentry := congrFun hproj none
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, coneApexVec] using hentry

/-- Spectral projection of `coneGraph H` at any `θ ≠ λ₊, λ₋` evaluated on `(none, none)` is
zero. -/
theorem spectralProj_coneGraph_apex_ne {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) {θ : ℝ}
    (hp : θ ≠ ((k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ))) / 2)
    (hn : θ ≠ ((k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ))) / 2) :
    (coneGraph H).spectralProj θ none none = 0 := by
  let m : ℕ := Fintype.card V
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
  let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
  obtain ⟨heig_p, heig_m, hsum⟩ := coneApexVec_decomp hk hm
  have hproj : (coneGraph H).spectralProj θ *ᵥ Pi.single none 1 = 0 := by
    refine (coneGraph H).spectralProj_mulVec_eq_of_eigenvector (by simp) fun z hz ↦ ?_
    rw [sub_zero, ← hsum, add_dotProduct,
      dotProduct_eq_zero_of_eigenvector_ne (coneGraph H) hp.symm heig_p hz,
      dotProduct_eq_zero_of_eigenvector_ne (coneGraph H) hn.symm heig_m hz, add_zero]
  have hentry := congrFun hproj none
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hentry

/-- **Example 3, eigenvalue support**: If `H` is `k`-regular on `m ≥ 1`
vertices, then `(coneGraph H).eigenvalueSupport none = {λ₊, λ₋}`. -/
theorem eigenvalueSupport_coneGraph_apex {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) :
    let m : ℕ := Fintype.card V
    let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
    (coneGraph H).eigenvalueSupport none =
      {((k : ℝ) + Real.sqrt D) / 2, ((k : ℝ) - Real.sqrt D) / 2} := by
  intro m D
  let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
  let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  ext θ
  rw [(coneGraph H).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    exact hne (spectralProj_coneGraph_apex_ne hk hm hnot.1 hnot.2)
  · rintro (rfl | rfl)
    · rw [spectralProj_coneGraph_apex_pos hk hm]; positivity
    · rw [spectralProj_coneGraph_apex_neg hk hm]; positivity

/-- **Example 3, periodicity in base graph**: The apex `none` is periodic in
`coneGraph H` at time `τ = 2 * π / √(k^2 + 4m)`. -/
theorem isPeriodicAt_coneGraph_apex {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) :
    let m : ℕ := Fintype.card V
    (coneGraph H).IsPeriodicAt none (2 * Real.pi / Real.sqrt ((k : ℝ) ^ 2 + 4 * (m : ℝ))) := by
  intro m
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  let τ : ℝ := 2 * Real.pi / Real.sqrt D
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hτ_pos : 0 < τ := by positivity
  let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
  let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
  let γ : ℂ := Complex.exp (Complex.I * (τ : ℂ) * (lp : ℂ))
  have hγ_norm : ‖γ‖ = 1 := by
    dsimp only [γ]
    rw [show Complex.I * (τ : ℂ) * (lp : ℂ) = ((τ * lp : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hdiff : Complex.I * (τ : ℂ) * (lm : ℂ) =
      Complex.I * (τ : ℂ) * (lp : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
    have hreal : τ * (lp - lm) = 2 * Real.pi := by
      have hl : lp - lm = Real.sqrt D := by dsimp [lp, lm]; ring
      rw [hl]; dsimp [τ]; field_simp [hsqrt_pos.ne']
    have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
    push_cast at h1 ⊢; linear_combination -h1
  have hexp_m : Complex.exp (Complex.I * (τ : ℂ) * (lm : ℂ)) = γ := by
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ((coneGraph H).isPeriodicAt_def none τ).mpr ⟨hτ_pos, γ, hγ_norm,
    ((coneGraph H).quantumWalk_mulVec_single_eq_smul_iff τ none none γ).mpr ⟨?_, hγ_norm⟩⟩
  rw [(coneGraph H).quantumWalk_apply_eq_sum_eigenvalueSupport,
    eigenvalueSupport_coneGraph_apex hk hm]
  have hne : lp ≠ lm := by dsimp [lp, lm]; linarith
  rw [Finset.sum_pair hne, hexp_m,
    show Complex.exp (Complex.I * (τ : ℂ) * (lp : ℂ)) = γ from rfl, ← mul_add]
  have hsum_w : ((coneGraph H).spectralProj lp none none : ℂ) +
      ((coneGraph H).spectralProj lm none none : ℂ) = 1 := by
    have h := (coneGraph H).sum_spectralProj_eigenvalueSupport_diag none
    rw [eigenvalueSupport_coneGraph_apex hk hm, Finset.sum_pair hne] at h
    exact_mod_cast h
  rw [hsum_w, mul_one]

/-- **Example 3, blow-up periodicity characterization**: For `n ≥ 2` and a
`k`-regular graph `H` on `m ≥ 1` vertices, every `(j, none)` is periodic in
`blowUp n (coneGraph H)` iff `IsSquare (k^2 + 4m)` or `k = 0`. -/
theorem isPeriodicAt_blowUp_coneGraph_apex_iff {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} (hk : H.IsRegularOfDegree k) (hm : 1 ≤ Fintype.card V) :
    (∀ j : ZMod n, ∃ τ : ℝ, (blowUp n (coneGraph H)).IsPeriodicAt (j, none) τ) ↔
      IsSquare (k ^ 2 + 4 * Fintype.card V) ∨ k = 0 := by
  let m : ℕ := Fintype.card V
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
  let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  rw [isPeriodicAt_blowUp_forall_iff hn]
  constructor
  · rintro ⟨Δ, hΔ, hrep⟩
    have hsupp := eigenvalueSupport_coneGraph_apex hk hm
    obtain ⟨bp, hbp⟩ := hrep lp (hsupp ▸ Finset.mem_insert_self _ _)
    obtain ⟨bm, hbm⟩ := hrep lm (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsum : (k : ℝ) = ((bp + bm : ℤ) : ℝ) * Real.sqrt Δ := by
      have h1 : lp + lm = (k : ℝ) := by dsimp [lp, lm]; ring
      rw [hbp, hbm] at h1; push_cast; linarith
    have hdiff : Real.sqrt D = ((bp - bm : ℤ) : ℝ) * Real.sqrt Δ := by
      have h1 : lp - lm = Real.sqrt D := by dsimp [lp, lm]; ring
      rw [hbp, hbm] at h1; push_cast; linarith
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Or.inr rfl
    · left
      have hΔ_eq_1 : Δ = 1 := by
        by_contra hne1
        have hsqf : 1 < Δ ∧ Squarefree Δ := hΔ.resolve_left hne1
        have hnot_sq : ¬ IsSquare Δ := by
          rintro ⟨a, ha⟩
          have hu : IsUnit a := hsqf.2 a ⟨1, by simpa [sq] using ha⟩
          rw [Nat.isUnit_iff.mp hu] at ha
          omega
        have hirr : Irrational (Real.sqrt Δ) :=
          irrational_sqrt_natCast_iff.mpr hnot_sq
        have hsum_ne : (bp + bm : ℤ) ≠ 0 := fun h0 ↦ by
          rw [h0, Int.cast_zero, zero_mul] at hsum
          exact hk0 (by exact_mod_cast hsum)
        have hrat : Real.sqrt Δ = (((k : ℚ) / ((bp + bm : ℤ) : ℚ) : ℚ) : ℝ) := by
          have hr : ((bp + bm : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsum_ne
          push_cast at hr hsum ⊢
          rw [eq_div_iff hr]
          linarith
        exact hirr ⟨(k : ℚ) / ((bp + bm : ℤ) : ℚ), hrat.symm⟩
      rw [hΔ_eq_1, Nat.cast_one, Real.sqrt_one, mul_one] at hdiff
      have hsq : D = ((bp - bm : ℤ) : ℝ) ^ 2 := by
        calc D = Real.sqrt D ^ 2 := (Real.sq_sqrt hD_pos.le).symm
          _ = ((bp - bm : ℤ) : ℝ) ^ 2 := by rw [hdiff]
      have hz_eq : (k : ℤ) ^ 2 + 4 * (m : ℤ) = (bp - bm) ^ 2 := by
        exact_mod_cast (by dsimp [D] at hsq; exact hsq :
          ((k : ℤ) ^ 2 + 4 * (m : ℤ) : ℝ) = ((bp - bm : ℤ) : ℝ) ^ 2)
      refine ⟨(bp - bm).natAbs, ?_⟩
      zify
      rw [← sq, sq_abs]
      exact hz_eq
  · rintro (⟨r, hr⟩ | rfl)
    · have hr_eq : k ^ 2 + 4 * m = r ^ 2 := by simpa [m, sq] using hr
      have hr' : (k : ℤ) ^ 2 + 4 * (m : ℤ) = (r : ℤ) ^ 2 := by exact_mod_cast hr_eq
      have hev_sq : Even ((r : ℤ) ^ 2 - (k : ℤ) ^ 2) := ⟨2 * (m : ℤ), by linarith⟩
      have hsum_ev : Even ((k : ℤ) + (r : ℤ)) := by
        rcases Int.even_or_odd (k : ℤ) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
          rcases Int.even_or_odd (r : ℤ) with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact ⟨a + b, by linarith⟩
        · exfalso; obtain ⟨t, ht⟩ := hev_sq; rw [ha, hb] at ht; ring_nf at ht; omega
        · exfalso; obtain ⟨t, ht⟩ := hev_sq; rw [ha, hb] at ht; ring_nf at ht; omega
        · exact ⟨a + b + 1, by linarith⟩
      have hdiff_ev : Even ((k : ℤ) - (r : ℤ)) := by
        obtain ⟨t, ht⟩ := hsum_ev; exact ⟨t - (r : ℤ), by linarith⟩
      have hsqrt_D : Real.sqrt D = (r : ℝ) := by
        have hD_eq : D = (r : ℝ) ^ 2 := by dsimp [D]; exact_mod_cast hr_eq
        rw [hD_eq, Real.sqrt_sq (Nat.cast_nonneg r)]
      refine ⟨1, Or.inl rfl, fun θ hθ ↦ ?_⟩
      rw [eigenvalueSupport_coneGraph_apex hk hm] at hθ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · obtain ⟨t, ht⟩ := hsum_ev
        refine ⟨t, ?_⟩
        change ((k : ℝ) + Real.sqrt D) / 2 = (t : ℝ) * Real.sqrt (1 : ℕ)
        rw [hsqrt_D, Nat.cast_one, Real.sqrt_one, mul_one]
        have htr : (k : ℝ) + (r : ℝ) = 2 * (t : ℝ) := by
          exact_mod_cast (by linarith : (k : ℤ) + (r : ℤ) = 2 * t)
        linarith
      · obtain ⟨t, ht⟩ := hdiff_ev
        refine ⟨t, ?_⟩
        change ((k : ℝ) - Real.sqrt D) / 2 = (t : ℝ) * Real.sqrt (1 : ℕ)
        rw [hsqrt_D, Nat.cast_one, Real.sqrt_one, mul_one]
        have htr : (k : ℝ) - (r : ℝ) = 2 * (t : ℝ) := by
          exact_mod_cast (by linarith : (k : ℤ) - (r : ℤ) = 2 * t)
        linarith
    · obtain ⟨c, Δ, _, hΔ, hm_fac⟩ := exists_squarefree_nat_mul_sq m (by omega)
      refine ⟨Δ, hΔ, fun θ hθ ↦ ?_⟩
      rw [eigenvalueSupport_coneGraph_apex hk hm] at hθ
      simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_zero, zero_add, zero_sub] at hθ
      have hsqrt_m : Real.sqrt (4 * (m : ℝ)) = 2 * (c : ℝ) * Real.sqrt Δ := by
        have hm_r : 4 * (m : ℝ) = ((2 * (c : ℝ)) ^ 2) * (Δ : ℝ) := by
          have : (m : ℝ) = (c : ℝ) ^ 2 * (Δ : ℝ) := by exact_mod_cast hm_fac
          rw [this]; ring
        rw [hm_r, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hsqrt_D0 : Real.sqrt ((0 : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ)) =
          2 * (c : ℝ) * Real.sqrt Δ := by
        rw [zero_pow two_ne_zero, zero_add]
        exact hsqrt_m
      rcases hθ with rfl | rfl
      · refine ⟨(c : ℤ), ?_⟩
        rw [hsqrt_D0]; push_cast; ring
      · refine ⟨-(c : ℤ), ?_⟩
        rw [hsqrt_D0]; push_cast; ring

/-- **Example 3, erratum on claimed blow-up period**: For every `n ≥ 2` and
every `k`-regular graph `H` on `m ≥ 1` vertices, `(j, none)` is **not** periodic in
`blowUp n (coneGraph H)` at the paper's claimed time `2 * π / (n * √(k^2 + 4m))`, because
`0 < λ₊ < √(k^2 + 4m)` forces `(coneGraph H).quantumWalk (2 * π / √(k^2 + 4m)) none none ≠ 1`. -/
theorem not_isPeriodicAt_blowUp_coneGraph_apex_claimed_time {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} (hk : H.IsRegularOfDegree k) (hm : 1 ≤ Fintype.card V) (j : ZMod n) :
    let m : ℕ := Fintype.card V
    ¬ (blowUp n (coneGraph H)).IsPeriodicAt (j, none)
      (2 * Real.pi / ((n : ℝ) * Real.sqrt ((k : ℝ) ^ 2 + 4 * (m : ℝ)))) := by
  intro m hper
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  let τ : ℝ := 2 * Real.pi / ((n : ℝ) * Real.sqrt D)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  obtain ⟨_, hwalk⟩ := (isPeriodicAt_blowUp_iff hn (coneGraph H) j none τ).mp hper
  have hexp := (quantumWalk_diag_eq_one_iff (coneGraph H) none ((n : ℝ) * τ)).mp hwalk
  let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
  have hlp_mem : lp ∈ (coneGraph H).eigenvalueSupport none := by
    rw [eigenvalueSupport_coneGraph_apex hk hm]; exact Finset.mem_insert_self _ _
  have h1 := hexp lp hlp_mem
  have hmul : (n : ℝ) * τ = 2 * Real.pi / Real.sqrt D := by
    dsimp [τ]; field_simp [hn_pos.ne']
  rw [hmul] at h1
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h1
  have him := congrArg Complex.im hz
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hratio : lp / Real.sqrt D = (z : ℝ) := by
    have hmul_eq : (2 * Real.pi) * (lp / Real.sqrt D) = (2 * Real.pi) * (z : ℝ) := by
      have h1' : (2 * Real.pi / Real.sqrt D) * lp = 2 * Real.pi * (lp / Real.sqrt D) := by ring
      linarith
    exact mul_left_cancel₀ hpi_pos.ne' hmul_eq
  have hk_lt : (k : ℝ) < Real.sqrt D := by
    rw [Real.lt_sqrt (Nat.cast_nonneg k)]
    dsimp [D]; linarith
  have hlp_pos : 0 < lp := by dsimp [lp]; linarith
  have hlp_lt : lp < Real.sqrt D := by dsimp [lp]; linarith
  have hz_pos : (0 : ℝ) < z := hratio ▸ div_pos hlp_pos hsqrt_pos
  have hz_lt : (z : ℝ) < 1 := hratio ▸ (div_lt_one hsqrt_pos).mpr hlp_lt
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hz_pos
  have hz1 : z < 1 := by exact_mod_cast hz_lt
  omega

/-- **Example 3, sharp period repair (`IsSquare (k^2 + 4m)`)**: If
`k ^ 2 + 4 * m = r ^ 2`, then `(j, none)` in `blowUp n (coneGraph H)` (`[NeZero n]`) is
periodic at `2 * π / (n * g)`, where `g = Int.gcd ((k + r) / 2) ((k - r) / 2)` (and also at
`2 * π / n`). -/
theorem isPeriodicAt_blowUp_coneGraph_apex_of_isSquare {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k r : ℕ} (hk : H.IsRegularOfDegree k) (hm : 1 ≤ Fintype.card V)
    (hr : k ^ 2 + 4 * Fintype.card V = r ^ 2) (j : ZMod n) :
    let g : ℕ := Int.gcd (((k : ℤ) + (r : ℤ)) / 2) (((k : ℤ) - (r : ℤ)) / 2)
    (blowUp n (coneGraph H)).IsPeriodicAt (j, none) (2 * Real.pi / ((n : ℝ) * (g : ℝ))) := by
  intro g
  let m : ℕ := Fintype.card V
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, zero_pow two_ne_zero] at hr; omega
  have hr' : (k : ℤ) ^ 2 + 4 * (m : ℤ) = (r : ℤ) ^ 2 := by exact_mod_cast hr
  have hpar : Even ((k : ℤ) + (r : ℤ)) ∧ Even ((k : ℤ) - (r : ℤ)) := by
    have hev_sq : Even ((r : ℤ) ^ 2 - (k : ℤ) ^ 2) := ⟨2 * (m : ℤ), by linarith⟩
    have hsum_ev : Even ((k : ℤ) + (r : ℤ)) := by
      rcases Int.even_or_odd (k : ℤ) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Int.even_or_odd (r : ℤ) with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨a + b, by linarith⟩
      · exfalso; obtain ⟨t, ht⟩ := hev_sq; rw [ha, hb] at ht; ring_nf at ht; omega
      · exfalso; obtain ⟨t, ht⟩ := hev_sq; rw [ha, hb] at ht; ring_nf at ht; omega
      · exact ⟨a + b + 1, by linarith⟩
    exact ⟨hsum_ev, by obtain ⟨t, ht⟩ := hsum_ev; exact ⟨t - (r : ℤ), by linarith⟩⟩
  have hbp_eq : ((k : ℤ) + (r : ℤ)) / 2 * 2 = (k : ℤ) + (r : ℤ) := by
    obtain ⟨t, ht⟩ := hpar.1; omega
  have hbm_eq : ((k : ℤ) - (r : ℤ)) / 2 * 2 = (k : ℤ) - (r : ℤ) := by
    obtain ⟨t, ht⟩ := hpar.2; omega
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (Or.inl (by omega))
  have hg_dvd_p : (g : ℤ) ∣ ((k : ℤ) + (r : ℤ)) / 2 := Int.gcd_dvd_left _ _
  have hg_dvd_m : (g : ℤ) ∣ ((k : ℤ) - (r : ℤ)) / 2 := Int.gcd_dvd_right _ _
  have hsqrt_D : Real.sqrt D = (r : ℝ) := by
    have hD_eq : D = (r : ℝ) ^ 2 := by dsimp [D]; exact_mod_cast hr
    rw [hD_eq, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hg_r_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
  let τ : ℝ := 2 * Real.pi / ((n : ℝ) * (g : ℝ))
  have hτ_pos : 0 < τ := by positivity
  have hwalk_one : ∀ u_eq : 1 ≤ n, (coneGraph H).quantumWalk ((n : ℝ) * τ) none none = 1 := by
    intro _
    rw [quantumWalk_diag_eq_one_iff, eigenvalueSupport_coneGraph_apex hk hm]
    have hmul : (n : ℝ) * τ = 2 * Real.pi / (g : ℝ) := by
      dsimp [τ]; field_simp [hn_pos.ne']
    rw [hmul]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hexp_div (q : ℤ) (hq : (g : ℤ) ∣ q) (θ : ℝ) (hθ : θ = (q : ℝ)) :
        Complex.exp (Complex.I * ((2 * Real.pi / (g : ℝ) : ℝ) : ℂ) * (θ : ℂ)) = 1 := by
      obtain ⟨c, hc⟩ := hq
      have harg : Complex.I * ((2 * Real.pi / (g : ℝ) : ℝ) : ℂ) * (θ : ℂ) =
          (c : ℂ) * (2 * Real.pi * Complex.I) := by
        have hreal : (2 * Real.pi / (g : ℝ)) * θ = (c : ℝ) * (2 * Real.pi) := by
          rw [hθ]; have hqr : (q : ℝ) = (g : ℝ) * (c : ℝ) := by exact_mod_cast hc
          rw [hqr]; field_simp [hg_r_pos.ne']
        have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
        push_cast at h1 ⊢; linear_combination h1
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rintro θ (rfl | rfl)
    · refine hexp_div (((k : ℤ) + (r : ℤ)) / 2) hg_dvd_p _ ?_
      change ((k : ℝ) + Real.sqrt D) / 2 = ((((k : ℤ) + (r : ℤ)) / 2 : ℤ) : ℝ)
      rw [hsqrt_D]
      have : (((k : ℤ) + (r : ℤ)) / 2 : ℤ) * 2 = (k : ℤ) + (r : ℤ) := hbp_eq
      have hreal : ((((k : ℤ) + (r : ℤ)) / 2 : ℤ) : ℝ) * 2 = (k : ℝ) + (r : ℝ) := by
        exact_mod_cast this
      linarith
    · refine hexp_div (((k : ℤ) - (r : ℤ)) / 2) hg_dvd_m _ ?_
      change ((k : ℝ) - Real.sqrt D) / 2 = ((((k : ℤ) - (r : ℤ)) / 2 : ℤ) : ℝ)
      rw [hsqrt_D]
      have : (((k : ℤ) - (r : ℤ)) / 2 : ℤ) * 2 = (k : ℤ) - (r : ℤ) := hbm_eq
      have hreal : ((((k : ℤ) - (r : ℤ)) / 2 : ℤ) : ℝ) * 2 = (k : ℝ) - (r : ℝ) := by
        exact_mod_cast this
      linarith
  by_cases hn1 : n = 1
  · subst hn1
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    rw [isPeriodicAt_blowUp_one_iff]
    have hw := hwalk_one le_rfl
    rw [Nat.cast_one, one_mul] at hw
    exact ((coneGraph H).isPeriodicAt_def none τ).mpr ⟨hτ_pos, 1, by simp,
      ((coneGraph H).quantumWalk_mulVec_single_eq_smul_iff τ none none 1).mpr ⟨hw, by simp⟩⟩
  · have hn2 : 2 ≤ n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    exact (isPeriodicAt_blowUp_iff hn2 (coneGraph H) j none τ).mpr
      ⟨hτ_pos, hwalk_one (by omega)⟩

/-- **Example 3, sharp period repair (`k = 0`)**: When `k = 0`, every `(j, none)`
in `blowUp n (coneGraph H)` (`[NeZero n]`) is periodic at `2 * π / (n * √m)` (twice the paper's
claimed time `2 * π / (n * √(4m)) = π / (n * √m)`). -/
theorem isPeriodicAt_blowUp_coneGraph_apex_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hk : H.IsRegularOfDegree 0) (hm : 1 ≤ Fintype.card V) (j : ZMod n) :
    let m : ℕ := Fintype.card V
    (blowUp n (coneGraph H)).IsPeriodicAt (j, none) (2 * Real.pi / ((n : ℝ) * Real.sqrt m)) := by
  intro m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let τ : ℝ := 2 * Real.pi / ((n : ℝ) * Real.sqrt m)
  have hτ_pos : 0 < τ := by positivity
  have hwalk_one : (coneGraph H).quantumWalk ((n : ℝ) * τ) none none = 1 := by
    rw [quantumWalk_diag_eq_one_iff, eigenvalueSupport_coneGraph_apex hk hm]
    have hmul : (n : ℝ) * τ = 2 * Real.pi / Real.sqrt m := by
      dsimp [τ]; field_simp [hn_pos.ne']
    rw [hmul]
    have hD_eq : 4 * (m : ℝ) = (2 * Real.sqrt m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
    have hsqrt_D : Real.sqrt (4 * (Fintype.card V : ℝ)) = 2 * Real.sqrt m := by
      change Real.sqrt (4 * (m : ℝ)) = 2 * Real.sqrt m
      rw [hD_eq, Real.sqrt_sq (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_zero, zero_pow two_ne_zero,
      zero_add, zero_sub]
    rintro θ (rfl | rfl)
    · rw [hsqrt_D]
      have harg : Complex.I * ((2 * Real.pi / Real.sqrt m : ℝ) : ℂ) *
          ((2 * Real.sqrt m / 2 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
        have hreal : (2 * Real.pi / Real.sqrt m) * (2 * Real.sqrt m / 2) = 2 * Real.pi := by
          field_simp [hsqrt_pos.ne']
        have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
        push_cast at h1 ⊢; linear_combination h1
      rw [harg, Complex.exp_two_pi_mul_I]
    · rw [hsqrt_D]
      have harg : Complex.I * ((2 * Real.pi / Real.sqrt m : ℝ) : ℂ) *
          ((-(2 * Real.sqrt m) / 2 : ℝ) : ℂ) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
        have hreal : (2 * Real.pi / Real.sqrt m) * (-(2 * Real.sqrt m) / 2) =
            -(2 * Real.pi) := by
          field_simp [hsqrt_pos.ne']
        have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
        push_cast at h1 ⊢; linear_combination h1
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hn1 : n = 1
  · subst hn1
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    rw [isPeriodicAt_blowUp_one_iff]
    rw [Nat.cast_one, one_mul] at hwalk_one
    exact ((coneGraph H).isPeriodicAt_def none τ).mpr ⟨hτ_pos, 1, by simp,
      ((coneGraph H).quantumWalk_mulVec_single_eq_smul_iff τ none none 1).mpr
        ⟨hwalk_one, by simp⟩⟩
  · have hn2 : 2 ≤ n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    exact (isPeriodicAt_blowUp_iff hn2 (coneGraph H) j none τ).mpr ⟨hτ_pos, hwalk_one⟩

/-- **Example 3, non-periodicity when `0 < k` and `¬ IsSquare (k^2 + 4m)`**: For
every `n ≥ 2`, no vertex `(j, none)` in `blowUp n (coneGraph H)` is periodic. -/
theorem not_isPeriodicAt_blowUp_coneGraph_apex_of_pos_of_not_isSquare
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) (hk_pos : 0 < k)
    (hnsq : ¬ IsSquare (k ^ 2 + 4 * Fintype.card V)) (j : ZMod n) (τ : ℝ) :
    ¬ (blowUp n (coneGraph H)).IsPeriodicAt (j, none) τ := by
  intro hτ
  have hex : ∀ l : ZMod n, ∃ τ' : ℝ, (blowUp n (coneGraph H)).IsPeriodicAt (l, none) τ' :=
    fun l ↦ isPeriodicAt_blowUp_of_exists_two_le hn (coneGraph H) ⟨j, τ, hτ⟩ l
  rcases (isPeriodicAt_blowUp_coneGraph_apex_iff hn hk hm).mp hex with hsq | hk0
  · exact hnsq hsq
  · omega

end ConeApex

/-! ### 3. Theorem 5 Errata Checks & Proposition 3 — Counterexample & Repair -/

section TheoremFiveErrataAndPropThree

private lemma not_isSquare_twenty : ¬ IsSquare 20 := by
  rintro ⟨r, hr⟩
  have hlt1 : 4 < r := by nlinarith
  have hlt2 : r < 5 := by nlinarith
  omega

/-- **Theorem 5 erratum (`n = 1` counterexample)**: `blowUp 1 (coneGraph (cycleGraph 4))` is
periodic at `(0, none)`. -/
theorem isPeriodicAt_blowUp_one_coneGraph_cycleGraph_four :
    ∃ τ : ℝ, (blowUp 1 (coneGraph (cycleGraph 4))).IsPeriodicAt (0, none) τ := by
  refine ⟨2 * Real.pi / Real.sqrt ((2 : ℝ) ^ 2 + 4 * (Fintype.card (Fin 4) : ℝ)), ?_⟩
  rw [isPeriodicAt_blowUp_one_iff]
  simpa using isPeriodicAt_coneGraph_apex (isRegularOfDegree_cycleGraph (n := 4) (by omega))
    (by simp)

/-- **Theorem 5 erratum (`n = 1` vs `n ≥ 2`)**: Although `blowUp 1 (coneGraph (cycleGraph 4))` is
periodic at `(0, none)`, `blowUp 2 (coneGraph (cycleGraph 4))` is not periodic at `(0, none)` at
any time `τ`. -/
theorem not_isPeriodicAt_blowUp_two_coneGraph_cycleGraph_four (τ : ℝ) :
    ¬ (blowUp 2 (coneGraph (cycleGraph 4))).IsPeriodicAt (0, none) τ := by
  refine not_isPeriodicAt_blowUp_coneGraph_apex_of_pos_of_not_isSquare (le_rfl : 2 ≤ 2)
    (isRegularOfDegree_cycleGraph (n := 4) (by omega)) (by simp) (by omega) ?_ 0 τ
  simpa using not_isSquare_twenty

private lemma pathGraph_two_adjMatrix_mulVec_pos :
    (pathGraph 2).adjMatrix ℝ *ᵥ ![1 / 2, 1 / 2] = (1 : ℝ) • ![1 / 2, 1 / 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjMatrix_apply, pathGraph_adj]

private lemma pathGraph_two_adjMatrix_mulVec_neg :
    (pathGraph 2).adjMatrix ℝ *ᵥ ![1 / 2, -(1 / 2)] = (-1 : ℝ) • ![1 / 2, -(1 / 2)] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjMatrix_apply, pathGraph_adj]

private lemma pathGraph_two_quantumWalk_pi_diag (u : Fin 2) :
    (pathGraph 2).quantumWalk Real.pi u u = -1 := by
  have heig1 := pathGraph_two_adjMatrix_mulVec_pos
  have heig2 := pathGraph_two_adjMatrix_mulVec_neg
  have hp_single (x : Fin 2) :
      let v₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let v₂ : Fin 2 → ℝ := if x = 0 then ![1 / 2, -(1 / 2)] else ![-(1 / 2), 1 / 2]
      (pathGraph 2).adjMatrix ℝ *ᵥ v₂ = (-1 : ℝ) • v₂ ∧
      v₁ + v₂ = Pi.single x 1 ∧
      v₁ x = 1 / 2 ∧ v₂ x = 1 / 2 := by
    rcases x with ⟨_ | _ | i, hi⟩
    · refine ⟨by simpa using heig2, ?_, by norm_num, by norm_num⟩
      ext j; fin_cases j <;> norm_num
    · refine ⟨?_, ?_, by norm_num, by norm_num⟩
      · have hv_eq : (if (⟨1, hi⟩ : Fin 2) = 0 then ![1 / 2, -(1 / 2)]
            else ![-(1 / 2), 1 / 2]) =
            ((-1 : ℝ) • ![1 / 2, -(1 / 2)] : Fin 2 → ℝ) := by
          ext j; fin_cases j <;> norm_num
        rw [hv_eq, Matrix.mulVec_smul, heig2, smul_comm]
      · ext j; fin_cases j <;> norm_num
    · omega
  obtain ⟨hv2_eig, hv_sum, hv1_x, hv2_x⟩ := hp_single u
  set v₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set v₂ : Fin 2 → ℝ := if u = 0 then ![1 / 2, -(1 / 2)] else ![-(1 / 2), 1 / 2]
  have hproj1 : (pathGraph 2).spectralProj 1 *ᵥ Pi.single u 1 = v₁ := by
    refine (pathGraph 2).spectralProj_mulVec_eq_of_eigenvector heig1 fun z hz ↦ ?_
    have hsub : Pi.single u (1 : ℝ) - v₁ = v₂ := by rw [← hv_sum]; ring
    rw [hsub]
    exact dotProduct_eq_zero_of_eigenvector_ne (pathGraph 2) (by norm_num) hv2_eig hz
  have hprojm1 : (pathGraph 2).spectralProj (-1) *ᵥ Pi.single u 1 = v₂ := by
    refine (pathGraph 2).spectralProj_mulVec_eq_of_eigenvector hv2_eig fun z hz ↦ ?_
    have hsub : Pi.single u (1 : ℝ) - v₂ = v₁ := by rw [← hv_sum]; ring
    rw [hsub]
    exact dotProduct_eq_zero_of_eigenvector_ne (pathGraph 2) (by norm_num) heig1 hz
  have hproj_ne : ∀ θ : ℝ, θ ≠ 1 → θ ≠ -1 → (pathGraph 2).spectralProj θ u u = 0 := by
    intro θ h1 hm1
    have hproj : (pathGraph 2).spectralProj θ *ᵥ Pi.single u 1 = 0 := by
      refine (pathGraph 2).spectralProj_mulVec_eq_of_eigenvector (by simp) fun z hz ↦ ?_
      rw [sub_zero, ← hv_sum, add_dotProduct,
        dotProduct_eq_zero_of_eigenvector_ne (pathGraph 2) h1.symm heig1 hz,
        dotProduct_eq_zero_of_eigenvector_ne (pathGraph 2) hm1.symm hv2_eig hz, add_zero]
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj u
  have hsupp : (pathGraph 2).eigenvalueSupport u = {1, -1} := by
    ext θ
    rw [(pathGraph 2).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne; by_contra hnot; push Not at hnot; exact hne (hproj_ne θ hnot.1 hnot.2)
    · rintro (rfl | rfl)
      · have hval : (pathGraph 2).spectralProj 1 u u = 1 / 2 := by
          simpa [Matrix.mulVec_single_one, Matrix.col_apply, hv1_x] using congrFun hproj1 u
        norm_num [hval]
      · have hval : (pathGraph 2).spectralProj (-1) u u = 1 / 2 := by
          simpa [Matrix.mulVec_single_one, Matrix.col_apply, hv2_x] using congrFun hprojm1 u
        norm_num [hval]
  have hd1 : (pathGraph 2).spectralProj 1 u u = 1 / 2 := by
    have := congrFun hproj1 u
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, hv1_x] using this
  have hdm1 : (pathGraph 2).spectralProj (-1) u u = 1 / 2 := by
    have := congrFun hprojm1 u
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, hv2_x] using this
  rw [(pathGraph 2).quantumWalk_apply_eq_sum_eigenvalueSupport, hsupp,
    Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1), hd1, hdm1]
  have hexp1 : Complex.exp (Complex.I * (Real.pi : ℂ) * (1 : ℝ)) = -1 := by
    rw [Complex.ofReal_one, mul_one, mul_comm, Complex.exp_pi_mul_I]
  have hexpm1 : Complex.exp (Complex.I * (Real.pi : ℂ) * (-1 : ℝ)) = -1 := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, show Complex.I * (Real.pi : ℂ) * -1 =
      -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [hexp1, hexpm1]
  norm_num

/-- **Theorem 5 erratum (phase `-1` obstruction)**: `pathGraph 2` is periodic at `0` at time `π`
(with phase `-1`), yet `(blowUp 2 (pathGraph 2))` is not periodic at `(0, 0)` at `π / 2`. -/
theorem not_isPeriodicAt_blowUp_two_pathGraph_two_half_pi :
    (pathGraph 2).IsPeriodicAt 0 Real.pi ∧
      ¬ (blowUp 2 (pathGraph 2)).IsPeriodicAt (0, 0) (Real.pi / 2) := by
  refine ⟨((pathGraph 2).isPeriodicAt_iff_norm_eq_one 0 Real.pi).mpr
    ⟨Real.pi_pos, by rw [pathGraph_two_quantumWalk_pi_diag, norm_neg, norm_one]⟩, fun hper ↦ ?_⟩
  have hwalk := ((isPeriodicAt_blowUp_iff (le_rfl : 2 ≤ 2) (pathGraph 2) 0 0 (Real.pi / 2)).mp
    hper).2
  rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by norm_num; ring,
    pathGraph_two_quantumWalk_pi_diag] at hwalk
  norm_num at hwalk

/-- **Proposition 3, counterexample**: `pathGraph 2` is a periodic graph at
`τ = π`, yet `blowUp 2 (pathGraph 2)` is not periodic at `π / 2`. -/
theorem not_prop3_blowUp_periodicity :
    (∀ u : Fin 2, (pathGraph 2).IsPeriodicAt u Real.pi) ∧
      ∃ p : ZMod 2 × Fin 2, ¬ (blowUp 2 (pathGraph 2)).IsPeriodicAt p (Real.pi / 2) := by
  refine ⟨fun u ↦ ((pathGraph 2).isPeriodicAt_iff_norm_eq_one u Real.pi).mpr
    ⟨Real.pi_pos, by rw [pathGraph_two_quantumWalk_pi_diag, norm_neg, norm_one]⟩,
    (0, 0), not_isPeriodicAt_blowUp_two_pathGraph_two_half_pi.2⟩

/-- **Proposition 3, sharp repair (all-vertices equivalence for `n ≥ 2`)**:
For `n ≥ 2`, every vertex of `blowUp n G` is periodic at `τ / n` iff `0 < τ` and
`∀ u, G.quantumWalk τ u u = 1`. -/
theorem isPeriodicAt_blowUp_forall_iff_quantumWalk_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] (τ : ℝ) :
    (∀ p : ZMod n × V, (blowUp n G).IsPeriodicAt p (τ / n)) ↔
      0 < τ ∧ ∀ u : V, G.quantumWalk τ u u = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmul : (n : ℝ) * (τ / n) = τ := by field_simp [hn_pos.ne']
  constructor
  · intro hall
    have hv0 := Classical.arbitrary V
    have h0 := (isPeriodicAt_blowUp_iff hn G 0 hv0 (τ / n)).mp (hall (0, hv0))
    refine ⟨mul_pos hn_pos h0.1 |>.trans_eq hmul, fun u ↦ ?_⟩
    have hu := (isPeriodicAt_blowUp_iff hn G 0 u (τ / n)).mp (hall (0, u))
    have hu2 := hu.2
    rwa [hmul] at hu2
  · rintro ⟨hτ_pos, hwalk⟩ ⟨j, u⟩
    rw [isPeriodicAt_blowUp_iff hn G j u (τ / n), hmul]
    exact ⟨div_pos hτ_pos hn_pos, hwalk u⟩

/-- **Proposition 3, sharp repair (`IsPeriodicGraph` for all `n ≥ 1`)**: If
`0 < τ` and `∀ u, G.quantumWalk τ u u = 1`, then `blowUp n G` (`[NeZero n]`) is a periodic graph
(with period `τ / n`). -/
theorem isPeriodicGraph_blowUp_of_quantumWalk_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (G : SimpleGraph V) [DecidableRel G.Adj] {τ : ℝ}
    (hτ_pos : 0 < τ) (hwalk : ∀ u : V, G.quantumWalk τ u u = 1) :
    (blowUp n G).IsPeriodicGraph := by
  rw [SimpleGraph.isPeriodicGraph_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨τ / n, fun ⟨j, u⟩ ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    rw [isPeriodicAt_blowUp_one_iff, Nat.cast_one, div_one]
    exact ((G.isPeriodicAt_def u τ).mpr ⟨hτ_pos, 1, by simp,
      (G.quantumWalk_mulVec_single_eq_smul_iff τ u u 1).mpr ⟨hwalk u, by simp⟩⟩)
  · have hn2 : 2 ≤ n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    rw [isPeriodicAt_blowUp_iff hn2 G j u (τ / n)]
    have hmul : (n : ℝ) * (τ / n) = τ := by field_simp [hn_pos.ne']
    rw [hmul]
    exact ⟨div_pos hτ_pos hn_pos, hwalk u⟩

end TheoremFiveErrataAndPropThree

end Papers.arxiv_2308_13887


