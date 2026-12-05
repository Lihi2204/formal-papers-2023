module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.OddBoundaryAlgebra
public import Papers.arxiv_2312_04454.PeriodicScale
public import Papers.arxiv_2312_04454.PropOne
public import Papers.arxiv_2312_04454.PropTwoKronecker
public import Papers.arxiv_2312_04454.SignChange
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Kronecker Lifting and Boundary Zero Counting for Odd Degrees (Section 6)

Uniform subsequence dichotomy via Kronecker approximation, continuous phase-lift zero counting in
the purely periodic balanced case, and unified `lem2` + `signchange` zero generation supporting
Section 6 (`OddDegrees.lean`) of Benjamin Bedert, *"On the zeros of reciprocal Littlewood
polynomials"* (`arXiv:2312.04454v1`), proved under standard Lean axioms.

## Main declarations

- `exists_unit_norm_ge_one_of_int_eUnit_sum`: Parseval lower bound `∃ γ ∈ [0, 1], 1 ≤ ‖f γ‖` for
  any nonvanishing integer-coefficient `1`-periodic trigonometric polynomial.
- `kronecker_dichotomy_eUnit_norm_im`: either `‖B_l N γ‖ ≥ |(B_0 N γ).im| + κ` holds uniformly on
  an infinite subset `S' ⊆ S`, or `‖B_l N θ‖ ≤ |(B_0 N θ).im|` holds for all `θ : ℝ` along an
  infinite subset `S' ⊆ S`.
- `encard_zeros_im_balanced_phase`: continuous `Complex.arg` phase-lift producing arbitrarily many
  zeros in `[0, 1]` of `g θ + (B_l θ * eUnit (K * θ)).im` when `‖B_l θ‖ = |g θ|` and `g θ₀ ≠ 0`.
- `exists_many_zeros_of_lem2_signchange`: unified `lem2` + `signchange` zero-counting deduction on
  `[0, 1]` under either strict boundary dominance or balanced boundary with a nonzero interior term.

## Source correspondence

- `main.tex:519-591`: Lemma 4, boundary comparison `(40)`, and Lemma 3
  (`signchange`) conclusion of Section 6.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

private lemma eUnit_int_mul_fract (m : ℤ) (t : ℝ) :
    eUnit ((m : ℝ) * Int.fract t) = eUnit ((m : ℝ) * t) := by
  have hfr : (m : ℝ) * t = (m : ℝ) * Int.fract t + ((m * ⌊t⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [hfr, eUnit_add, eUnit_int, mul_one]

public section

/-- Any nonvanishing `1`-periodic integer-coefficient exponential sum attains modulus `≥ 1` at
some point `γ ∈ [0, 1]`. -/
theorem exists_unit_norm_ge_one_of_int_eUnit_sum {K : ℕ} {coeff freq : ℕ → ℤ}
    (hex : ∃ θ₀ : ℝ,
      (∑ k ∈ Finset.range K, (coeff k : ℂ) * eUnit ((freq k : ℝ) * θ₀)) ≠ 0) :
    ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ ‖∑ k ∈ Finset.range K, (coeff k : ℂ) * eUnit ((freq k : ℝ) * γ)‖ := by
  classical
  let f : ℝ → ℂ := fun θ ↦ ∑ k ∈ Finset.range K, (coeff k : ℂ) * eUnit ((freq k : ℝ) * θ)
  let Fset : Finset ℤ := (Finset.range K).image freq
  let c : ℤ → ℂ := fun m ↦ ∑ k ∈ (Finset.range K).filter (fun k ↦ freq k = m), (coeff k : ℂ)
  have hf_eq : ∀ θ : ℝ, f θ = ∑ m ∈ Fset, c m * eUnit ((m : ℝ) * θ) := fun θ ↦ by
    dsimp only [f, c, Fset]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Fset)
      (fun k hk ↦ Finset.mem_image_of_mem freq hk)
      (fun k ↦ (coeff k : ℂ) * eUnit ((freq k : ℝ) * θ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  have hex_m : ∃ m ∈ Fset, c m ≠ 0 := by
    by_contra! hall
    rcases hex with ⟨θ₀, hθ₀⟩
    apply hθ₀
    change f θ₀ = 0
    rw [hf_eq θ₀]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [hall m hm]
  rcases hex_m with ⟨m₀, hm₀, hcm₀⟩
  let z₀ : ℤ := ∑ k ∈ (Finset.range K).filter (fun k ↦ freq k = m₀), coeff k
  have hz₀_eq : c m₀ = (z₀ : ℂ) := by dsimp only [c, z₀]; push_cast; rfl
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hcm₀ (by rw [hz₀_eq, h, Int.cast_zero])
  have hcm₀_ge : (1 : ℝ) ≤ ‖c m₀‖ ^ 2 := by
    rw [hz₀_eq, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_pow, sq_abs]
    exact_mod_cast (by nlinarith [mul_self_pos.mpr hz₀_ne] : (1 : ℤ) ≤ z₀ ^ 2)
  have hparse : ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 = ∑ m ∈ Fset, ‖c m‖ ^ 2 := by
    simp_rw [hf_eq]
    exact integral_normSq_trigSum Fset c id Function.injective_id
  have hint_ge : (1 : ℝ) ≤ ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 := by
    rw [hparse]
    exact hcm₀_ge.trans (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖c m‖) hm₀)
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_eUnit_mul_b (freq k))
  by_contra! hlt
  have hlt_int : ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 < 1 := by
    have hres := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one ((hf_cont.norm).pow 2).continuousOn continuousOn_const
      (fun θ hθ ↦ pow_le_one₀ (norm_nonneg _) (hlt θ ⟨hθ.1.le, hθ.2⟩).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩,
        pow_lt_one₀ (norm_nonneg _) (hlt 0 ⟨le_rfl, zero_le_one⟩) two_ne_zero⟩
    simpa using hres
  linarith

/-- Uniform Kronecker dichotomy for bounded-term integer-frequency exponential sums `B₀ N` and
`B_l N`: either `‖B_l N γ‖ ≥ |(B₀ N γ).im| + κ` holds at some `γ ∈ [0, 1]` along an infinite
subset `S' ⊆ S` with uniform `κ > 0`, or `‖B_l N θ‖ ≤ |(B₀ N θ).im|` holds identically on `ℝ`
along an infinite subset `S' ⊆ S`. -/
theorem kronecker_dichotomy_eUnit_norm_im {r : ℕ} {S : Set ℕ} (hS : S.Infinite)
    (c₀ c_l : Fin r → ℂ) (f : ℕ → Fin r → ℤ) (B₀ B_l : ℕ → ℝ → ℂ)
    (hB₀ : ∀ N ∈ S, ∀ θ : ℝ, B₀ N θ = ∑ i : Fin r, c₀ i * eUnit ((f N i : ℝ) * θ))
    (hB_l : ∀ N ∈ S, ∀ θ : ℝ, B_l N θ = ∑ i : Fin r, c_l i * eUnit ((f N i : ℝ) * θ)) :
    (∃ (S' : Set ℕ) (κ : ℝ), S' ⊆ S ∧ S'.Infinite ∧ 0 < κ ∧
      ∀ N ∈ S', ∃ γ ∈ Set.Icc (0 : ℝ) 1, ‖B_l N γ‖ ≥ |(B₀ N γ).im| + κ) ∨
    (∃ S' ⊆ S, S'.Infinite ∧ ∀ N ∈ S', ∀ θ : ℝ, ‖B_l N θ‖ ≤ |(B₀ N θ).im|) := by
  classical
  by_cases hgap : ∃ (S' : Set ℕ) (κ : ℝ), S' ⊆ S ∧ S'.Infinite ∧ 0 < κ ∧
      ∀ N ∈ S', ∃ γ ∈ Set.Icc (0 : ℝ) 1, ‖B_l N γ‖ ≥ |(B₀ N γ).im| + κ
  · exact Or.inl hgap
  · right
    have happrox_all : ∀ k : ℕ, 1 ≤ k → ∃ N_cut : ℕ, ∀ N ∈ S, N_cut ≤ N →
        ∀ t : ℝ, ‖B_l N t‖ < |(B₀ N t).im| + 1 / (k : ℝ) := fun k hk ↦ by
      let U : Set ℕ := {N ∈ S | ∃ γ ∈ Set.Icc (0 : ℝ) 1,
        ‖B_l N γ‖ ≥ |(B₀ N γ).im| + 1 / (k : ℝ)}
      have hU_fin : U.Finite := by
        by_contra hU_inf
        have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        exact hgap ⟨U, 1 / (k : ℝ), Set.sep_subset _ _, hU_inf, hkpos, fun N hN ↦ hN.2⟩
      let N_cut : ℕ := (hU_fin.toFinset.sup id) + 1
      refine ⟨N_cut, fun N hNS hN_ge t ↦ ?_⟩
      by_contra! hge
      let γ : ℝ := Int.fract t
      have hγ_mem : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have hB0_fr : B₀ N γ = B₀ N t := by
        rw [hB₀ N hNS γ, hB₀ N hNS t]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [eUnit_int_mul_fract]
      have hBl_fr : B_l N γ = B_l N t := by
        rw [hB_l N hNS γ, hB_l N hNS t]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [eUnit_int_mul_fract]
      have hNU : N ∈ U := ⟨hNS, γ, hγ_mem, by rw [hBl_fr, hB0_fr]; exact hge⟩
      have hle_sup : N ≤ hU_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hU_fin.mem_toFinset.mpr hNU)
      dsimp only [N_cut] at hN_ge
      omega
    let v : ℕ → Fin (r + 1) → ℤ := fun N i ↦ Fin.cases (1 : ℤ) (fun j ↦ f N j) i
    rcases maximal_relation_subseq hS v (fun _ _ ↦ rfl) with
      ⟨Sstar, d, idx, Q₀, A, hSstar_sub, hSstar_inf, _, hQ₀_pos, hrel_eq, hno_short⟩
    refine ⟨Sstar, hSstar_sub, hSstar_inf, fun N₀ hN₀ θ₀ ↦ ?_⟩
    by_contra! hgt
    have hN₀S : N₀ ∈ S := hSstar_sub hN₀
    let gap : ℝ := ‖B_l N₀ θ₀‖ - |(B₀ N₀ θ₀).im|
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    let W₀ : ℝ := ∑ i : Fin r, ‖c₀ i‖
    let W_l : ℝ := ∑ i : Fin r, ‖c_l i‖
    let W : ℝ := W₀ + W_l + 1
    let rowSum : ℝ := (∑ i : Fin r, ∑ k : Fin d, |(A i.succ k : ℝ)|) + 1
    have hW_pos : 0 < W := by positivity
    have hrow_pos : 0 < rowSum := by positivity
    let δ : ℝ := min Real.pi (gap / (4 * W * rowSum))
    have hδ_pos : 0 < δ := lt_min Real.pi_pos (by positivity)
    have hδ_pi : δ ≤ Real.pi := min_le_left _ _
    have hδ_gap : δ * (rowSum * W) ≤ gap / 4 := by
      have h1 : δ ≤ gap / (4 * W * rowSum) := min_le_right _ _
      have h2 : δ * (4 * W * rowSum) ≤ gap := (le_div_iff₀ (by positivity)).mp h1
      linarith
    let M : ℕ := ⌈(d : ℝ) * Real.pi ^ 2 / δ ^ 2⌉₊ + 1
    have hM_large : (d : ℝ) * Real.pi ^ 2 / δ ^ 2 < (M : ℝ) := by
      have hc := Nat.le_ceil ((d : ℝ) * Real.pi ^ 2 / δ ^ 2)
      dsimp only [M]; push_cast; linarith
    let k_eps : ℕ := ⌈4 / gap⌉₊ + 1
    have hk_eps_ge : 1 ≤ k_eps := by omega
    have hk_eps_gap : 1 / (k_eps : ℝ) < gap / 4 := by
      have hc := Nat.le_ceil (4 / gap)
      have hgt4 : 4 / gap < (k_eps : ℝ) := by dsimp only [k_eps]; push_cast; linarith
      rw [one_div, inv_lt_iff_one_lt_mul₀ (by positivity)]
      have h1 := (div_lt_iff₀ hgap_pos).mp hgt4
      linarith
    rcases happrox_all k_eps hk_eps_ge with ⟨N_cut, hN_cut⟩
    let g : ℕ → Fin d → ℤ := fun N k ↦ v N (idx k)
    have hev_N : ∀ᶠ N in Filter.atTop ⊓ Filter.principal Sstar,
        N ∈ Sstar ∧ N_cut ≤ N ∧
          ∀ c : Fin d → ℤ, (∀ k, (c k).natAbs < M) →
            (∑ k : Fin d, c k * g N k = 0) → ∀ k, c k = 0 :=
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)).and
        ((Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop N_cut)).and
          (hno_short M))
    rcases (neBot_inf_princ hSstar_inf).nonempty_of_mem hev_N with
      ⟨N, hN_star, hN_cut_le, hN_inj⟩
    have hNS : N ∈ S := hSstar_sub hN_star
    let φ : Fin d → ℝ := fun k ↦ 2 * Real.pi * (g N₀ k : ℝ) * (θ₀ / (Q₀ : ℝ))
    rcases kronecker_approx hδ_pos hδ_pi hM_large hN_inj φ with ⟨τ, hτ⟩
    choose m hm using hτ
    let t_approx : ℝ := (Q₀ : ℝ) * (τ / (2 * Real.pi))
    have heUnit_bd : ∀ i : Fin r,
        ‖eUnit ((f N i : ℝ) * t_approx) - eUnit ((f N₀ i : ℝ) * θ₀)‖ ≤ rowSum * δ := fun i ↦ by
      let m_tot : ℤ := ∑ k : Fin d, A i.succ k * m k
      have he0 : eUnit ((f N₀ i : ℝ) * θ₀) = eUnit ((f N₀ i : ℝ) * θ₀ + (m_tot : ℝ)) := by
        rw [eUnit_add, eUnit_int, mul_one]
      rw [he0]
      refine (norm_eUnit_sub_le _ _).trans ?_
      have hrel_N : 2 * Real.pi * ((f N i : ℝ) * t_approx) =
          ∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ) := by
        have h1 := congrArg (Int.cast (R := ℝ)) (hrel_eq N hN_star i.succ)
        dsimp only [v, Fin.cases_succ] at h1; push_cast at h1
        have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        calc 2 * Real.pi * ((f N i : ℝ) * ((Q₀ : ℝ) * (τ / (2 * Real.pi))))
            = ((Q₀ : ℝ) * (f N i : ℝ)) * τ := by field_simp [h2pi_ne]
          _ = (∑ k : Fin d, (A i.succ k : ℝ) * (g N k : ℝ)) * τ := by rw [h1]
          _ = ∑ k : Fin d, (A i.succ k : ℝ) * ((g N k : ℝ) * τ) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrel_N₀ : 2 * Real.pi * ((f N₀ i : ℝ) * θ₀ + (m_tot : ℝ)) =
          ∑ k : Fin d, (A i.succ k : ℝ) * (φ k + (m k : ℝ) * (2 * Real.pi)) := by
        have h1 := congrArg (Int.cast (R := ℝ)) (hrel_eq N₀ hN₀ i.succ)
        dsimp only [v, Fin.cases_succ] at h1; push_cast at h1
        have hQne : (Q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmain : 2 * Real.pi * ((f N₀ i : ℝ) * θ₀) =
            ∑ k : Fin d, (A i.succ k : ℝ) * φ k := by
          calc 2 * Real.pi * ((f N₀ i : ℝ) * θ₀)
              = ((Q₀ : ℝ) * (f N₀ i : ℝ)) * (2 * Real.pi * (θ₀ / (Q₀ : ℝ))) := by
                field_simp [hQne]
            _ = (∑ k : Fin d, (A i.succ k : ℝ) * (g N₀ k : ℝ)) *
                (2 * Real.pi * (θ₀ / (Q₀ : ℝ))) := by rw [h1]
            _ = ∑ k : Fin d, (A i.succ k : ℝ) * φ k := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [φ]; ring
        have hm_eq : 2 * Real.pi * (m_tot : ℝ) =
            ∑ k : Fin d, (A i.succ k : ℝ) * ((m k : ℝ) * (2 * Real.pi)) := by
          dsimp only [m_tot]; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [mul_add, hmain, hm_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2pi_abs : 2 * Real.pi * |(f N i : ℝ) * t_approx -
          ((f N₀ i : ℝ) * θ₀ + (m_tot : ℝ))| =
          |2 * Real.pi * ((f N i : ℝ) * t_approx) -
            2 * Real.pi * ((f N₀ i : ℝ) * θ₀ + (m_tot : ℝ))| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [h2pi_abs, hrel_N, hrel_N₀, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin d, |(A i.succ k : ℝ) * ((g N k : ℝ) * τ) -
            (A i.succ k : ℝ) * (φ k + (m k : ℝ) * (2 * Real.pi))|
          ≤ ∑ k : Fin d, |(A i.succ k : ℝ)| * δ := Finset.sum_le_sum fun k _ ↦ by
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left (by simpa [sub_sub] using (hm k).le) (abs_nonneg _)
        _ = (∑ k : Fin d, |(A i.succ k : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ rowSum * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
            have h1 := Finset.single_le_sum
              (f := fun i' : Fin r ↦ ∑ k : Fin d, |(A i'.succ k : ℝ)|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            dsimp only [rowSum]; linarith
    have hdiff_l : ‖B_l N t_approx - B_l N₀ θ₀‖ ≤ W_l * rowSum * δ := by
      rw [hB_l N hNS t_approx, hB_l N₀ hN₀S θ₀, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin r, ‖c_l i * eUnit ((f N i : ℝ) * t_approx) -
            c_l i * eUnit ((f N₀ i : ℝ) * θ₀)‖
          ≤ ∑ i : Fin r, ‖c_l i‖ * (rowSum * δ) := Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_left (heUnit_bd i) (norm_nonneg _)
        _ = W_l * rowSum * δ := by rw [← Finset.sum_mul]; dsimp only [W_l]; ring
    have hdiff_0 : |(B₀ N t_approx).im - (B₀ N₀ θ₀).im| ≤ W₀ * rowSum * δ := by
      rw [← Complex.sub_im]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [hB₀ N hNS t_approx, hB₀ N₀ hN₀S θ₀, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin r, ‖c₀ i * eUnit ((f N i : ℝ) * t_approx) -
            c₀ i * eUnit ((f N₀ i : ℝ) * θ₀)‖
          ≤ ∑ i : Fin r, ‖c₀ i‖ * (rowSum * δ) := Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_left (heUnit_bd i) (norm_nonneg _)
        _ = W₀ * rowSum * δ := by rw [← Finset.sum_mul]; dsimp only [W₀]; ring
    have hBl_low : ‖B_l N₀ θ₀‖ ≤ ‖B_l N t_approx‖ + W_l * rowSum * δ := by
      have h := norm_sub_norm_le (B_l N₀ θ₀) (B_l N t_approx)
      rw [norm_sub_rev] at h; linarith
    have hB0_up : |(B₀ N t_approx).im| ≤ |(B₀ N₀ θ₀).im| + W₀ * rowSum * δ := by
      have h := abs_sub_abs_le_abs_sub (B₀ N t_approx).im (B₀ N₀ θ₀).im
      linarith
    have hW_sum : W_l * rowSum * δ + W₀ * rowSum * δ ≤ δ * (rowSum * W) := by
      have hnn : 0 ≤ rowSum * δ := by positivity
      dsimp only [W]; nlinarith
    have hN_ineq := hN_cut N hNS hN_cut_le t_approx
    have hgap_def : ‖B_l N₀ θ₀‖ - |(B₀ N₀ θ₀).im| = gap := rfl
    linarith [hδ_gap, hk_eps_gap]

/-- Continuous phase-lift zero generator: if `g : ℝ → ℝ` and `B_l : ℝ → ℂ` are continuous,
`‖B_l θ‖ = |g θ|` everywhere, and `g θ₀ ≠ 0` at `θ₀ ∈ (0, 1)`, then for every `C : ℕ`,
`g θ + (B_l θ * eUnit ((K : ℝ) * θ)).im` has at least `C` zeros in `[0, 1]` for all sufficiently
large `K : ℕ`. -/
theorem encard_zeros_im_balanced_phase {g : ℝ → ℝ} {B_l : ℝ → ℂ}
    (hg_cont : Continuous g) (hBl_cont : Continuous B_l)
    (hnorm : ∀ θ : ℝ, ‖B_l θ‖ = |g θ|) {θ₀ : ℝ} (hθ₀_mem : θ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hg_nz : g θ₀ ≠ 0) (C : ℕ) :
    ∀ᶠ K : ℕ in Filter.atTop,
      ((C : ℕ) : ℕ∞) ≤
        {θ ∈ Set.Icc (0 : ℝ) 1 | g θ + (B_l θ * eUnit ((K : ℝ) * θ)).im = 0}.encard := by
  let w : ℝ → ℂ := fun θ ↦ (-Complex.I * (g θ : ℂ)) / B_l θ
  have hBl_θ₀_nz : B_l θ₀ ≠ 0 := fun h0 ↦ hg_nz (abs_eq_zero.mp (by rw [← hnorm θ₀, h0, norm_zero]))
  have hw_contAt : ContinuousAt (fun θ : ℝ ↦ w θ / w θ₀) θ₀ := by
    have hw_at : ContinuousAt w θ₀ :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont)).continuousAt.div
        hBl_cont.continuousAt hBl_θ₀_nz
    have hw₀_nz : w θ₀ ≠ 0 := div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hg_nz))
      hBl_θ₀_nz
    exact hw_at.div continuousAt_const hw₀_nz
  have hw₀_div : w θ₀ / w θ₀ = 1 := by
    have hw₀_nz : w θ₀ ≠ 0 := div_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hg_nz))
      hBl_θ₀_nz
    exact div_self hw₀_nz
  have hev_ball : ∀ᶠ θ in nhds θ₀, g θ ≠ 0 ∧ ‖w θ / w θ₀ - 1‖ < 1 := by
    have h1 : ∀ᶠ θ in nhds θ₀, g θ ≠ 0 := hg_cont.continuousAt.eventually_ne hg_nz
    have h2 : ∀ᶠ θ in nhds θ₀, ‖w θ / w θ₀ - 1‖ < 1 := by
      have hm := hw_contAt.eventually (Metric.ball_mem_nhds (w θ₀ / w θ₀) zero_lt_one)
      exact hm.mono fun θ hθ ↦ by simpa [Metric.mem_ball, dist_eq_norm, hw₀_div] using hθ
    exact h1.and h2
  rcases Metric.eventually_nhds_iff.mp hev_ball with ⟨ε, hε_pos, hε_prop⟩
  let δ : ℝ := min (ε / 2) (min (θ₀ / 2) ((1 - θ₀) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos)
    (lt_min (half_pos hθ₀_mem.1) (half_pos (sub_pos.mpr hθ₀_mem.2)))
  let a : ℝ := θ₀ - δ
  let b : ℝ := θ₀ + δ
  have hab_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ ↦ by
    have hδ1 : δ ≤ θ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ (1 - θ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by dsimp [a] at hθ; linarith [hθ.1, hθ₀_mem.1],
      by dsimp [b] at hθ; linarith [hθ.2, hθ₀_mem.2]⟩
  have hab_good : ∀ θ ∈ Set.Icc a b, g θ ≠ 0 ∧ ‖w θ / w θ₀ - 1‖ < 1 := fun θ hθ ↦ by
    have hdist : dist θ θ₀ < ε := by
      rw [Real.dist_eq]
      have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
      have habs : |θ - θ₀| ≤ δ := abs_le.mpr ⟨by dsimp [a] at hθ; linarith [hθ.1],
        by dsimp [b] at hθ; linarith [hθ.2]⟩
      linarith
    exact hε_prop hdist
  have hw_norm : ∀ θ ∈ Set.Icc a b, ‖w θ‖ = 1 := fun θ hθ ↦ by
    have hgnz := (hab_good θ hθ).1
    dsimp only [w]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hnorm θ, div_self (abs_ne_zero.mpr hgnz)]
  have heUnit_arg : ∀ z : ℂ, ‖z‖ = 1 → eUnit (z.arg / (2 * Real.pi)) = z := fun z hz ↦ by
    rw [eUnit_apply, show (2 : ℂ) * (Real.pi : ℂ) * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) *
      Complex.I = (z.arg : ℂ) * Complex.I by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at h
  let φ₀ : ℝ := (w θ₀).arg / (2 * Real.pi)
  let φ : ℝ → ℝ := fun θ ↦ φ₀ + (w θ / w θ₀).arg / (2 * Real.pi)
  have hab_θ₀ : θ₀ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hφ_eUnit : ∀ θ ∈ Set.Icc a b, eUnit (φ θ) = w θ := fun θ hθ ↦ by
    have hw1 := hw_norm θ hθ
    have hw0 := hw_norm θ₀ hab_θ₀
    have hq_norm : ‖w θ / w θ₀‖ = 1 := by rw [norm_div, hw1, hw0, div_one]
    dsimp only [φ]
    rw [eUnit_add, heUnit_arg (w θ₀) hw0, heUnit_arg (w θ / w θ₀) hq_norm,
      mul_div_cancel₀ _ (fun h ↦ by rw [h, norm_zero] at hw0; norm_num at hw0)]
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
    have hBl_nz : ∀ θ ∈ Set.Icc a b, B_l θ ≠ 0 := fun θ hθ h0 ↦
      (hab_good θ hθ).1 (abs_eq_zero.mp (by rw [← hnorm θ, h0, norm_zero]))
    have hw_cont : ContinuousOn (fun θ ↦ w θ / w θ₀) (Set.Icc a b) :=
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp hg_cont).continuousOn).div
        hBl_cont.continuousOn hBl_nz).div_const (w θ₀)
    have hslit : ∀ θ ∈ Set.Icc a b, w θ / w θ₀ ∈ Complex.slitPlane := fun θ hθ ↦ by
      have hlt1 := (hab_good θ hθ).2
      have hre : |(w θ / w θ₀ - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hlt1
      rw [Complex.sub_re, Complex.one_re] at hre
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp hre).1]))
    have harg_cont : ContinuousOn (fun θ ↦ (w θ / w θ₀).arg) (Set.Icc a b) := fun θ hθ ↦
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun θ ↦ w θ / w θ₀)
        (Complex.continuousAt_arg (hslit θ hθ)) (hw_cont θ hθ)
    exact continuousOn_const.add (harg_cont.div_const _)
  have hφ_bound : ∀ θ : ℝ, |φ θ - φ₀| ≤ 1 / 2 := fun θ ↦ by
    dsimp only [φ]
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hle := Complex.abs_arg_le_pi (w θ / w θ₀)
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  let K_min : ℕ := ⌈((C : ℝ) + 2) / (2 * δ)⌉₊ + 1
  filter_upwards [Filter.eventually_ge_atTop K_min] with K hK
  have h2δK : (C : ℝ) + 2 < 2 * δ * (K : ℝ) := by
    have hc := Nat.le_ceil (((C : ℝ) + 2) / (2 * δ))
    have hgt : ((C : ℝ) + 2) / (2 * δ) < (K : ℝ) := by
      have hKm : (K_min : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      dsimp only [K_min] at hKm; push_cast at hKm; linarith
    have hpos2δ : 0 < 2 * δ := by positivity
    have h1 := (div_lt_iff₀ hpos2δ).mp hgt
    linarith
  let ψ : ℝ → ℝ := fun θ ↦ (K : ℝ) * θ - φ θ
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).sub hφ_cont
  have hψ_diff : (C : ℝ) + 1 < ψ b - ψ a := by
    have hb_ba : b - a = 2 * δ := by dsimp [a, b]; ring
    have hba_K : (K : ℝ) * b - (K : ℝ) * a = 2 * δ * (K : ℝ) := by
      rw [← mul_sub, hb_ba]; ring
    have h1 := (abs_le.mp (hφ_bound a)).2
    have h2 := (abs_le.mp (hφ_bound b)).2
    have h1' := (abs_le.mp (hφ_bound a)).1
    dsimp only [ψ]
    linarith
  let m₀ : ℤ := ⌊ψ a⌋ + 1
  have hab_le : a ≤ b := by dsimp [a, b]; linarith
  have hex_root : ∀ j : Fin C, ∃ θ ∈ Set.Icc a b, ψ θ = ((m₀ + (j.val : ℤ) : ℤ) : ℝ) :=
    fun j ↦ by
      have hm_low : ψ a ≤ ((m₀ + (j.val : ℤ) : ℤ) : ℝ) := by
        dsimp only [m₀]; push_cast
        have hfl := Int.lt_floor_add_one (ψ a)
        have hjnn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      have hm_high : ((m₀ + (j.val : ℤ) : ℤ) : ℝ) ≤ ψ b := by
        dsimp only [m₀]; push_cast
        have hfl : (⌊ψ a⌋ : ℝ) ≤ ψ a := Int.floor_le (ψ a)
        have hj_lt : (j.val : ℝ) ≤ (C : ℝ) - 1 := by
          have := j.isLt
          have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast this
          push_cast at h1; linarith
        linarith
      exact intermediate_value_Icc hab_le hψ_cont ⟨hm_low, hm_high⟩
  choose x hx_mem hx_ψ using hex_root
  have hx_inj : Function.Injective x := fun j₁ j₂ heq ↦ by
    have hψ_eq : ((m₀ + (j₁.val : ℤ) : ℤ) : ℝ) = ((m₀ + (j₂.val : ℤ) : ℤ) : ℝ) := by
      rw [← hx_ψ j₁, heq, hx_ψ j₂]
    have hint : m₀ + (j₁.val : ℤ) = m₀ + (j₂.val : ℤ) := Int.cast_inj.mp hψ_eq
    exact Fin.ext (by omega)
  have hx_zero : ∀ j : Fin C, g (x j) + (B_l (x j) * eUnit ((K : ℝ) * x j)).im = 0 := fun j ↦ by
    have hK_eq : (K : ℝ) * x j = φ (x j) + ((m₀ + (j.val : ℤ) : ℤ) : ℝ) := by
      have h := hx_ψ j; dsimp only [ψ] at h; linarith
    have he_eq : eUnit ((K : ℝ) * x j) = w (x j) := by
      rw [hK_eq, eUnit_add, eUnit_int, mul_one, hφ_eUnit (x j) (hx_mem j)]
    have hBl_nz : B_l (x j) ≠ 0 := fun h0 ↦
      (hab_good (x j) (hx_mem j)).1 (abs_eq_zero.mp (by rw [← hnorm (x j), h0, norm_zero]))
    have hprod : B_l (x j) * eUnit ((K : ℝ) * x j) = -Complex.I * (g (x j) : ℂ) := by
      rw [he_eq]; dsimp only [w]; exact mul_div_cancel₀ _ hBl_nz
    rw [hprod]
    simp
  have hsub : Set.range x ⊆
      {θ ∈ Set.Icc (0 : ℝ) 1 | g θ + (B_l θ * eUnit ((K : ℝ) * θ)).im = 0} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨hab_sub (hx_mem j), hx_zero j⟩
  calc ((C : ℕ) : ℕ∞) = (Set.range x).encard := by
        rw [← Set.image_univ, hx_inj.injOn.encard_image, Set.encard_univ,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    _ ≤ {θ ∈ Set.Icc (0 : ℝ) 1 | g θ + (B_l θ * eUnit ((K : ℝ) * θ)).im = 0}.encard :=
        encard_mono hsub

/-- Unified `lem2` + `signchange` zero-counting theorem on `[0, 1]`: when either
`‖B N last (γ N)‖ ≥ |(B N 0 (γ N)).im| + κ` (`κ > 0`) or `‖B N last (γ N)‖ ≥ |(B N 0 (γ N)).im|`
together with `1 ≤ ‖B N j_mid (γ N)‖` for some `0 < j_mid < l`, the imaginary part of
`∑ j, B N j θ * eUnit (r N j * θ)` has at least `C` zeros in `[0, 1]` for infinitely many
`N ∈ 𝓝`. -/
theorem exists_many_zeros_of_lem2_signchange {l D_term : ℕ} (hl : 1 ≤ l) {R : Finset ℂ}
    {𝓝 : Set ℕ} (h𝓝 : 𝓝.Infinite) {ρ : Fin (l + 1) → ℝ}
    (hρ_mono : StrictMono ρ) (hρ0 : ρ 0 = 0) (hρl : ρ ⟨l, Nat.lt_succ_self l⟩ = 1)
    {K : ℕ → Fin (l + 1) → ℕ} (hK : ∀ N ∈ 𝓝, ∀ j, K N j ≤ D_term)
    {coeff : ℕ → Fin (l + 1) → ℕ → ℂ}
    (hcoeff : ∀ N ∈ 𝓝, ∀ j k, k < K N j → coeff N j k ∈ R)
    {freq : ℕ → Fin (l + 1) → ℕ → ℝ}
    (hfreq : ∀ j, Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝓝) (nhds 0))
    {r : ℕ → Fin (l + 1) → ℝ} (hr0 : ∀ N ∈ 𝓝, r N 0 = 0)
    (hr : ∀ j, Filter.Tendsto (fun N : ℕ ↦ r N j / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝓝) (nhds (ρ j)))
    {γ : ℕ → ℝ} (hγ : ∀ N ∈ 𝓝, γ N ∈ Set.Icc (0 : ℝ) 1)
    (hdom :
      (∃ κ : ℝ, 0 < κ ∧ ∀ N ∈ 𝓝,
        ‖∑ k ∈ Finset.range (K N ⟨l, Nat.lt_succ_self l⟩),
          coeff N ⟨l, Nat.lt_succ_self l⟩ k *
            eUnit (freq N ⟨l, Nat.lt_succ_self l⟩ k * γ N)‖ ≥
          |(∑ k ∈ Finset.range (K N 0),
            coeff N 0 k * eUnit (freq N 0 k * γ N)).im| + κ) ∨
      (∃ j_mid : Fin (l + 1), 0 < j_mid.val ∧ j_mid.val < l ∧ ∀ N ∈ 𝓝,
        ‖∑ k ∈ Finset.range (K N ⟨l, Nat.lt_succ_self l⟩),
          coeff N ⟨l, Nat.lt_succ_self l⟩ k *
            eUnit (freq N ⟨l, Nat.lt_succ_self l⟩ k * γ N)‖ ≥
          |(∑ k ∈ Finset.range (K N 0),
            coeff N 0 k * eUnit (freq N 0 k * γ N)).im| ∧
        1 ≤ ‖∑ k ∈ Finset.range (K N j_mid),
          coeff N j_mid k * eUnit (freq N j_mid k * γ N)‖))
    (C : ℕ) :
    let B : ℕ → Fin (l + 1) → ℝ → ℂ := fun N j θ ↦
      ∑ k ∈ Finset.range (K N j), coeff N j k * eUnit (freq N j k * θ)
    ∃ N ∈ 𝓝,
      ((C : ℕ) : ℕ∞) ≤
        {θ ∈ Set.Icc (0 : ℝ) 1 |
          (∑ j : Fin (l + 1), B N j θ * eUnit (r N j * θ)).im = 0}.encard := by
  classical
  intro B
  rcases lem2 (l := l) (D := D_term) (R := R) h𝓝 (ρ := ρ) hK hcoeff hfreq hr hγ with
    ⟨𝓝₂, h𝓝₂_sub, h𝓝₂_inf, b, hb_lim, happrox⟩
  have hNe₂ : (Filter.atTop ⊓ Filter.principal 𝓝₂).NeBot := neBot_inf_princ h𝓝₂_inf
  let jₗ : Fin (l + 1) := ⟨l, Nat.lt_succ_self l⟩
  have hb0_im_lim : Filter.Tendsto (fun N : ℕ ↦ |(B N 0 (γ N)).im|)
      (Filter.atTop ⊓ Filter.principal 𝓝₂) (nhds |(b 0).im|) := by
    have h0_eq : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₂,
        B N 0 (γ N) * eUnit (r N 0 * γ N) = B N 0 (γ N) :=
      Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun N hN ↦ by
        rw [hr0 N (h𝓝₂_sub hN), zero_mul, eUnit_zero, mul_one])
    exact (continuous_abs.comp Complex.continuous_im).continuousAt.tendsto.comp
      ((hb_lim 0).congr' h0_eq)
  have hbl_norm_lim : Filter.Tendsto (fun N : ℕ ↦ ‖B N jₗ (γ N)‖)
      (Filter.atTop ⊓ Filter.principal 𝓝₂) (nhds ‖b jₗ‖) := by
    have hl_eq : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₂,
        ‖B N jₗ (γ N) * eUnit (r N jₗ * γ N)‖ = ‖B N jₗ (γ N)‖ :=
      Filter.Eventually.of_forall fun N ↦ by rw [norm_mul, norm_eUnit, mul_one]
    exact ((hb_lim jₗ).norm).congr' hl_eq
  let a₀ : ℝ := (b 0).im
  let a : Fin l → ℂ := fun j ↦ -(Complex.I / 2) * b j.succ
  let ρ' : Fin l → ℝ := fun j ↦ ρ j.succ
  let jLast : Fin l := ⟨l - 1, by omega⟩
  have hjLast_succ : jLast.succ = jₗ := Fin.ext (by dsimp [jLast, jₗ]; omega)
  have h2a_last : 2 * ‖a jLast‖ = ‖b jₗ‖ := by
    dsimp only [a]
    rw [hjLast_succ, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    ring
  have hsign_cond : 2 * ‖a jLast‖ > |a₀| ∨
      (2 * ‖a jLast‖ ≥ |a₀| ∧ ∃ j : Fin l, j.val + 1 < l ∧ a j ≠ 0) := by
    rcases hdom with ⟨κ, hκ, hgapN⟩ | ⟨j_mid, hj_pos, hj_lt, hbalN⟩
    · left
      have hle_lim : |a₀| + κ ≤ ‖b jₗ‖ :=
        le_of_tendsto_of_tendsto (hb0_im_lim.add_const κ) hbl_norm_lim
          (Filter.eventually_inf_principal.mpr
            (Filter.Eventually.of_forall fun N hN ↦ hgapN N (h𝓝₂_sub hN)))
      rw [h2a_last]; linarith
    · right
      have hle_lim : |a₀| ≤ ‖b jₗ‖ :=
        le_of_tendsto_of_tendsto hb0_im_lim hbl_norm_lim
          (Filter.eventually_inf_principal.mpr
            (Filter.Eventually.of_forall fun N hN ↦ (hbalN N (h𝓝₂_sub hN)).1))
      have hbj_ge : 1 ≤ ‖b j_mid‖ := by
        have hjm_lim : Filter.Tendsto (fun N : ℕ ↦ ‖B N j_mid (γ N)‖)
            (Filter.atTop ⊓ Filter.principal 𝓝₂) (nhds ‖b j_mid‖) :=
          ((hb_lim j_mid).norm).congr' (Filter.Eventually.of_forall fun N ↦ by
            rw [norm_mul, norm_eUnit, mul_one])
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hjm_lim
          (Filter.eventually_inf_principal.mpr
            (Filter.Eventually.of_forall fun N hN ↦ (hbalN N (h𝓝₂_sub hN)).2))
      let jMid : Fin l := ⟨j_mid.val - 1, by omega⟩
      have hjMid_succ : jMid.succ = j_mid := Fin.ext (by dsimp [jMid]; omega)
      refine ⟨by rwa [h2a_last], jMid, by dsimp [jMid]; omega, ?_⟩
      dsimp only [a]; rw [hjMid_succ]
      refine mul_ne_zero (by simp) (fun h0 ↦ ?_)
      rw [h0, norm_zero] at hbj_ge; linarith
  let 𝓝₂_low : Set ℕ := {N ∈ 𝓝₂ | γ N ≤ 1 / 2}
  let 𝓝₂_high : Set ℕ := {N ∈ 𝓝₂ | 1 / 2 < γ N}
  have hhalf : 𝓝₂_low.Infinite ∨ 𝓝₂_high.Infinite := by
    by_contra! hboth
    exact h𝓝₂_inf ((hboth.1.union hboth.2).subset fun N hN ↦
      (le_or_gt (γ N) (1 / 2)).imp (fun h ↦ ⟨hN, h⟩) (fun h ↦ ⟨hN, h⟩))
  have hH_im : ∀ u : ℝ,
      a₀ + ∑ j : Fin l, (a j * eUnit (ρ' j * u) + starRingEnd ℂ (a j) * eUnit (-ρ' j * u)).re =
        (∑ j : Fin (l + 1), b j * eUnit (ρ j * u)).im := fun u ↦ by
    dsimp only [a₀, a, ρ']
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [Complex.add_im, hρ0, zero_mul, eUnit_zero, mul_one]; congr 1
    rw [Complex.im_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    set z : ℂ := b j.succ * eUnit (ρ j.succ * u)
    have heu : eUnit (-ρ j.succ * u) = starRingEnd ℂ (eUnit (ρ j.succ * u)) := by
      rw [← eUnit_neg]; ring_nf
    have h1 : -(Complex.I / 2) * b j.succ * eUnit (ρ j.succ * u) +
        starRingEnd ℂ (-(Complex.I / 2) * b j.succ) * eUnit (-ρ j.succ * u) =
        (-(Complex.I / 2) * z) + starRingEnd ℂ (-(Complex.I / 2) * z) := by
      rw [heu]; dsimp only [z]; simp only [map_mul]; ring
    rw [h1, Complex.add_re, Complex.conj_re]
    simp [Complex.mul_re, div_eq_mul_inv]; ring
  let K_osc : ℕ := C + 1
  have hK_osc1 : 1 ≤ K_osc := by dsimp [K_osc]; omega
  have hdir_run : ∀ {𝓝₃ : Set ℕ}, 𝓝₃ ⊆ 𝓝₂ → 𝓝₃.Infinite → ∀ (s : ℝ), s = 1 ∨ s = -1 →
      (∀ N ∈ 𝓝₃, (s = 1 → γ N ≤ 1 / 2) ∧ (s = -1 → 1 / 2 < γ N)) →
      ∃ N ∈ 𝓝, ((C : ℕ) : ℕ∞) ≤
        {θ ∈ Set.Icc (0 : ℝ) 1 |
          (∑ j : Fin (l + 1), B N j θ * eUnit (r N j * θ)).im = 0}.encard := by
    intro 𝓝₃ h𝓝₃_sub h𝓝₃_inf s hs hγ_side
    let a_s : Fin l → ℂ := fun j ↦ if s = 1 then a j else starRingEnd ℂ (a j)
    have hcond_s : 2 * ‖a_s jLast‖ > |a₀| ∨
        (2 * ‖a_s jLast‖ ≥ |a₀| ∧ ∃ j : Fin l, j.val + 1 < l ∧ a_s j ≠ 0) := by
      rcases hs with rfl | rfl
      · simpa [a_s] using hsign_cond
      · simpa [a_s, show (-1 : ℝ) ≠ 1 by norm_num, Complex.norm_conj] using hsign_cond
    obtain ⟨η, hη, hosc⟩ := signchange hl a₀ a_s ρ'
      (fun j₁ j₂ hj ↦ hρ_mono (Fin.succ_lt_succ_iff.mpr hj))
      (fun j ↦ hρ0 ▸ hρ_mono (Fin.succ_pos j))
      (by change ρ jLast.succ = 1; rw [hjLast_succ]; exact hρl)
      hcond_s
    have hH_s : ∀ v : ℝ,
        a₀ + ∑ j : Fin l,
          (a_s j * eUnit (ρ' j * v) + starRingEnd ℂ (a_s j) * eUnit (-ρ' j * v)).re =
          (∑ j : Fin (l + 1), b j * eUnit (ρ j * (s * v))).im := fun v ↦ by
      rw [← hH_im (s * v)]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hs with rfl | rfl
      · simp [a_s]
      · simp only [a_s, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [show ρ' j * (-1 * v) = -ρ' j * v by ring,
          show -ρ' j * (-1 * v) = ρ' j * v by ring, add_comm]
    have hex_seq : ∀ M_len : ℕ, ∃ v : Fin M_len → ℝ, StrictMono v ∧ (∀ i, 0 < v i) ∧
        ∀ i : Fin M_len,
          (Even i.val → (∑ j : Fin (l + 1), b j * eUnit (ρ j * (s * v i))).im ≤ -η) ∧
          (Odd i.val → η ≤ (∑ j : Fin (l + 1), b j * eUnit (ρ j * (s * v i))).im) := by
      intro M_len
      induction M_len with
      | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | succ m ih =>
        rcases ih with ⟨v₀, hv₀_mono, hv₀_pos, hv₀_alt⟩
        let M_bd : ℝ := if hm : m = 0 then 0 else v₀ ⟨m - 1, by omega⟩
        have hM_nn : 0 ≤ M_bd := by
          dsimp only [M_bd]; split_ifs <;> [exact le_rfl; exact (hv₀_pos _).le]
        rcases hosc M_bd with ⟨u₁, u₂, hu₁, hu₂, hge₁, hle₂⟩
        dsimp only at hge₁ hle₂
        rw [hH_s u₁] at hge₁; rw [hH_s u₂] at hle₂
        let v_top : ℝ := if Even m then u₂ else u₁
        have hv_top_gt : M_bd < v_top := by dsimp only [v_top]; split_ifs <;> assumption
        let v' : Fin (m + 1) → ℝ := fun i ↦ if hi : i.val < m then v₀ ⟨i.val, hi⟩ else v_top
        have hv₀_lt_top : ∀ i : Fin m, v₀ i < v_top := fun i ↦ by
          have hm0 : m ≠ 0 := Nat.ne_zero_of_lt i.isLt
          have hle : v₀ i ≤ M_bd := by
            dsimp only [M_bd]; rw [dite_eq_right hm0]
            exact hv₀_mono.monotone (Fin.le_def.mpr (by dsimp; omega))
          exact lt_of_le_of_lt hle hv_top_gt
        refine ⟨v', fun i₁ i₂ hlt ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · by_cases hi₂ : i₂.val < m
          · have hi₁ : i₁.val < m := lt_trans hlt hi₂
            simp only [v', hi₁, hi₂, ↓reduceDIte]; exact hv₀_mono (Fin.lt_def.mpr hlt)
          · have hi₁ : i₁.val < m := by omega
            simp only [v', hi₁, hi₂, ↓reduceDIte]; exact hv₀_lt_top ⟨i₁.val, hi₁⟩
        · by_cases hi : i.val < m
          · simp only [v', hi, ↓reduceDIte]; exact hv₀_pos ⟨i.val, hi⟩
          · simp only [v', hi, ↓reduceDIte]; exact lt_of_le_of_lt hM_nn hv_top_gt
        · by_cases hi : i.val < m
          · simp only [v', hi, ↓reduceDIte]; exact hv₀_alt ⟨i.val, hi⟩
          · have him : i.val = m := by omega
            simp only [v', him, lt_self_iff_false, ↓reduceDIte, v_top]
            rcases Nat.even_or_odd m with hm_ev | hm_odd
            · simp only [hm_ev, ↓reduceIte]
              exact ⟨fun _ ↦ hle₂, fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hm_ev)⟩
            · simp only [Nat.not_even_iff_odd.mpr hm_odd, ↓reduceIte]
              exact ⟨False.elim, fun _ ↦ hge₁⟩
    rcases hex_seq (2 * K_osc) with ⟨v, hv_mono, hv_pos, hv_alt⟩
    let iLast : Fin (2 * K_osc) := ⟨2 * K_osc - 1, by omega⟩
    let C_bd : ℝ := v iLast + 1
    have hC_bd : 0 < C_bd := by linarith [hv_pos iLast]
    have hv_in : ∀ i : Fin (2 * K_osc), s * v i ∈ Set.Ioo (-C_bd) C_bd := fun i ↦ by
      have hpos := hv_pos i
      have hle : v i ≤ v iLast :=
        hv_mono.monotone (Fin.le_def.mpr (by have := i.isLt; dsimp [iLast]; omega))
      rcases hs with rfl | rfl
      · simp only [one_mul]; exact ⟨by linarith, by dsimp [C_bd]; linarith⟩
      · simp only [neg_mul, one_mul]; exact ⟨by dsimp [C_bd]; linarith, by linarith⟩
    have hev_app := (happrox C_bd hC_bd (η / 2) (half_pos hη)).filter_mono
      (inf_le_inf_left _ (Filter.principal_mono.mpr h𝓝₃_sub))
    have hev_N : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₃,
        N ∈ 𝓝₃ ∧ 1 ≤ N ∧ 2 * C_bd < (N : ℝ) :=
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)).and
        ((Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)).and
          (Filter.Eventually.filter_mono inf_le_left
            ((tendsto_natCast_atTop_atTop :
              Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop).eventually
              (Filter.eventually_gt_atTop (2 * C_bd)))))
    rcases (neBot_inf_princ h𝓝₃_inf).nonempty_of_mem (hev_app.and hev_N) with
      ⟨N, hN_app, hN₃, hN1, hN_big⟩
    have hN₂ : N ∈ 𝓝₂ := h𝓝₃_sub hN₃
    have hN₀ : N ∈ 𝓝 := h𝓝₂_sub hN₂
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    let G_N : ℝ → ℝ := fun θ ↦ (∑ j : Fin (l + 1), B N j θ * eUnit (r N j * θ)).im
    have hG_cont : Continuous G_N := by
      refine Complex.continuous_im.comp (continuous_finsetSum _ fun j _ ↦ ?_)
      exact (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_eUnit_mul_b _)).mul (continuous_eUnit_mul_b _)
    let α_ord : Fin (2 * K_osc) → ℝ := fun i ↦
      if s = 1 then γ N + v i / (N : ℝ)
      else γ N - v ⟨2 * K_osc - 1 - i.val, by omega⟩ / (N : ℝ)
    have hα_mono : StrictMono α_ord := fun i₁ i₂ hi ↦ by
      rcases hs with rfl | rfl
      · simp only [α_ord, ↓reduceIte]
        linarith [div_lt_div_of_pos_right (hv_mono hi) hNpos]
      · simp only [α_ord, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
        have hrev : (⟨2 * K_osc - 1 - i₂.val, by omega⟩ : Fin (2 * K_osc)) <
            ⟨2 * K_osc - 1 - i₁.val, by omega⟩ :=
          Fin.lt_def.mpr (by have := i₂.isLt; have := Fin.lt_def.mp hi; dsimp; omega)
        linarith [div_lt_div_of_pos_right (hv_mono hrev) hNpos]
    have hα_mem : ∀ i : Fin (2 * K_osc), α_ord i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      have hγ01 := hγ N hN₀
      rcases hs with rfl | rfl
      · simp only [α_ord, ↓reduceIte]
        have hlow := (hγ_side N hN₃).1 rfl
        have hpos := div_pos (hv_pos i) hNpos
        have hle : v i ≤ v iLast :=
          hv_mono.monotone (Fin.le_def.mpr (by have := i.isLt; dsimp [iLast]; omega))
        have hdiv : v i / (N : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hNpos two_pos]; dsimp [C_bd] at hN_big; nlinarith
        exact ⟨by linarith [hγ01.1], by linarith⟩
      · simp only [α_ord, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
        let i' : Fin (2 * K_osc) := ⟨2 * K_osc - 1 - i.val, by omega⟩
        have hhi := (hγ_side N hN₃).2 rfl
        have hpos := div_pos (hv_pos i') hNpos
        have hle : v i' ≤ v iLast :=
          hv_mono.monotone (Fin.le_def.mpr (by have := i'.isLt; dsimp [iLast]; omega))
        have hdiv : v i' / (N : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hNpos two_pos]; dsimp [C_bd] at hN_big; nlinarith
        exact ⟨by linarith, by linarith [hγ01.2]⟩
    have hG_at_v : ∀ i : Fin (2 * K_osc),
        (Even i.val → G_N (γ N + (s * v i) / (N : ℝ)) ≤ -(η / 2)) ∧
        (Odd i.val → η / 2 ≤ G_N (γ N + (s * v i) / (N : ℝ))) := fun i ↦ by
      have happ := hN_app (s * v i) (hv_in i)
      have him_lt : |G_N (γ N + (s * v i) / (N : ℝ)) -
          (∑ j : Fin (l + 1), b j * eUnit (ρ j * (s * v i))).im| < η / 2 := by
        rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans_lt happ
      exact ⟨fun hev ↦ by linarith [(abs_lt.mp him_lt).2, (hv_alt i).1 hev],
        fun hodd ↦ by linarith [(abs_lt.mp him_lt).1, (hv_alt i).2 hodd]⟩
    have hosc_G : OscillatesOn (if s = 1 then G_N else fun θ ↦ -G_N θ)
        0 1 (-(η / 2)) (η / 2) K_osc := by
      refine oscillatesOn_of_alt_bounds (by linarith : -(η / 2) < η / 2)
        (by split_ifs <;> [exact hG_cont.continuousOn; exact hG_cont.neg.continuousOn])
        hα_mono hα_mem (fun j ↦ ?_)
      rcases hs with rfl | rfl
      · simp only [↓reduceIte, α_ord]
        have h0 := (hG_at_v ⟨2 * j.val, by omega⟩).1 ⟨j.val, by dsimp; omega⟩
        have h1 := (hG_at_v ⟨2 * j.val + 1, by omega⟩).2 ⟨j.val, rfl⟩
        simpa only [one_mul] using And.intro h0 h1
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, α_ord]
        let i_odd : Fin (2 * K_osc) := ⟨2 * K_osc - 1 - 2 * j.val, by omega⟩
        let i_ev : Fin (2 * K_osc) := ⟨2 * K_osc - 1 - (2 * j.val + 1), by omega⟩
        have hodd_p : Odd i_odd.val := ⟨K_osc - 1 - j.val, by have := j.isLt; dsimp [i_odd]; omega⟩
        have hev_p : Even i_ev.val := ⟨K_osc - 1 - j.val, by have := j.isLt; dsimp [i_ev]; omega⟩
        have h0 := (hG_at_v i_odd).2 hodd_p
        have h1 := (hG_at_v i_ev).1 hev_p
        rw [show γ N + (-1 * v i_odd) / (N : ℝ) = γ N - v i_odd / (N : ℝ) by ring] at h0
        rw [show γ N + (-1 * v i_ev) / (N : ℝ) = γ N - v i_ev / (N : ℝ) by ring] at h1
        exact ⟨by linarith, by linarith⟩
    have hroots := hosc_G.encard_roots_ge
      (by split_ifs <;> [exact hG_cont.continuousOn; exact hG_cont.neg.continuousOn])
      (by linarith) (half_pos hη) hK_osc1
    have hset_eq : {θ ∈ Set.Icc (0 : ℝ) 1 |
        (if s = 1 then G_N else fun θ ↦ -G_N θ) θ = 0} =
        {θ ∈ Set.Icc (0 : ℝ) 1 | G_N θ = 0} := by
      ext θ; split_ifs <;> simp
    rw [hset_eq] at hroots
    refine ⟨N, hN₀, le_trans ?_ hroots⟩
    exact_mod_cast (by dsimp [K_osc]; omega : C ≤ 2 * K_osc - 1)
  rcases hhalf with hlow | hhigh
  · exact hdir_run (Set.sep_subset _ _) hlow 1 (Or.inl rfl)
      (fun N hN ↦ ⟨fun _ ↦ hN.2, fun h ↦ absurd h (by norm_num)⟩)
  · exact hdir_run (Set.sep_subset _ _) hhigh (-1) (Or.inr rfl)
      (fun N hN ↦ ⟨fun h ↦ absurd h (by norm_num), fun _ ↦ hN.2⟩)

end

end Papers.arxiv_2312_04454
