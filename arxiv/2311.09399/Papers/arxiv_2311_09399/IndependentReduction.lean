module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import Papers.arxiv_2311_09399.DenseBox
public import Papers.arxiv_2311_09399.GapKrylov
public import Papers.arxiv_2311_09399.GapCoset
public import Papers.arxiv_2311_09399.GapCompanion

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearly Independent Krylov Orbit Reduction

Formalization of the full Case 2 reduction in the proof of Theorem 1 given Lemma 3.1 of Krachun
and Petrov (`arXiv:2311.09399v1`). Combining the Krylov dilation inclusions (`GapKrylov`),
coordinate bounds (`GapKrylov`), coset sum-of-dilates disjointness (`GapCoset`), coset count
bound and companion operator embedding (`GapCompanion`), and the dense shifted-cube lower bound
(`DenseBox`), we establish the asymptotic lower bound
`(h_circ - η) * |A'| ≤ |A' + T_ℤ A'|` whenever a proper centered progression `P` covering `A'` and
`T_ℤ A'` is sufficiently long and proper and the Krylov orbit of its longest step is linearly
independent over `ℚ`. All results are proved under standard Lean axioms.

## Main declarations

* `case2_independent_krylov_lower_bound`: asymptotic sum-of-dilates lower bound under linear
  independence of the Krylov orbit of the longest generator of a proper centered progression.

## Source correspondence

`arXiv:2311.09399v1`: Section 3.3, Case 2 (ll. 621–685).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09399

open Finset AddCommGroup

private lemma coeffNumBound_pos {C n : ℕ} (hn : 1 ≤ n) : 1 ≤ coeffNumBound C n := by
  rw [coeffNumBound_def]
  exact Nat.mul_pos hn (Nat.mul_pos (Nat.factorial_pos n) (pow_pos (le_max_right C 1) n))

private lemma one_le_h_circ {d : ℕ} {T_ℤ : Module.End ℤ (Fin d → ℤ)} {h_circ : ℝ}
    (hh : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion) :
    1 ≤ h_circ := by
  have h1 : (1 : WithTop ℝ) ≤ (intEndToReal T_ℤ).circDilateExpansion :=
    LinearMap.one_le_circDilateExpansion (intEndToReal T_ℤ)
  rw [← hh] at h1
  exact WithTop.coe_le_coe.mp h1

private lemma div_add_one_le_floor_add_one {a b : ℕ} (hb : 0 < b) {F : ℝ}
    (hcard : (a : ℝ) ≤ F * (b : ℝ)) :
    a / b + 1 ≤ Nat.floor F + 1 := by
  have hmul : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ F * (b : ℝ) :=
    (by exact_mod_cast Nat.div_mul_le_self a b : ((a / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ)).trans
      hcard
  have hdiv : ((a / b : ℕ) : ℝ) ≤ F :=
    le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr hb)
  exact Nat.add_le_add_right (Nat.le_floor hdiv) 1

private lemma le_div_add_one_mul {a b : ℕ} (hb : 0 < b) : a ≤ (a / b + 1) * b := by
  have hlt := Nat.lt_mul_div_succ a hb
  rw [mul_comm] at hlt
  exact hlt.le

private lemma card_eq_sum_card_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) :
    ∑ c ∈ s.image f, (s.filter fun a ↦ f a = c).card = s.card := by
  classical
  have hdisj : ((s.image f : Finset β) : Set β).PairwiseDisjoint
      (fun c ↦ s.filter fun a ↦ f a = c) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hbi : (s.image f).biUnion (fun c ↦ s.filter fun a ↦ f a = c) = s := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, ha, _⟩; exact ha
    · intro ha; exact ⟨f a, ⟨a, ha, rfl⟩, ha, rfl⟩
  rw [← Finset.card_biUnion hdisj, hbi]

private lemma linear_combination_bound_algebra {h η : ℝ} (hh : 0 < h) :
    h - η ≤ (h - η / 2) * (1 - η / (2 * h)) := by
  have hdiff : (h - η / 2) * (1 - η / (2 * h)) - (h - η) = η ^ 2 / (4 * h) := by
    field_simp
    ring
  have hnn : 0 ≤ η ^ 2 / (4 * h) := by positivity
  linarith

/-- Asymptotic sum-of-dilates lower bound for a dense subset of a sufficiently long and proper
centered progression whose longest generator has a rationally linearly independent Krylov orbit. -/
theorem case2_independent_krylov_lower_bound {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet1 : LinearMap.det (intEndToReal (1 + T_ℤ)) ≠ 0)
    {h_circ : ℝ} (hh : (h_circ : WithTop ℝ) = (intEndToReal T_ℤ).circDilateExpansion)
    (n₀ : ℕ) {F : ℝ} (hF : 0 < F) {η : ℝ} (hη : 0 < η) :
    ∃ L_min : ℕ, 1 ≤ L_min ∧
      ∀ (P : CenteredProgression (Fin d → ℤ)), P.IsProper → 1 ≤ P.dim → P.dim ≤ n₀ →
        ∀ (A' : Finset (Fin d → ℤ)), A'.Nonempty →
          A' ⊆ P.toFinset → A'.image T_ℤ ⊆ P.toFinset →
          (#P.toFinset : ℝ) ≤ F * (#A' : ℝ) →
          ∀ (j₀ : Fin P.dim), (∀ s, P.length s ≤ P.length j₀) → L_min ≤ P.length j₀ →
          let R := #P.toFinset / #A' + 1
          let lam := step1Lambda d R P.dim
          let k' := step1K d R P.dim
          P.IsKProper (step3KOf T_ℤ lam k' P.dim) →
          LinearIndependent ℚ
            (fun j : Fin d ↦ fun i : Fin d ↦ (((T_ℤ ^ (j : ℕ)) (P.step j₀) i : ℤ) : ℚ)) →
          (h_circ - η) * (#A' : ℝ) ≤ ((Finset.sumDilate T_ℤ A').card : ℝ) := by
  classical
  have hh_ge_one : 1 ≤ h_circ := one_le_h_circ hh
  have hh_pos : 0 < h_circ := zero_lt_one.trans_le hh_ge_one
  by_cases hη_le : η ≤ h_circ
  · let S_param : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 (Nat.floor F + 1)) ×ˢ (Finset.Icc 1 n₀)
    let D₂_of : ℕ × ℕ → ℕ := fun p ↦ (coeffDenomBound (step1K d p.1 p.2) p.2).factorial
    let C_L : ℕ × ℕ → ℕ := fun p ↦
      D₂_of p * coeffNumBound (step1K d p.1 p.2) p.2 * 2 * step1Lambda d p.1 p.2
    let C_ratio : ℕ × ℕ → ℝ := fun p ↦
      (((2 * C_L p + 1) * (d * (step1K d p.1 p.2) ^ 2 + 1) : ℕ) : ℝ) ^ d
    let ε_slice : ℕ × ℕ → ℝ := fun p ↦
      η / (2 * h_circ * (C_ratio p * (2 : ℝ) ^ p.2 * F + 1))
    have hε_pos : ∀ p : ℕ × ℕ, 0 < ε_slice p := fun p ↦ by
      dsimp only [ε_slice, C_ratio]
      positivity
    let L_dense : ℕ × ℕ → ℕ := fun p ↦
      if hcomp : (intEndToReal (companionIntEnd T_ℤ)).circDilateExpansion =
          (intEndToReal T_ℤ).circDilateExpansion then
        (lemma_dense_shifted_cube hd (companionIntEnd T_ℤ) (hh.trans hcomp.symm)
          (hε_pos p) (η / 2) (half_pos hη)).choose
      else 1
    let L_min : ℕ := 1 + S_param.sup fun p ↦ max (step1MinL d p.1 p.2) (L_dense p)
    refine ⟨L_min, by omega, ?_⟩
    intro P hP hdim1 hdim_le A' hA' hAP hTAP hPcard j₀ hLmax hLmin R lam k' hKprop hIndep
    set L := P.length j₀
    have hR1 : 1 ≤ R := Nat.succ_pos _
    have hR_le : R ≤ Nat.floor F + 1 :=
      div_add_one_le_floor_add_one hA'.card_pos hPcard
    have hPR : P.toFinset.card ≤ R * A'.card :=
      le_div_add_one_mul hA'.card_pos
    have hp_mem : (R, P.dim) ∈ S_param :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hR1, hR_le⟩,
        Finset.mem_Icc.mpr ⟨hdim1, hdim_le⟩⟩
    have hsup_le : max (step1MinL d R P.dim) (L_dense (R, P.dim)) ≤ L := by
      have h1 : max (step1MinL d R P.dim) (L_dense (R, P.dim)) ≤
          S_param.sup (fun p ↦ max (step1MinL d p.1 p.2) (L_dense p)) :=
        Finset.le_sup (f := fun p ↦ max (step1MinL d p.1 p.2) (L_dense p)) hp_mem
      dsimp only [L_min] at hLmin
      omega
    have hL1 : 1 ≤ L := by dsimp only [L_min] at hLmin; omega
    have hL_step1 : step1MinL d R P.dim ≤ L := (le_max_left _ _).trans hsup_le
    have hL_dense_le : L_dense (R, P.dim) ≤ L := (le_max_right _ _).trans hsup_le
    have hlam1 : 1 ≤ lam := one_le_step1Lambda d R P.dim
    have hk'1 : 1 ≤ k' := one_le_step1K d R P.dim
    -- Step 1: Krylov dilate membership
    set w : Fin d → Fin d → ℤ := fun j ↦ (T_ℤ ^ (j : ℕ)) (P.step j₀)
    have hstep1 : ∀ (j : Fin d) (ℓ : ℕ), ℓ ≤ L →
        ((ℓ * lam : ℕ) : ℤ) • w j ∈ (P.dilate k').toFinset :=
      step1_krylov_mem_dilate T_ℤ P hP A' hA' R hR1 hPR hAP hTAP j₀ hL_step1
    have hw_mem : ∀ j : Fin d, (lam : ℤ) • w j ∈ (P.dilate k').toFinset := fun j ↦ by
      simpa [one_mul] using hstep1 j 1 hL1
    -- Step 2: Coordinate bounds
    set u : Fin d → Fin P.dim → ℤ := fun j ↦ P.coord k' ((lam : ℤ) • w j)
    have hP_2k' : P.IsKProper (2 * k') := hKprop.mono (two_mul_le_step3KOf T_ℤ lam k' P.dim)
    have hu_bound : ∀ (j : Fin d) (s : Fin P.dim),
        u j s ≠ 0 → |u j s| ≤ (k' : ℤ) ∧ L ≤ k' * P.length s := by
      intro j s hs
      have hv_mul : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L →
          (ℓ : ℤ) • ((lam : ℤ) • w j) ∈ (P.dilate k').toFinset := fun ℓ _ hℓ ↦ by
        have hm := hstep1 j ℓ hℓ
        rw [smul_smul]
        rwa [Nat.cast_mul] at hm
      exact step2_coord_bounds P hk'1 hP_2k' hL1 hLmax ((lam : ℤ) • w j) hv_mul s hs
    -- Coset partition along the Krylov coordinate subspace α
    let α : Submodule ℚ (Fin P.dim → ℚ) :=
      Submodule.span ℚ (Set.range fun j : Fin d ↦ fun s ↦ (u j s : ℚ))
    let π : (Fin d → ℤ) → ((Fin P.dim → ℚ) ⧸ α) :=
      fun a ↦ α.mkQ (fun s ↦ (P.coord 1 a s : ℚ))
    have hπ_eq_iff : ∀ a₁ a₂ : Fin d → ℤ,
        π a₁ = π a₂ ↔ (fun s ↦ ((P.coord 1 a₁ s - P.coord 1 a₂ s : ℤ) : ℚ)) ∈ α := by
      intro a₁ a₂
      change Submodule.Quotient.mk (p := α) (fun s ↦ (P.coord 1 a₁ s : ℚ)) =
          Submodule.Quotient.mk (p := α) (fun s ↦ (P.coord 1 a₂ s : ℚ)) ↔ _
      rw [Submodule.Quotient.eq]
      have hfun : (fun s ↦ (P.coord 1 a₁ s : ℚ)) - (fun s ↦ (P.coord 1 a₂ s : ℚ)) =
          fun s ↦ ((P.coord 1 a₁ s - P.coord 1 a₂ s : ℤ) : ℚ) := by
        ext s
        simp [Pi.sub_apply]
      rw [hfun]
    let cosets : Finset ((Fin P.dim → ℚ) ⧸ α) := A'.image π
    let A_c : ((Fin P.dim → ℚ) ⧸ α) → Finset (Fin d → ℤ) :=
      fun c ↦ A'.filter fun a ↦ π a = c
    -- Step 3: Pairwise disjointness of Finset.sumDilate across cosets
    have hdisj : (cosets : Set _).PairwiseDisjoint (fun c ↦ Finset.sumDilate T_ℤ (A_c c)) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨y₁, hy₁, x₁, hx₁, hzx₁⟩ := (Finset.mem_sumDilate T_ℤ (A_c c₁) z).mp hz₁
      obtain ⟨y₂, hy₂, x₂, hx₂, hzx₂⟩ := (Finset.mem_sumDilate T_ℤ (A_c c₂) z).mp hz₂
      obtain ⟨hx₁A, hx₁c⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨hy₁A, hy₁c⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨hx₂A, hx₂c⟩ := Finset.mem_filter.mp hx₂
      obtain ⟨hy₂A, hy₂c⟩ := Finset.mem_filter.mp hy₂
      have h1 : (fun s ↦ ((P.coord 1 x₁ s - P.coord 1 y₁ s : ℤ) : ℚ)) ∈ α :=
        (hπ_eq_iff x₁ y₁).mp (hx₁c.trans hy₁c.symm)
      have h2 : (fun s ↦ ((P.coord 1 x₂ s - P.coord 1 y₂ s : ℤ) : ℚ)) ∈ α :=
        (hπ_eq_iff x₂ y₂).mp (hx₂c.trans hy₂c.symm)
      have h12 : (fun s ↦ ((P.coord 1 x₁ s - P.coord 1 x₂ s : ℤ) : ℚ)) ∈ α :=
        step3_cosets_sumDilate_disjoint hd T_ℤ hdet1 P A' hAP hTAP j₀ L hLmax lam k' hKprop
          hw_mem hu_bound hx₁A hy₁A hx₂A hy₂A h1 h2 (hzx₁.trans hzx₂.symm)
      exact hne (hx₁c.symm.trans (((hπ_eq_iff x₁ x₂).mpr h12).trans hx₂c))
    have hbiUnion_sub :
        cosets.biUnion (fun c ↦ Finset.sumDilate T_ℤ (A_c c)) ⊆ Finset.sumDilate T_ℤ A' := by
      intro z hz
      obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨y, hy, x, hx, rfl⟩ := (Finset.mem_sumDilate T_ℤ (A_c c) z).mp hzc
      exact (Finset.mem_sumDilate T_ℤ A' _).mpr ⟨y, (Finset.mem_filter.mp hy).1, x,
        (Finset.mem_filter.mp hx).1, rfl⟩
    have hsum_dilate_le :
        ∑ c ∈ cosets, (Finset.sumDilate T_ℤ (A_c c)).card ≤ (Finset.sumDilate T_ℤ A').card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hbiUnion_sub
    -- Step 4a: Coset count upper bound and box side length L₀
    have hcosets_bound :
        cosets.card * (L / (d * k' ^ 2 + 1) + 1) ^ d ≤ 2 ^ P.dim * P.toFinset.card :=
      step4_card_cosets_le T_ℤ P hP A' j₀ L lam k' hlam1 hk'1 hIndep hw_mem hu_bound
    set D₂ := (coeffDenomBound k' P.dim).factorial
    set L₀ := D₂ * coeffNumBound k' P.dim * 2 * L * lam
    have hL₀_eq : L₀ = C_L (R, P.dim) * L := by
      dsimp only [L₀, D₂, C_L, D₂_of, lam, k']
      ring
    have hCL_pos : 1 ≤ C_L (R, P.dim) := by
      dsimp only [C_L, D₂_of]
      have h1 : 1 ≤ (coeffDenomBound (step1K d R P.dim) P.dim).factorial := Nat.factorial_pos _
      have h2 : 1 ≤ coeffNumBound (step1K d R P.dim) P.dim := coeffNumBound_pos hdim1
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) (by omega)) hlam1
    have hL_le_L₀ : L ≤ L₀ := by
      rw [hL₀_eq]
      exact Nat.le_mul_of_pos_left L hCL_pos
    have h2L₀_le : 2 * L₀ + 1 ≤
        ((2 * C_L (R, P.dim) + 1) * (d * k' ^ 2 + 1)) * (L / (d * k' ^ 2 + 1) + 1) := by
      have h1 : 2 * L₀ + 1 ≤ (2 * C_L (R, P.dim) + 1) * L := by
        rw [hL₀_eq]
        have hmul : (2 * C_L (R, P.dim) + 1) * L = 2 * (C_L (R, P.dim) * L) + L := by ring
        omega
      have h2 : L ≤ (d * k' ^ 2 + 1) * (L / (d * k' ^ 2 + 1) + 1) := by
        simpa [mul_comm] using le_div_add_one_mul (a := L) (b := d * k' ^ 2 + 1) (Nat.succ_pos _)
      calc
        2 * L₀ + 1 ≤ (2 * C_L (R, P.dim) + 1) * L := h1
        _ ≤ (2 * C_L (R, P.dim) + 1) * ((d * k' ^ 2 + 1) * (L / (d * k' ^ 2 + 1) + 1)) :=
            Nat.mul_le_mul_left _ h2
        _ = ((2 * C_L (R, P.dim) + 1) * (d * k' ^ 2 + 1)) * (L / (d * k' ^ 2 + 1) + 1) := by
            ring
    have hcosets_box_nat : cosets.card * (2 * L₀ + 1) ^ d ≤
        ((2 * C_L (R, P.dim) + 1) * (d * k' ^ 2 + 1)) ^ d * (2 ^ P.dim * P.toFinset.card) := by
      calc
        cosets.card * (2 * L₀ + 1) ^ d
          ≤ cosets.card *
              (((2 * C_L (R, P.dim) + 1) * (d * k' ^ 2 + 1)) * (L / (d * k' ^ 2 + 1) + 1)) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L₀_le d)
        _ = ((2 * C_L (R, P.dim) + 1) * (d * k' ^ 2 + 1)) ^ d *
              (cosets.card * (L / (d * k' ^ 2 + 1) + 1) ^ d) := by
            rw [mul_pow]; ring
        _ ≤ ((2 * C_L (R, P.dim) + 1) * (d * k' ^ 2 + 1)) ^ d * (2 ^ P.dim * P.toFinset.card) :=
            Nat.mul_le_mul_left _ hcosets_bound
    have hcosets_box :
        (cosets.card : ℝ) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d ≤
          C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F * (#A' : ℝ) := by
      have hcast :
          (cosets.card : ℝ) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d ≤
            C_ratio (R, P.dim) * ((2 : ℝ) ^ P.dim * (#P.toFinset : ℝ)) := by
        simpa [C_ratio, k'] using
          (Nat.cast_le (α := ℝ).mpr hcosets_box_nat)
      calc
        (cosets.card : ℝ) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d
          ≤ C_ratio (R, P.dim) * ((2 : ℝ) ^ P.dim * (#P.toFinset : ℝ)) := hcast
        _ ≤ C_ratio (R, P.dim) * ((2 : ℝ) ^ P.dim * (F * (#A' : ℝ))) := by
            have hnn : 0 ≤ C_ratio (R, P.dim) := by dsimp only [C_ratio]; positivity
            have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ P.dim := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPcard h2nn) hnn
        _ = C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F * (#A' : ℝ) := by ring
    -- Step 4b: Companion embedding and dense shifted-cube bound
    obtain ⟨hcomp, hEmbed⟩ :=
      step4_companion_embedding T_ℤ P A' hAP j₀ L lam k' hLmax hIndep hw_mem hu_bound
    have hL_dense_spec :=
      (lemma_dense_shifted_cube hd (companionIntEnd T_ℤ) (hh.trans hcomp.symm)
        (hε_pos (R, P.dim)) (η / 2) (half_pos hη)).choose_spec
    have hL_dense_L₀ :
        (lemma_dense_shifted_cube hd (companionIntEnd T_ℤ) (hh.trans hcomp.symm)
          (hε_pos (R, P.dim)) (η / 2) (half_pos hη)).choose ≤ L₀ := by
      have hEq : L_dense (R, P.dim) =
          (lemma_dense_shifted_cube hd (companionIntEnd T_ℤ) (hh.trans hcomp.symm)
            (hε_pos (R, P.dim)) (η / 2) (half_pos hη)).choose := by
        dsimp only [L_dense]
        split_ifs
        rfl
      exact hEq ▸ (hL_dense_le.trans hL_le_L₀)
    let isDense : ((Fin P.dim → ℚ) ⧸ α) → Prop :=
      fun c ↦ ε_slice (R, P.dim) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d ≤ ((A_c c).card : ℝ)
    let dense := cosets.filter isDense
    let sparse := cosets.filter fun c ↦ ¬ isDense c
    have hsparse_sum :
        ∑ c ∈ sparse, ((A_c c).card : ℝ) ≤ (η / (2 * h_circ)) * (#A' : ℝ) := by
      have hterm : ∀ c ∈ sparse,
          ((A_c c).card : ℝ) ≤ ε_slice (R, P.dim) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d := by
        intro c hc
        exact le_of_not_ge (Finset.mem_filter.mp hc).2
      have hcard_le : (sparse.card : ℝ) ≤ (cosets.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hM_nn : 0 ≤ C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F := by
        dsimp only [C_ratio]; positivity
      have hfrac_le :
          C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F /
            (C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      calc
        ∑ c ∈ sparse, ((A_c c).card : ℝ)
          ≤ ∑ _c ∈ sparse, (ε_slice (R, P.dim) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d) :=
            Finset.sum_le_sum hterm
        _ = (sparse.card : ℝ) * (ε_slice (R, P.dim) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (cosets.card : ℝ) * (ε_slice (R, P.dim) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d) := by
            refine mul_le_mul_of_nonneg_right hcard_le ?_
            exact mul_nonneg (hε_pos (R, P.dim)).le (by positivity)
        _ = ε_slice (R, P.dim) * ((cosets.card : ℝ) * ((2 * L₀ + 1 : ℕ) : ℝ) ^ d) := by ring
        _ ≤ ε_slice (R, P.dim) * (C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F * (#A' : ℝ)) :=
            mul_le_mul_of_nonneg_left hcosets_box (hε_pos (R, P.dim)).le
        _ = (η / (2 * h_circ)) *
              (C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F /
                (C_ratio (R, P.dim) * (2 : ℝ) ^ P.dim * F + 1)) * (#A' : ℝ) := by
            dsimp only [ε_slice]
            field_simp
        _ ≤ (η / (2 * h_circ)) * 1 * (#A' : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left hfrac_le (by positivity)
        _ = (η / (2 * h_circ)) * (#A' : ℝ) := by ring
    have hsplit_card :
        ∑ c ∈ dense, ((A_c c).card : ℝ) + ∑ c ∈ sparse, ((A_c c).card : ℝ) = (#A' : ℝ) := by
      have hnat : ∑ c ∈ dense, (A_c c).card + ∑ c ∈ sparse, (A_c c).card = #A' := by
        rw [Finset.sum_filter_add_sum_filter_not]
        exact card_eq_sum_card_fiber A' π
      exact_mod_cast hnat
    have hdense_sum : (1 - η / (2 * h_circ)) * (#A' : ℝ) ≤ ∑ c ∈ dense, ((A_c c).card : ℝ) := by
      linarith
    have hdense_lower : ∀ c ∈ dense,
        (h_circ - η / 2) * ((A_c c).card : ℝ) ≤ ((Finset.sumDilate T_ℤ (A_c c)).card : ℝ) := by
      intro c hc
      have hc_dense : isDense c := (Finset.mem_filter.mp hc).2
      have hAc_sub : A_c c ⊆ A' := Finset.filter_subset _ _
      have hAc_coset : ∀ a₁ ∈ A_c c, ∀ a₂ ∈ A_c c,
          (fun s ↦ ((P.coord 1 a₁ s - P.coord 1 a₂ s : ℤ) : ℚ)) ∈ α := fun a₁ ha₁ a₂ ha₂ ↦
        (hπ_eq_iff a₁ a₂).mp
          ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm)
      obtain ⟨B_c, hBc_card, hBc_bound, hBc_sum⟩ := hEmbed (A_c c) hAc_sub hAc_coset
      have hres := hL_dense_spec L₀ hL_dense_L₀ B_c hBc_bound (by rwa [hBc_card])
      rwa [hBc_card, hBc_sum] at hres
    have htotal :
        (h_circ - η / 2) * ∑ c ∈ dense, ((A_c c).card : ℝ) ≤
          ((Finset.sumDilate T_ℤ A').card : ℝ) := by
      calc
        (h_circ - η / 2) * ∑ c ∈ dense, ((A_c c).card : ℝ)
          = ∑ c ∈ dense, (h_circ - η / 2) * ((A_c c).card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ c ∈ dense, ((Finset.sumDilate T_ℤ (A_c c)).card : ℝ) := Finset.sum_le_sum hdense_lower
        _ ≤ ∑ c ∈ cosets, ((Finset.sumDilate T_ℤ (A_c c)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ ((Finset.sumDilate T_ℤ A').card : ℝ) := by exact_mod_cast hsum_dilate_le
    calc
      (h_circ - η) * (#A' : ℝ)
        ≤ ((h_circ - η / 2) * (1 - η / (2 * h_circ))) * (#A' : ℝ) :=
          mul_le_mul_of_nonneg_right (linear_combination_bound_algebra hh_pos) (Nat.cast_nonneg _)
      _ = (h_circ - η / 2) * ((1 - η / (2 * h_circ)) * (#A' : ℝ)) := by ring
      _ ≤ (h_circ - η / 2) * ∑ c ∈ dense, ((A_c c).card : ℝ) :=
          mul_le_mul_of_nonneg_left hdense_sum (by linarith)
      _ ≤ ((Finset.sumDilate T_ℤ A').card : ℝ) := htotal
  · refine ⟨1, le_rfl, ?_⟩
    intro P _ _ _ A' _ _ _ _ j₀ _ _ _ _ _ _ _
    have hneg : h_circ - η ≤ 0 := by linarith
    have hmul_le : (h_circ - η) * (#A' : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _)
    exact hmul_le.trans (Nat.cast_nonneg _)

end Papers.arxiv_2311_09399
