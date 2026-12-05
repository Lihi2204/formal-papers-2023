/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.MultiBreatherAlgebra
public import Papers.arxiv_2312_10268.MatsunoMultiPeriodic

/-!
# Degeneration Limit from Multi-Periodic Matsuno Matrices to Multi-Breathers

This module formalizes the power-series expansions of Matsuno's interaction factors $\exp(A_{jm})$
and $\exp(A_{0j})$ together with the entrywise and determinant degeneration limit
$k_j(\psi) = c_j \tanh \psi \to 0^+$ with $x_j \mapsto x_j - \pi / k_j$ sending Matsuno's
multi-periodic matrices `matsunoPeriodicMatF`, `matsunoPeriodicMatF'` to the unscaled multi-breather
matrices `multiBreatherUnscaledMatMC`, `multiBreatherUnscaledMatM'C`, from Section 4 of Jinbing
Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the
traveling periodic background* (`arXiv:2312.10268v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10268.tendsto_matsunoInteractionExp_one`,
  `Papers.arxiv_2312_10268.tendsto_matsunoInteractionExp_tanh_slope`,
  `Papers.arxiv_2312_10268.tendsto_matsunoInteractionExp_tanh_order4`,
  `Papers.arxiv_2312_10268.tendsto_matsunoInteractionExp_zero_soliton_slope`,
  `Papers.arxiv_2312_10268.tendsto_matsunoInteractionExp_zero_soliton`: asymptotic expansions
  (lines 492–499).
- `Papers.arxiv_2312_10268.matsunoDegenK`,
  `Papers.arxiv_2312_10268.matsunoDegenPhi`,
  `Papers.arxiv_2312_10268.matsunoDegenX`: degeneration parameter paths.
- `Papers.arxiv_2312_10268.tendsto_matsunoPeriodicMatF`,
  `Papers.arxiv_2312_10268.tendsto_matsunoPeriodicMatF'`,
  `Papers.arxiv_2312_10268.tendsto_det_matsunoPeriodicMatF`,
  `Papers.arxiv_2312_10268.tendsto_det_matsunoPeriodicMatF'`: entrywise and determinant
  convergence as $\psi \to 0^+$.

## Source correspondence

- `BObreathersRev.tex`, lines 482–499 (Section 4, interaction
  factor asymptotics and multi-periodic to multi-breather degeneration limit).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

private theorem continuous_tanh_real : Continuous Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'

private theorem hasDerivAt_tanh_zero : HasDerivAt Real.tanh 1 0 := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne' using 1
  simp

private theorem tendsto_tanh_div_zero :
    Tendsto (fun ψ : ℝ ↦ Real.tanh ψ / ψ) (𝓝[≠] 0) (𝓝 1) := by
  simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_tanh_zero.tendsto_slope_zero

/-- Soliton-soliton interaction limit $\exp(A_{jm}) \to 1$ as $(k_j, k_m) \to (0, 0)$ for
$c_j \neq c_m$. -/
theorem tendsto_matsunoInteractionExp_one {c_j c_m : ℝ} (hc : c_j ≠ c_m) :
    Tendsto (fun p : ℝ × ℝ ↦ matsunoInteractionExp c_j c_m p.1 p.2) (𝓝 (0, 0)) (𝓝 1) := by
  have hden0 : (c_j - c_m) ^ 2 - ((0 : ℝ) + 0) ^ 2 ≠ 0 := by simp [sub_ne_zero.mpr hc]
  have hrew : (fun p : ℝ × ℝ ↦ matsunoInteractionExp c_j c_m p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((c_j - c_m) ^ 2 - (p.1 - p.2) ^ 2) /
        ((c_j - c_m) ^ 2 - (p.1 + p.2) ^ 2) :=
    funext fun p ↦ matsunoInteractionExp_def c_j c_m p.1 p.2
  rw [hrew]
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ ↦ ((c_j - c_m) ^ 2 - (p.1 - p.2) ^ 2) /
        ((c_j - c_m) ^ 2 - (p.1 + p.2) ^ 2)) (0, 0) :=
    ContinuousAt.div
      (continuousAt_const.sub ((continuous_fst.sub continuous_snd).continuousAt.pow 2))
      (continuousAt_const.sub ((continuous_fst.add continuous_snd).continuousAt.pow 2))
      hden0
  convert hcont.tendsto using 1
  simp [div_self (pow_ne_zero 2 (sub_ne_zero.mpr hc))]

/-- Soliton-soliton quadratic interaction slope along $k_i(\psi) = c_i \tanh \psi$ as
$\psi \to 0^+$ for $c_1 \neq c_2$. -/
theorem tendsto_matsunoInteractionExp_tanh_slope {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    Tendsto
      (fun ψ : ℝ ↦
        (matsunoInteractionExp c₁ c₂ (c₁ * Real.tanh ψ) (c₂ * Real.tanh ψ) - 1) / ψ ^ 2)
      (𝓝[>] 0) (𝓝 (4 * c₁ * c₂ / (c₁ - c₂) ^ 2)) := by
  have hc_ne : (c₁ - c₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
  have hcont_den : ContinuousAt
      (fun ψ : ℝ ↦ (c₁ - c₂) ^ 2 - (c₁ * Real.tanh ψ + c₂ * Real.tanh ψ) ^ 2) 0 :=
    ContinuousAt.sub continuousAt_const
      (((continuousAt_const.mul continuous_tanh_real.continuousAt).add
        (continuousAt_const.mul continuous_tanh_real.continuousAt)).pow 2)
  have hopen : ∀ᶠ ψ : ℝ in 𝓝[>] 0,
      (c₁ - c₂) ^ 2 - (c₁ * Real.tanh ψ + c₂ * Real.tanh ψ) ^ 2 ≠ 0 :=
    (hcont_den.tendsto.eventually_ne (by simpa using hc_ne)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
  have heq : ∀ᶠ ψ : ℝ in 𝓝[>] 0,
      (matsunoInteractionExp c₁ c₂ (c₁ * Real.tanh ψ) (c₂ * Real.tanh ψ) - 1) / ψ ^ 2 =
        4 * c₁ * c₂ * (Real.tanh ψ / ψ) ^ 2 /
          ((c₁ - c₂) ^ 2 - (c₁ * Real.tanh ψ + c₂ * Real.tanh ψ) ^ 2) := by
    filter_upwards [hopen, self_mem_nhdsWithin] with ψ hden (hψ : 0 < ψ)
    rw [matsunoInteractionExp_sub_one hden]; field_simp [hden, hψ.ne']
  rw [tendsto_congr' heq]
  have hth : Tendsto (fun ψ : ℝ ↦ Real.tanh ψ / ψ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_tanh_div_zero.mono_left (nhdsWithin_mono 0 fun _ (hy : 0 < _) ↦ hy.ne')
  convert (tendsto_const_nhds.mul (hth.pow 2)).div
    (hcont_den.tendsto.mono_left nhdsWithin_le_nhds) (by simpa using hc_ne) using 2
  simp

/-- Soliton-soliton fourth-order remainder along $k_i(\psi) = c_i \tanh \psi$ as $\psi \to 0^+$. -/
theorem tendsto_matsunoInteractionExp_tanh_order4 {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    Tendsto
      (fun ψ : ℝ ↦
        (matsunoInteractionExp c₁ c₂ (c₁ * Real.tanh ψ) (c₂ * Real.tanh ψ) -
          (1 + 4 * (c₁ * Real.tanh ψ) * (c₂ * Real.tanh ψ) / (c₁ - c₂) ^ 2)) / ψ ^ 4)
      (𝓝[>] 0) (𝓝 (4 * c₁ * c₂ * (c₁ + c₂) ^ 2 / (c₁ - c₂) ^ 4)) := by
  have hc_ne : (c₁ - c₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
  have hcont_den : ContinuousAt
      (fun ψ : ℝ ↦ (c₁ - c₂) ^ 2 - (c₁ * Real.tanh ψ + c₂ * Real.tanh ψ) ^ 2) 0 :=
    ContinuousAt.sub continuousAt_const
      (((continuousAt_const.mul continuous_tanh_real.continuousAt).add
        (continuousAt_const.mul continuous_tanh_real.continuousAt)).pow 2)
  have hopen : ∀ᶠ ψ : ℝ in 𝓝[>] 0,
      (c₁ - c₂) ^ 2 - (c₁ * Real.tanh ψ + c₂ * Real.tanh ψ) ^ 2 ≠ 0 :=
    (hcont_den.tendsto.eventually_ne (by simpa using hc_ne)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
  have heq : ∀ᶠ ψ : ℝ in 𝓝[>] 0,
      (matsunoInteractionExp c₁ c₂ (c₁ * Real.tanh ψ) (c₂ * Real.tanh ψ) -
        (1 + 4 * (c₁ * Real.tanh ψ) * (c₂ * Real.tanh ψ) / (c₁ - c₂) ^ 2)) / ψ ^ 4 =
        4 * c₁ * c₂ * (c₁ + c₂) ^ 2 * (Real.tanh ψ / ψ) ^ 4 /
          (((c₁ - c₂) ^ 2 - (c₁ * Real.tanh ψ + c₂ * Real.tanh ψ) ^ 2) * (c₁ - c₂) ^ 2) := by
    filter_upwards [hopen, self_mem_nhdsWithin] with ψ hden (hψ : 0 < ψ)
    have h1 := matsunoInteractionExp_sub_one hden
    set th := Real.tanh ψ
    have hrew : matsunoInteractionExp c₁ c₂ (c₁ * th) (c₂ * th) -
        (1 + 4 * (c₁ * th) * (c₂ * th) / (c₁ - c₂) ^ 2) =
        (matsunoInteractionExp c₁ c₂ (c₁ * th) (c₂ * th) - 1) -
          4 * (c₁ * th) * (c₂ * th) / (c₁ - c₂) ^ 2 := by ring
    have halg : 4 * (c₁ * th) * (c₂ * th) / ((c₁ - c₂) ^ 2 - (c₁ * th + c₂ * th) ^ 2) -
        4 * (c₁ * th) * (c₂ * th) / (c₁ - c₂) ^ 2 =
        4 * c₁ * c₂ * (c₁ + c₂) ^ 2 * th ^ 4 /
          (((c₁ - c₂) ^ 2 - (c₁ * th + c₂ * th) ^ 2) * (c₁ - c₂) ^ 2) := by
      rw [div_sub_div _ _ hden hc_ne]; congr 1; ring
    rw [hrew, h1, halg]
    field_simp [hden, hc_ne, hψ.ne']
  rw [tendsto_congr' heq]
  have hth : Tendsto (fun ψ : ℝ ↦ Real.tanh ψ / ψ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_tanh_div_zero.mono_left (nhdsWithin_mono 0 fun _ (hy : 0 < _) ↦ hy.ne')
  have hnum : Tendsto (fun ψ : ℝ ↦ 4 * c₁ * c₂ * (c₁ + c₂) ^ 2 * (Real.tanh ψ / ψ) ^ 4)
      (𝓝[>] 0) (𝓝 (4 * c₁ * c₂ * (c₁ + c₂) ^ 2 * 1 ^ 4)) :=
    tendsto_const_nhds.mul (hth.pow 4)
  have hden : Tendsto
      (fun ψ : ℝ ↦ ((c₁ - c₂) ^ 2 - (c₁ * Real.tanh ψ + c₂ * Real.tanh ψ) ^ 2) *
        (c₁ - c₂) ^ 2)
      (𝓝[>] 0) (𝓝 (((c₁ - c₂) ^ 2 - (c₁ * Real.tanh 0 + c₂ * Real.tanh 0) ^ 2) *
        (c₁ - c₂) ^ 2)) :=
    (hcont_den.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  convert hnum.div hden (by simpa using mul_ne_zero hc_ne hc_ne) using 2
  simp; ring

/-- First-order background-soliton interaction slope as $k_j \to 0$. -/
theorem tendsto_matsunoInteractionExp_zero_soliton_slope {c₀ c_j k : ℝ}
    (hgap : (c₀ - c_j) ^ 2 - k ^ 2 ≠ 0) :
    Tendsto
      (fun k_j : ℝ ↦ (matsunoInteractionExp c₀ c_j k k_j - 1) / k_j)
      (𝓝[≠] 0) (𝓝 (4 * k / ((c₀ - c_j) ^ 2 - k ^ 2))) := by
  have hopen : IsOpen {k_j : ℝ | (c₀ - c_j) ^ 2 - (k + k_j) ^ 2 ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have heq : ∀ᶠ k_j : ℝ in 𝓝[≠] 0,
      (matsunoInteractionExp c₀ c_j k k_j - 1) / k_j =
        4 * k / ((c₀ - c_j) ^ 2 - (k + k_j) ^ 2) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using hgap)),
      self_mem_nhdsWithin] with k_j hden (hk_ne : k_j ≠ 0)
    rw [matsunoInteractionExp_sub_one hden]; field_simp [hden, hk_ne]
  rw [tendsto_congr' heq]
  have hcont : ContinuousAt (fun k_j : ℝ ↦ 4 * k / ((c₀ - c_j) ^ 2 - (k + k_j) ^ 2)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by simpa using hgap)
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; simp

/-- Second-order background-soliton interaction expansion as $k_j \to 0$. -/
theorem tendsto_matsunoInteractionExp_zero_soliton {c₀ c_j k : ℝ}
    (hgap : (c₀ - c_j) ^ 2 - k ^ 2 ≠ 0) :
    Tendsto
      (fun k_j : ℝ ↦
        (matsunoInteractionExp c₀ c_j k k_j -
          (1 + 4 * k * k_j / ((c₀ - c_j) ^ 2 - k ^ 2))) / k_j ^ 2)
      (𝓝[≠] 0) (𝓝 (8 * k ^ 2 / ((c₀ - c_j) ^ 2 - k ^ 2) ^ 2)) := by
  let D : ℝ := (c₀ - c_j) ^ 2 - k ^ 2
  have hopen : IsOpen {k_j : ℝ | (c₀ - c_j) ^ 2 - (k + k_j) ^ 2 ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have heq : ∀ᶠ k_j : ℝ in 𝓝[≠] 0,
      (matsunoInteractionExp c₀ c_j k k_j - (1 + 4 * k * k_j / D)) / k_j ^ 2 =
        4 * k * (2 * k + k_j) / (((c₀ - c_j) ^ 2 - (k + k_j) ^ 2) * D) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using hgap)),
      self_mem_nhdsWithin] with k_j hden (hk_ne : k_j ≠ 0)
    have h1 := matsunoInteractionExp_sub_one (c_j := c₀) (c_m := c_j) (k_j := k) (k_m := k_j) hden
    have hrew : matsunoInteractionExp c₀ c_j k k_j - (1 + 4 * k * k_j / D) =
        (matsunoInteractionExp c₀ c_j k k_j - 1) - 4 * k * k_j / D := by ring
    rw [hrew, h1]; dsimp only [D] at hgap ⊢; field_simp [hden, hgap, hk_ne]; ring
  rw [tendsto_congr' heq]
  have hcont : ContinuousAt
      (fun k_j : ℝ ↦ 4 * k * (2 * k + k_j) / (((c₀ - c_j) ^ 2 - (k + k_j) ^ 2) * D)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (by simpa using hgap) hgap)
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
  dsimp only [D]; field_simp [hgap]; ring

/-- Degeneration parameter vector $k_a(\psi)$: $k_0 = k$ and $k_{j+1}(\psi) = c_j \tanh \psi$. -/
@[expose] noncomputable def matsunoDegenK {N : ℕ} (k : ℝ) (c : Fin N → ℝ) (ψ : ℝ) :
    Fin (N + 1) → ℝ := Fin.cases k (fun j ↦ c j * Real.tanh ψ)

/-- Degeneration phase parameter vector $\phi_a(\psi)$: $\phi_0 = \phi$ and $\phi_{j+1} = \psi$. -/
@[expose] noncomputable def matsunoDegenPhi (N : ℕ) (φ ψ : ℝ) : Fin (N + 1) → ℝ :=
  Fin.cases φ (fun _ ↦ ψ)

/-- Degeneration spatial phase vector $x_a(\psi)$: $x_0 = \xi_0$ and
$x_{j+1}(\psi) = x_{0,j} - \pi / (c_j \tanh \psi)$. -/
@[expose] noncomputable def matsunoDegenX {N : ℕ} (ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (ψ : ℝ) :
    Fin (N + 1) → ℝ := Fin.cases ξ₀ (fun j ↦ x₀ j - Real.pi / (c j * Real.tanh ψ))

private theorem hasDerivAt_finset_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → 𝕜 → ℂ} {f' : ι → ℂ} {x₀ : 𝕜}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x₀) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x₀) * f' i) x₀ := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const x₀ (1 : ℂ)
  | cons a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x * ∏ i ∈ s, f i x := funext fun _ ↦ Finset.prod_cons ha
    rw [hfun]
    have hd := (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    refine hd.congr_deriv ?_
    have herase_a : (Finset.cons a s ha).erase a = s := by ext x; simp [ha]
    rw [Finset.sum_cons ha, herase_a, Finset.mul_sum]
    have htail : ∑ i ∈ s, f a x₀ * ((∏ j ∈ s.erase i, f j x₀) * f' i) =
        ∑ i ∈ s, (∏ j ∈ (Finset.cons a s ha).erase i, f j x₀) * f' i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      have herase : (Finset.cons a s ha).erase i =
          Finset.cons a (s.erase i) (fun h ↦ ha (Finset.mem_of_mem_erase h)) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_cons]
        constructor
        · rintro ⟨hx, rfl | hx'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hx'⟩
        · rintro (rfl | ⟨hx, hx'⟩)
          · exact ⟨hia.symm, Or.inl rfl⟩
          · exact ⟨hx, Or.inr hx'⟩
      rw [herase, Finset.prod_cons, mul_assoc]
    rw [htail]; ring

private theorem tendsto_matsunoPeriodicMat_param {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ)
    {c : Fin N → ℝ} (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    (s : ℝ) (x t : ℝ) (a b : Fin (N + 1)) :
    Tendsto
      (fun ψ : ℝ ↦
        let k_v := matsunoDegenK k c ψ
        let φ_v := matsunoDegenPhi N φ ψ
        let x_v := matsunoDegenX ξ₀ c x₀ ψ
        let c_v : Fin (N + 1) → ℝ := fun r ↦ c0 (k_v r) (φ_v r)
        (if a = b then
          (1 / (k_v a : ℂ)) *
            Complex.exp (I * (k_v a : ℂ) * (twCoord (c_v a) (x_v a) x t : ℂ) +
              ((s * φ_v a : ℝ) : ℂ)) *
            ∏ l ∈ Finset.univ.erase a,
              (Real.sqrt (matsunoInteractionExp (c_v a) (c_v l) (k_v a) (k_v l)) : ℂ)
        else 0) + (2 / (k_v a + k_v b + c_v a - c_v b) : ℝ))
      (𝓝[>] 0)
      (𝓝 (multiBreatherUnscaledParamC k φ ξ₀ c x₀ s (x : ℂ) t a b)) := by
  let F : Fin (N + 1) → Fin (N + 1) → ℝ → ℂ := fun a' b' ψ ↦
    let k_v := matsunoDegenK k c ψ
    let φ_v := matsunoDegenPhi N φ ψ
    let x_v := matsunoDegenX ξ₀ c x₀ ψ
    let c_v : Fin (N + 1) → ℝ := fun r ↦ c0 (k_v r) (φ_v r)
    (if a' = b' then
      (1 / (k_v a' : ℂ)) *
        Complex.exp (I * (k_v a' : ℂ) * (twCoord (c_v a') (x_v a') x t : ℂ) +
          ((s * φ_v a' : ℝ) : ℂ)) *
        ∏ l ∈ Finset.univ.erase a',
          (Real.sqrt (matsunoInteractionExp (c_v a') (c_v l) (k_v a') (k_v l)) : ℂ)
    else 0) + (2 / (k_v a' + k_v b' + c_v a' - c_v b') : ℝ)
  change Tendsto (F a b) (𝓝[>] 0) _
  have hc_eq : ∀ {ψ : ℝ}, 0 < ψ →
      ∀ r, c0 (matsunoDegenK k c ψ r) (matsunoDegenPhi N φ ψ r) = Fin.cases (c0 k φ) c r := by
    intro ψ hψ r; refine Fin.cases rfl (fun j ↦ ?_) r
    simp [matsunoDegenK, matsunoDegenPhi, c0_tanh_eq hψ]
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · have heq : ∀ᶠ ψ : ℝ in 𝓝[>] 0, F 0 0 ψ =
          (1 / (k : ℂ)) *
            Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (s * φ : ℂ)) *
            (∏ m : Fin N, (Real.sqrt (matsunoInteractionExp (c0 k φ) (c m)
              k (c m * Real.tanh ψ)) : ℂ)) + (1 / (k : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
        dsimp only [F]
        have h2 : (2 / (k + k + c0 k φ - c0 k φ) : ℝ) = 1 / k := by
          field_simp [hk.ne']; ring
        have hprod : (∏ l ∈ Finset.univ.erase (0 : Fin (N + 1)),
            (Real.sqrt (matsunoInteractionExp (c0 k φ)
              (c0 (Fin.cases k (fun j ↦ c j * Real.tanh ψ) l)
                (Fin.cases φ (fun _ ↦ ψ) l))
              k (Fin.cases k (fun j ↦ c j * Real.tanh ψ) l)) : ℂ)) =
            ∏ m : Fin N, (Real.sqrt (matsunoInteractionExp (c0 k φ) (c m)
              k (c m * Real.tanh ψ)) : ℂ) := by
          have herase0 : Finset.univ.erase (0 : Fin (N + 1)) =
              Finset.univ.map (Fin.succEmb N) := by
            ext l; refine Fin.cases ?_ ?_ l <;> simp
          rw [herase0, Finset.prod_map]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          have hcm := hc_eq hψ m.succ
          simp only [matsunoDegenK, matsunoDegenPhi, Fin.cases_succ] at hcm
          dsimp only [Fin.succEmb, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]
          simp only [Fin.cases_succ, hcm]
        simp only [↓reduceIte, matsunoDegenK, matsunoDegenPhi, matsunoDegenX, Fin.cases_zero]
        rw [hprod, h2]; push_cast; rfl
      rw [tendsto_congr' heq]
      have hprod : Tendsto (fun ψ : ℝ ↦ ∏ m : Fin N,
          (Real.sqrt (matsunoInteractionExp (c0 k φ) (c m)
            k (c m * Real.tanh ψ)) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
        have h1 : (1 : ℂ) = ∏ _m : Fin N, (1 : ℂ) := by simp
        rw [h1]
        refine tendsto_finsetProd Finset.univ fun m _ ↦ ?_
        have hden0 : (c0 k φ - c m) ^ 2 - (k + c m * Real.tanh 0) ^ 2 ≠ 0 := by
          simpa [Real.tanh_zero] using (gap_sq_pos hk hc_gap m).ne'
        have hrew : (fun ψ : ℝ ↦ (Real.sqrt (matsunoInteractionExp (c0 k φ) (c m)
            k (c m * Real.tanh ψ)) : ℂ)) =
            fun ψ : ℝ ↦ (Real.sqrt (((c0 k φ - c m) ^ 2 - (k - c m * Real.tanh ψ) ^ 2) /
              ((c0 k φ - c m) ^ 2 - (k + c m * Real.tanh ψ) ^ 2)) : ℂ) :=
          funext fun ψ ↦ by rw [matsunoInteractionExp_def]
        rw [hrew]
        have hth : ContinuousAt Real.tanh 0 := continuous_tanh_real.continuousAt
        have hc1 : ContinuousAt (fun ψ : ℝ ↦
            ((c0 k φ - c m) ^ 2 - (k - c m * Real.tanh ψ) ^ 2) /
              ((c0 k φ - c m) ^ 2 - (k + c m * Real.tanh ψ) ^ 2)) 0 :=
          ContinuousAt.div
            (continuousAt_const.sub ((continuousAt_const.sub (continuousAt_const.mul hth)).pow 2))
            (continuousAt_const.sub ((continuousAt_const.add (continuousAt_const.mul hth)).pow 2))
            hden0
        have hc2 := Complex.continuous_ofReal.continuousAt.comp
          (Real.continuous_sqrt.continuousAt.comp hc1)
        have ht := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        dsimp only [Function.comp_def] at ht
        simpa [Real.tanh_zero, div_self (gap_sq_pos hk hc_gap m).ne'] using ht
      convert (tendsto_const_nhds.mul hprod).add tendsto_const_nhds using 1
      simp only [multiBreatherUnscaledParamC_def, Matrix.of_apply, Fin.cases_zero, twCoordC_ofReal]
      ring
    · intro m
      have heq : ∀ᶠ ψ : ℝ in 𝓝[>] 0, F 0 m.succ ψ =
          ((2 / (k + c m * Real.tanh ψ + c0 k φ - c m) : ℝ) : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
        dsimp only [F]
        have h0 : c0 (matsunoDegenK k c ψ 0) (matsunoDegenPhi N φ ψ 0) = c0 k φ :=
          hc_eq hψ 0
        have hm : c0 (matsunoDegenK k c ψ m.succ) (matsunoDegenPhi N φ ψ m.succ) = c m :=
          hc_eq hψ m.succ
        split_ifs with h0m
        · exact absurd h0m (Fin.succ_ne_zero m).symm
        · rw [zero_add, h0, hm]; simp [matsunoDegenK]
      rw [tendsto_congr' heq]
      have hth : ContinuousAt Real.tanh 0 := continuous_tanh_real.continuousAt
      have hcont : ContinuousAt
          (fun ψ : ℝ ↦ ((2 / (k + c m * Real.tanh ψ + c0 k φ - c m) : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div continuousAt_const
            (((continuousAt_const.add (continuousAt_const.mul hth)).add
              continuousAt_const).sub continuousAt_const)
            (by simpa [Real.tanh_zero] using k_add_c0_sub_ne_zero hk hc_gap m))
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
      simp only [Real.tanh_zero, mul_zero, add_zero, multiBreatherUnscaledParamC_def,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  · intro j; refine Fin.cases ?_ ?_ b
    · have heq : ∀ᶠ ψ : ℝ in 𝓝[>] 0, F j.succ 0 ψ =
          ((2 / (c j * Real.tanh ψ + k + c j - c0 k φ) : ℝ) : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
        dsimp only [F]
        have h0 : c0 (matsunoDegenK k c ψ 0) (matsunoDegenPhi N φ ψ 0) = c0 k φ :=
          hc_eq hψ 0
        have hj : c0 (matsunoDegenK k c ψ j.succ) (matsunoDegenPhi N φ ψ j.succ) = c j :=
          hc_eq hψ j.succ
        split_ifs with hj0
        · exact absurd hj0 (Fin.succ_ne_zero j)
        · rw [zero_add, h0, hj]; simp [matsunoDegenK]
      rw [tendsto_congr' heq]
      have hth : ContinuousAt Real.tanh 0 := continuous_tanh_real.continuousAt
      have hcont : ContinuousAt
          (fun ψ : ℝ ↦ ((2 / (c j * Real.tanh ψ + k + c j - c0 k φ) : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div continuousAt_const
            ((((continuousAt_const.mul hth).add continuousAt_const).add
              continuousAt_const).sub continuousAt_const)
            (by simpa [Real.tanh_zero] using k_add_c_sub_c0_ne_zero hk hc_gap j))
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
      simp only [Real.tanh_zero, mul_zero, zero_add, multiBreatherUnscaledParamC_def,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    · intro m
      by_cases hjm : j = m
      · subst hjm
        let η : ℝ := twCoord (c j) (x₀ j) x t
        let D₀ : ℝ := (c0 k φ - c j) ^ 2 - k ^ 2
        have hD₀_pos : 0 < D₀ := gap_sq_pos hk hc_gap j
        have hcj_pos : 0 < c j := hc_pos j
        let E : ℝ → ℂ := fun ψ ↦
          Complex.exp (I * ((c j : ℂ) * (Real.tanh ψ : ℂ)) * (η : ℂ) + ((s * ψ : ℝ) : ℂ))
        let g₀ : ℝ → ℝ := fun ψ ↦
          Real.sqrt (matsunoInteractionExp (c j) (c0 k φ) (c j * Real.tanh ψ) k)
        let gm : Fin N → ℝ → ℝ := fun r ψ ↦
          Real.sqrt (matsunoInteractionExp (c j) (c r)
            (c j * Real.tanh ψ) (c r * Real.tanh ψ))
        let Φ : ℝ → ℂ := fun ψ ↦
          1 - E ψ * ((g₀ ψ : ℂ) * ∏ r ∈ Finset.univ.erase j, (gm r ψ : ℂ))
        have heq : ∀ᶠ ψ : ℝ in 𝓝[>] 0, F j.succ j.succ ψ =
            Φ ψ / ((c j * Real.tanh ψ : ℝ) : ℂ) := by
          filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
          dsimp only [F]
          simp only [↓reduceIte, matsunoDegenK, matsunoDegenPhi, matsunoDegenX, Fin.cases_succ]
          have hth_pos : 0 < Real.tanh ψ := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_pos (Real.sinh_pos_iff.mpr hψ) (Real.cosh_pos ψ)
          have hkj_ne : c j * Real.tanh ψ ≠ 0 := (mul_pos hcj_pos hth_pos).ne'
          have hkjC_ne : ((c j * Real.tanh ψ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkj_ne
          have hc0r : ∀ r : Fin N, c0 (c r * Real.tanh ψ) ψ = c r := fun _ ↦ c0_tanh_eq hψ
          have hphase : I * ((c j * Real.tanh ψ : ℝ) : ℂ) *
              (twCoord (c j) (x₀ j - Real.pi / (c j * Real.tanh ψ)) x t : ℂ) +
              ((s * ψ : ℝ) : ℂ) =
              (I * ((c j : ℂ) * (Real.tanh ψ : ℂ)) * (η : ℂ) + ((s * ψ : ℝ) : ℂ)) +
                (Real.pi : ℂ) * I := by
            dsimp only [η]; rw [twCoord_def, twCoord_def]
            have hmul : (c j * Real.tanh ψ) * (Real.pi / (c j * Real.tanh ψ)) = Real.pi :=
              mul_div_cancel₀ _ hkj_ne
            have hC := congrArg Complex.ofReal
              (show (c j * Real.tanh ψ) *
                  (x - c j * t - (x₀ j - Real.pi / (c j * Real.tanh ψ))) =
                  (c j * Real.tanh ψ) * (x - c j * t - x₀ j) + Real.pi by
                linear_combination hmul)
            simp only [Complex.ofReal_mul, Complex.ofReal_add] at hC
            rw [Complex.ofReal_mul]
            linear_combination I * hC
          have hexp_pi : Complex.exp (I * ((c j * Real.tanh ψ : ℝ) : ℂ) *
              (twCoord (c j) (x₀ j - Real.pi / (c j * Real.tanh ψ)) x t : ℂ) +
              ((s * ψ : ℝ) : ℂ)) = -E ψ := by
            dsimp only [E]; rw [hphase, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]
          have hprod_split : (∏ l ∈ Finset.univ.erase j.succ,
              (Real.sqrt (matsunoInteractionExp
                (c0 (c j * Real.tanh ψ) ψ)
                (c0 (Fin.cases k (fun r ↦ c r * Real.tanh ψ) l) (Fin.cases φ (fun _ ↦ ψ) l))
                (c j * Real.tanh ψ)
                (Fin.cases k (fun r ↦ c r * Real.tanh ψ) l)) : ℂ)) =
              (g₀ ψ : ℂ) * ∏ r ∈ Finset.univ.erase j, (gm r ψ : ℂ) := by
            let G : Fin (N + 1) → ℂ := fun l ↦
              (Real.sqrt (matsunoInteractionExp
                (c0 (c j * Real.tanh ψ) ψ)
                (c0 (Fin.cases k (fun r ↦ c r * Real.tanh ψ) l) (Fin.cases φ (fun _ ↦ ψ) l))
                (c j * Real.tanh ψ)
                (Fin.cases k (fun r ↦ c r * Real.tanh ψ) l)) : ℂ)
            change ∏ l ∈ Finset.univ.erase j.succ, G l =
              (g₀ ψ : ℂ) * ∏ r ∈ Finset.univ.erase j, (gm r ψ : ℂ)
            have h0mem : (0 : Fin (N + 1)) ∈ Finset.univ.erase j.succ :=
              Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase _ G h0mem]; congr 1
            · simp [G, g₀, hc0r j, c0_def]
            · have hsub0 : (Finset.univ.erase j.succ).erase 0 =
                  (Finset.univ.erase j).map (Fin.succEmb N) := by
                ext l; refine Fin.cases ?_ ?_ l <;> simp [Fin.succ_inj]
              rw [hsub0, Finset.prod_map]
              refine Finset.prod_congr rfl fun r _ ↦ ?_
              simp [G, gm, hc0r]
          have h2 : (2 / (c j * Real.tanh ψ + c j * Real.tanh ψ + c0 (c j * Real.tanh ψ) ψ -
              c0 (c j * Real.tanh ψ) ψ) : ℝ) = 1 / (c j * Real.tanh ψ) := by
            field_simp [hkj_ne]; ring
          rw [hprod_split, h2, hc0r j, hexp_pi]; dsimp only [Φ]
          push_cast at hkjC_ne ⊢; field_simp [hkjC_ne]; ring
        rw [tendsto_congr' heq]
        have hE0 : E 0 = 1 := by simp [E]
        have hneD : (c j - c0 k φ) ^ 2 - k ^ 2 ≠ 0 := by
          have : (c j - c0 k φ) ^ 2 - k ^ 2 = D₀ := by dsimp [D₀]; ring
          rw [this]; exact hD₀_pos.ne'
        have hg₀0 : g₀ 0 = 1 := by
          dsimp [g₀]; rw [matsunoInteractionExp_def]; simp [div_self hneD]
        have hgm0 : ∀ r ∈ Finset.univ.erase j, gm r 0 = 1 := by
          intro r hr; dsimp [gm]; rw [matsunoInteractionExp_def]
          simp [div_self (pow_ne_zero 2 (c_sub_ne_zero hc_inj (Finset.ne_of_mem_erase hr).symm))]
        have hΦ0 : Φ 0 = 0 := by
          dsimp [Φ]; rw [hE0, hg₀0, Finset.prod_eq_one fun r hr ↦ by rw [hgm0 r hr]; simp]; simp
        have hE_deriv : HasDerivAt E (I * (c j : ℂ) * (η : ℂ) + (s : ℂ)) 0 := by
          have htanhC : HasDerivAt (fun ψ : ℝ ↦ (Real.tanh ψ : ℂ)) 1 0 :=
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hasDerivAt_tanh_zero
          have h1 : HasDerivAt (fun ψ : ℝ ↦ I * ((c j : ℂ) * (Real.tanh ψ : ℂ)) * (η : ℂ))
              (I * (c j : ℂ) * (η : ℂ)) 0 := by
            simpa [mul_assoc] using (htanhC.const_mul (I * (c j : ℂ))).mul_const (η : ℂ)
          have h2R : HasDerivAt (fun ψ : ℝ ↦ s * ψ) s 0 :=
            ((hasDerivAt_const (0 : ℝ) s).mul (hasDerivAt_id 0)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun ψ : ℝ ↦ ((s * ψ : ℝ) : ℂ)) (s : ℂ) 0 :=
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h2R
          simpa [E, mul_assoc] using (h1.add h2).cexp
        have hg₀_deriv : HasDerivAt (fun ψ : ℝ ↦ (g₀ ψ : ℂ)) ((2 * k * c j / D₀ : ℝ) : ℂ) 0 := by
          have hnum : HasDerivAt
              (fun ψ : ℝ ↦ (c j - c0 k φ) ^ 2 - (c j * Real.tanh ψ - k) ^ 2)
              (2 * k * c j) 0 := by
            refine (((hasDerivAt_tanh_zero.const_mul (c j)).sub_const k).pow 2 |>.const_sub
              ((c j - c0 k φ) ^ 2)).congr_deriv ?_
            simp
          have hden : HasDerivAt
              (fun ψ : ℝ ↦ (c j - c0 k φ) ^ 2 - (c j * Real.tanh ψ + k) ^ 2)
              (-2 * k * c j) 0 := by
            refine (((hasDerivAt_tanh_zero.const_mul (c j)).add_const k).pow 2 |>.const_sub
              ((c j - c0 k φ) ^ 2)).congr_deriv ?_
            simp
          have hden0 : (c j - c0 k φ) ^ 2 - (c j * Real.tanh 0 + k) ^ 2 = D₀ := by
            dsimp [D₀]; simp; ring
          have hinner : HasDerivAt
              (fun ψ : ℝ ↦ matsunoInteractionExp (c j) (c0 k φ) (c j * Real.tanh ψ) k)
              (4 * k * c j / D₀) 0 := by
            rw [funext fun ψ ↦ matsunoInteractionExp_def _ _ _ _]
            refine (hnum.div hden (by rw [hden0]; exact hD₀_pos.ne')).congr_deriv ?_
            have hnum0 : (c j - c0 k φ) ^ 2 - (c j * Real.tanh 0 - k) ^ 2 = D₀ := by
              dsimp [D₀]; simp; ring
            rw [hden0, hnum0]; field_simp [hD₀_pos.ne']; ring
          have hval0 : matsunoInteractionExp (c j) (c0 k φ) (c j * Real.tanh 0) k = 1 := by
            rw [matsunoInteractionExp_def]; simp [div_self hneD]
          have hsqrt0 : HasDerivAt Real.sqrt (1 / 2)
              (matsunoInteractionExp (c j) (c0 k φ) (c j * Real.tanh 0) k) := by
            rw [hval0]; simpa using Real.hasDerivAt_sqrt one_ne_zero
          have hsqrt : HasDerivAt g₀ (2 * k * c j / D₀) 0 :=
            (hsqrt0.comp 0 hinner).congr_deriv (by ring)
          exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsqrt
        have hgm_deriv : ∀ r ∈ Finset.univ.erase j,
            HasDerivAt (fun ψ : ℝ ↦ (gm r ψ : ℂ)) 0 0 := by
          intro r hr
          have hcsq : (c j - c r) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (c_sub_ne_zero hc_inj (Finset.ne_of_mem_erase hr).symm)
          have hnum : HasDerivAt (fun ψ : ℝ ↦ (c j - c r) ^ 2 -
              (c j * Real.tanh ψ - c r * Real.tanh ψ) ^ 2) 0 0 :=
            ((((hasDerivAt_tanh_zero.const_mul (c j)).sub
              (hasDerivAt_tanh_zero.const_mul (c r))).pow 2).const_sub _).congr_deriv (by simp)
          have hden : HasDerivAt (fun ψ : ℝ ↦ (c j - c r) ^ 2 -
              (c j * Real.tanh ψ + c r * Real.tanh ψ) ^ 2) 0 0 :=
            ((((hasDerivAt_tanh_zero.const_mul (c j)).add
              (hasDerivAt_tanh_zero.const_mul (c r))).pow 2).const_sub _).congr_deriv (by simp)
          have hinner : HasDerivAt (fun ψ : ℝ ↦ matsunoInteractionExp (c j) (c r)
              (c j * Real.tanh ψ) (c r * Real.tanh ψ)) 0 0 := by
            rw [funext fun ψ ↦ matsunoInteractionExp_def _ _ _ _]
            refine (hnum.div hden (by simpa using hcsq)).congr_deriv ?_
            simp
          have hval0 : matsunoInteractionExp (c j) (c r)
              (c j * Real.tanh 0) (c r * Real.tanh 0) = 1 := by
            rw [matsunoInteractionExp_def]; simp [div_self hcsq]
          have hsqrt0 : HasDerivAt Real.sqrt (1 / 2)
              (matsunoInteractionExp (c j) (c r) (c j * Real.tanh 0) (c r * Real.tanh 0)) := by
            rw [hval0]; simpa using Real.hasDerivAt_sqrt one_ne_zero
          have hsqrt : HasDerivAt (gm r) 0 0 :=
            (hsqrt0.comp 0 hinner).congr_deriv (by ring)
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsqrt).congr_deriv (by simp)
        have hprod_deriv : HasDerivAt
            (fun ψ : ℝ ↦ ∏ r ∈ Finset.univ.erase j, (gm r ψ : ℂ)) 0 0 :=
          (hasDerivAt_finset_prod (Finset.univ.erase j) hgm_deriv).congr_deriv (by simp)
        have hΦ_deriv : HasDerivAt Φ
            (-(I * (c j : ℂ) * (η : ℂ) + (s : ℂ) + ((2 * k * c j / D₀ : ℝ) : ℂ))) 0 := by
          have hprod0 : ∏ r ∈ Finset.univ.erase j, (gm r 0 : ℂ) = 1 :=
            Finset.prod_eq_one fun r hr ↦ by rw [hgm0 r hr]; simp
          have hP2 := hE_deriv.mul (hg₀_deriv.mul hprod_deriv)
          refine (hP2.const_sub 1).congr_deriv ?_
          simp only [Pi.mul_apply, hE0, hg₀0, hprod0]; push_cast; ring
        have hsub_ne : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hy ↦ ne_of_gt hy
        have hslope_Φ : Tendsto (fun ψ : ℝ ↦ Φ ψ / (ψ : ℂ)) (𝓝[>] 0)
            (𝓝 (-(I * (c j : ℂ) * (η : ℂ) + (s : ℂ) + ((2 * k * c j / D₀ : ℝ) : ℂ)))) := by
          have hsd := hΦ_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
          refine hsd.congr' (Eventually.of_forall fun ψ ↦ ?_)
          simp only [hΦ0, zero_add, sub_zero, Complex.real_smul]
          rw [div_eq_inv_mul]; push_cast; rfl
        have hslope_den : Tendsto (fun ψ : ℝ ↦ ((c j * Real.tanh ψ : ℝ) : ℂ) / (ψ : ℂ))
            (𝓝[>] 0) (𝓝 (c j : ℂ)) := by
          have ht0 : HasDerivAt (fun ψ : ℝ ↦ c j * Real.tanh ψ) (c j) 0 :=
            (hasDerivAt_tanh_zero.const_mul (c j)).congr_deriv (mul_one _)
          have ht := ht0.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_ne)
          refine (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
            (Eventually.of_forall fun ψ ↦ ?_)
          simp only [Function.comp_apply, Real.tanh_zero, mul_zero, zero_add, sub_zero, smul_eq_mul]
          push_cast; rw [div_eq_inv_mul, mul_comm]
        have hquot := hslope_Φ.div hslope_den (Complex.ofReal_ne_zero.mpr hcj_pos.ne')
        have hquot' : Tendsto (fun ψ : ℝ ↦ Φ ψ / ((c j * Real.tanh ψ : ℝ) : ℂ)) (𝓝[>] 0)
            (𝓝 (-(I * (c j : ℂ) * (η : ℂ) + (s : ℂ) + ((2 * k * c j / D₀ : ℝ) : ℂ)) /
              (c j : ℂ))) := by
          refine hquot.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
          have hψ_ne : (ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ.ne'
          dsimp only [Pi.div_apply]; field_simp [hψ_ne]
        convert hquot' using 2
        have hcj_ne : (c j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcj_pos.ne'
        simp only [multiBreatherUnscaledParamC_def, Matrix.of_apply, Fin.cases_succ, ↓reduceIte,
          twCoordC_ofReal]
        dsimp only [η, D₀]; push_cast; field_simp [hcj_ne]; ring
      · have hne : j.succ ≠ m.succ := fun h ↦ hjm (Fin.succ_inj.mp h)
        have heq : ∀ᶠ ψ : ℝ in 𝓝[>] 0, F j.succ m.succ ψ =
            ((2 / (c j * Real.tanh ψ + c m * Real.tanh ψ + c j - c m) : ℝ) : ℂ) := by
          filter_upwards [self_mem_nhdsWithin] with ψ (hψ : 0 < ψ)
          dsimp only [F]
          have hj : c0 (matsunoDegenK k c ψ j.succ) (matsunoDegenPhi N φ ψ j.succ) = c j :=
            hc_eq hψ j.succ
          have hm : c0 (matsunoDegenK k c ψ m.succ) (matsunoDegenPhi N φ ψ m.succ) = c m :=
            hc_eq hψ m.succ
          split_ifs with hjm'
          · exact absurd hjm' hne
          · rw [zero_add, hj, hm]; simp [matsunoDegenK]
        rw [tendsto_congr' heq]
        have hth : ContinuousAt Real.tanh 0 := continuous_tanh_real.continuousAt
        have hcont : ContinuousAt (fun ψ : ℝ ↦ ((2 / (c j * Real.tanh ψ +
            c m * Real.tanh ψ + c j - c m) : ℝ) : ℂ)) 0 :=
          Complex.continuous_ofReal.continuousAt.comp
            (ContinuousAt.div continuousAt_const
              ((((continuousAt_const.mul hth).add (continuousAt_const.mul hth)).add
                continuousAt_const).sub continuousAt_const)
              (by simpa [Real.tanh_zero] using c_sub_ne_zero hc_inj hjm))
        convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
        simp only [Real.tanh_zero, mul_zero, add_zero, zero_add, multiBreatherUnscaledParamC_def,
          Matrix.of_apply, Fin.cases_succ, hjm, ↓reduceIte]

/-- Entrywise degeneration limit of `matsunoPeriodicMatF` as $\psi \to 0^+$. -/
theorem tendsto_matsunoPeriodicMatF {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    (x t : ℝ) (a b : Fin (N + 1)) :
    Tendsto
      (fun ψ : ℝ ↦
        matsunoPeriodicMatF (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
          (matsunoDegenX ξ₀ c x₀ ψ) x t a b)
      (𝓝[>] 0)
      (𝓝 (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t a b)) := by
  rw [multiBreatherUnscaledMatMC_eq_param]
  refine (tendsto_matsunoPeriodicMat_param ξ₀ x₀ hk hc_pos hc_gap hc_inj 1 x t a b).congr'
    (Eventually.of_forall fun ψ ↦ ?_)
  have h := congrArg (fun M ↦ M a b)
    (matsunoPeriodicMatF_def (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
      (matsunoDegenX ξ₀ c x₀ ψ) x t)
  simpa only [Matrix.of_apply, one_mul] using h.symm

/-- Entrywise degeneration limit of `matsunoPeriodicMatF'` as $\psi \to 0^+$. -/
theorem tendsto_matsunoPeriodicMatF' {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    (x t : ℝ) (a b : Fin (N + 1)) :
    Tendsto
      (fun ψ : ℝ ↦
        matsunoPeriodicMatF' (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
          (matsunoDegenX ξ₀ c x₀ ψ) x t a b)
      (𝓝[>] 0)
      (𝓝 (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t a b)) := by
  rw [multiBreatherUnscaledMatM'C_eq_param]
  refine (tendsto_matsunoPeriodicMat_param ξ₀ x₀ hk hc_pos hc_gap hc_inj (-1) x t a b).congr'
    (Eventually.of_forall fun ψ ↦ ?_)
  have h := congrArg (fun M ↦ M a b)
    (matsunoPeriodicMatF'_def (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
      (matsunoDegenX ξ₀ c x₀ ψ) x t)
  simpa only [Matrix.of_apply, neg_one_mul, ofReal_neg, sub_eq_add_neg] using h.symm

/-- Determinant degeneration limit $\det F_{\mathrm{per}}(\psi) \to \det M$ as $\psi \to 0^+$. -/
theorem tendsto_det_matsunoPeriodicMatF {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    Tendsto
      (fun ψ : ℝ ↦
        (matsunoPeriodicMatF (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
          (matsunoDegenX ξ₀ c x₀ ψ) x t).det)
      (𝓝[>] 0)
      (𝓝 (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t).det) := by
  have hrew : (fun ψ : ℝ ↦
      (matsunoPeriodicMatF (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
        (matsunoDegenX ξ₀ c x₀ ψ) x t).det) =
      fun ψ ↦ ∑ σ : Equiv.Perm (Fin (N + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ a : Fin (N + 1), matsunoPeriodicMatF (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
          (matsunoDegenX ξ₀ c x₀ ψ) x t (σ a) a := by
    ext ψ; rw [Matrix.det_apply]; simp only [Units.smul_def, zsmul_eq_mul]
  rw [hrew, Matrix.det_apply]; simp only [Units.smul_def, zsmul_eq_mul]
  refine tendsto_finsetSum Finset.univ fun σ _ ↦ Tendsto.const_mul _ ?_
  exact tendsto_finsetProd Finset.univ fun a _ ↦
    tendsto_matsunoPeriodicMatF ξ₀ x₀ hk hc_pos hc_gap hc_inj x t (σ a) a

/-- Determinant degeneration limit $\det F'_{\mathrm{per}}(\psi) \to \det M'$ as $\psi \to 0^+$. -/
theorem tendsto_det_matsunoPeriodicMatF' {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    Tendsto
      (fun ψ : ℝ ↦
        (matsunoPeriodicMatF' (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
          (matsunoDegenX ξ₀ c x₀ ψ) x t).det)
      (𝓝[>] 0)
      (𝓝 (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t).det) := by
  have hrew : (fun ψ : ℝ ↦
      (matsunoPeriodicMatF' (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
        (matsunoDegenX ξ₀ c x₀ ψ) x t).det) =
      fun ψ ↦ ∑ σ : Equiv.Perm (Fin (N + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ a : Fin (N + 1), matsunoPeriodicMatF' (matsunoDegenK k c ψ) (matsunoDegenPhi N φ ψ)
          (matsunoDegenX ξ₀ c x₀ ψ) x t (σ a) a := by
    ext ψ; rw [Matrix.det_apply]; simp only [Units.smul_def, zsmul_eq_mul]
  rw [hrew, Matrix.det_apply]; simp only [Units.smul_def, zsmul_eq_mul]
  refine tendsto_finsetSum Finset.univ fun σ _ ↦ Tendsto.const_mul _ ?_
  exact tendsto_finsetProd Finset.univ fun a _ ↦
    tendsto_matsunoPeriodicMatF' ξ₀ x₀ hk hc_pos hc_gap hc_inj x t (σ a) a

end Papers.arxiv_2312_10268

end
